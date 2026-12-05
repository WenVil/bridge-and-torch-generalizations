module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Some Generalizations of the Bridge and Torch Problem

Formal statement surface for Thang Pang Ern and Gerard Sayson,
*"Some Generalizations of the Bridge and Torch Problem,"*
*Journal of Integer Sequences*, Vol. 29 (2026), Article 26.5.6
(`https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.pdf`; `arXiv:2608.05190`).

All Theorem, Proposition, Corollary, and Definition numbers below follow
the published JIS Vol. 29 article (`ern6.pdf`).
-/

namespace BridgeTorch

open scoped BigOperators

/--
Ceiling division `⌈a / b⌉` in `ℕ` for `b ≥ 1`.
-/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-! ### Single-Bridge Model (Sections 2–3) -/

/-- Bank of the single bridge occupied by the torch. -/
inductive Bank where
  | left
  | right

/--
State `(L, λ)` of the single-bridge problem for `n` people with crossing times
`1, 2, ..., n` (`i : Fin n` has time `i.val + 1`): `left` is the finset of
people on the left bank and `torch` is the torch position
(Ern & Sayson 2026, Section 2, p. 3).
-/
structure BridgeState (n : ℕ) where
  left : Finset (Fin n)
  torch : Bank

/--
Valid single crossing of bridge capacity `c` from state `s` by `movers`:
1. `movers` is nonempty;
2. at most `c` people cross together (`movers.card ≤ c`);
3. all movers start on the bank holding the torch (`s.torch`).
-/
def ValidStep {n : ℕ} (c : ℕ) (s : BridgeState n) (movers : Finset (Fin n)) : Prop :=
  movers.Nonempty ∧
  movers.card ≤ c ∧
  match s.torch with
  | Bank.left  => movers ⊆ s.left
  | Bank.right => ∀ i ∈ movers, i ∉ s.left

/-- Transition resulting from moving `movers` and the torch to the opposite bank. -/
def applyStep {n : ℕ} (s : BridgeState n) (movers : Finset (Fin n)) : BridgeState n :=
  match s.torch with
  | Bank.left  => ⟨s.left \ movers, Bank.right⟩
  | Bank.right => ⟨s.left ∪ movers, Bank.left⟩

/-- Duration of a nonempty crossing `movers`: maximum crossing time `i.val + 1`. -/
def stepCost {n : ℕ} (movers : Finset (Fin n)) : ℕ :=
  movers.sup (fun i => i.val + 1)

/-- Total crossing duration of a schedule. -/
def scheduleCost {n : ℕ} (sched : List (Finset (Fin n))) : ℕ :=
  (sched.map stepCost).sum

/-- Validity of a sequence of crossings starting from `s` and ending at `(∅, Bank.right)`. -/
def ValidScheduleFrom {n : ℕ} (c : ℕ) :
    BridgeState n → List (Finset (Fin n)) → Prop
  | s, []      => s.left = ∅ ∧ s.torch = Bank.right
  | s, m :: ms => ValidStep c s m ∧ ValidScheduleFrom c (applyStep s m) ms

/--
A valid schedule for `n` people and capacity `c` starts with everyone and
the torch on `Bank.left` and finishes with everyone and the torch on `Bank.right`.
-/
def ValidSchedule (n c : ℕ) (sched : List (Finset (Fin n))) : Prop :=
  ValidScheduleFrom c ⟨Finset.univ, Bank.left⟩ sched

/--
Global optimality of total time `opt` for `n` people and capacity `c`:
some valid schedule achieves `opt`, and every valid schedule costs at least `opt`.
-/
def IsOptimalTime (n c opt : ℕ) : Prop :=
  (∃ sched : List (Finset (Fin n)), ValidSchedule n c sched ∧ scheduleCost sched = opt) ∧
  (∀ sched : List (Finset (Fin n)), ValidSchedule n c sched → opt ≤ scheduleCost sched)

/-- Number of crossings in `sched` joined by the fastest person (`i.val = 0`). -/
def person1Trips {n : ℕ} (sched : List (Finset (Fin n))) : ℕ :=
  sched.countP (fun movers => decide (∃ i ∈ movers, i.val = 0))

/-! ### Star Graph Model (Section 4) -/

/--
A single torch-movement along edge `edge : Fin k` of `S(k)` carrying
`movers : Finset (Fin n)` with `torch : Fin t`. `toLeaf = true` moves from
center `none` to leaf `some edge`; `toLeaf = false` returns from `some edge` to `none`.
-/
structure StarMove (n k t : ℕ) where
  edge : Fin k
  toLeaf : Bool
  torch : Fin t
  movers : Finset (Fin n)

/--
Configuration of `n` people and `t` torches on the star graph `S(k)` with center
`none` and leaves `some e` (`e : Fin k`)
(Ern & Sayson 2026, Definitions 24–25, pp. 17–18).
-/
structure StarState (n k t : ℕ) where
  personLoc : Fin n → Option (Fin k)
  torchLoc : Fin t → Option (Fin k)

/-- Individual validity of torch-movement `mv` from configuration `st` (capacity `2`). -/
def ValidStarMove {n k t : ℕ} (st : StarState n k t) (mv : StarMove n k t) : Prop :=
  let src : Option (Fin k) := if mv.toLeaf then none else some mv.edge
  mv.movers.Nonempty ∧
  mv.movers.card ≤ 2 ∧
  st.torchLoc mv.torch = src ∧
  ∀ p ∈ mv.movers, st.personLoc p = src

/--
Validity of a nonempty parallel step `step` from `st`: every movement is
valid in `st`, and simultaneous movements use pairwise disjoint people,
pairwise distinct star edges, and pairwise distinct torches
(Ern & Sayson 2026, Definition 25).
-/
def ValidStarStep {n k t : ℕ} (st : StarState n k t) (step : List (StarMove n k t)) : Prop :=
  step ≠ [] ∧
  (∀ mv ∈ step, ValidStarMove st mv) ∧
  step.Pairwise (fun a b => Disjoint a.movers b.movers) ∧
  (step.map StarMove.edge).Nodup ∧
  (step.map StarMove.torch).Nodup

/-- Apply one torch-movement `mv` to `st`. -/
def applyStarMove {n k t : ℕ} (st : StarState n k t) (mv : StarMove n k t) : StarState n k t :=
  let dst : Option (Fin k) := if mv.toLeaf then some mv.edge else none
  { personLoc := fun p => if p ∈ mv.movers then dst else st.personLoc p
    torchLoc := fun j => if j = mv.torch then dst else st.torchLoc j }

/-- Apply all movements of a parallel step simultaneously. -/
def applyStarStep {n k t : ℕ} (st : StarState n k t) (step : List (StarMove n k t)) :
    StarState n k t :=
  step.foldl applyStarMove st

/-- Duration of a parallel step: maximum movement duration in `step`. -/
def starStepCost {n k t : ℕ} (step : List (StarMove n k t)) : ℕ :=
  (step.map (fun mv => stepCost mv.movers)).foldr max 0

/-- Total duration of a sequence of parallel steps on `S(k)`. -/
def starSchedCost {n k t : ℕ} (sched : List (List (StarMove n k t))) : ℕ :=
  (sched.map starStepCost).sum

/-- Validity on `S(k)` from `st`, ending once every person stands on some leaf. -/
def ValidStarScheduleFrom {n k t : ℕ} :
    StarState n k t → List (List (StarMove n k t)) → Prop
  | st, [] => ∀ p : Fin n, (st.personLoc p).isSome
  | st, step :: rest => ValidStarStep st step ∧ ValidStarScheduleFrom (applyStarStep st step) rest

/-- Valid schedule starting with all `n` people and `t` torches at center `none`. -/
def ValidStarSchedule (n k t : ℕ) (sched : List (List (StarMove n k t))) : Prop :=
  ValidStarScheduleFrom ⟨fun _ => none, fun _ => none⟩ sched

/-- Global optimality of total duration `opt` on `S(k)` with `t` torches. -/
def IsStarOptimalTime (n k t opt : ℕ) : Prop :=
  (∃ sched : List (List (StarMove n k t)), ValidStarSchedule n k t sched ∧ starSchedCost sched = opt) ∧
  (∀ sched : List (List (StarMove n k t)), ValidStarSchedule n k t sched → opt ≤ starSchedCost sched)

/-! ### Main Theorems (Ern & Sayson 2026) -/

/--
**Ern & Sayson (2026), Theorem 1** (capacity `c = 2`, OEIS `A078476`).

For all `n ≥ 2`, the optimal capacity-2 crossing time `T(n)` satisfies
`8 * T(n) + (if n % 2 = 0 then 40 else 42) = 2 * n^2 + 24 * n`
(equivalent to `n^2 / 4 + 3n - 5 + ((-1)^n - 1) / 8` and `⌊(n^2 + 12n - 20) / 4⌋`).
-/
theorem thm1_capacity_two_optimal (n : ℕ) (hn : 2 ≤ n) :
    ∃ opt : ℕ, IsOptimalTime n 2 opt ∧
      8 * opt + (if n % 2 = 0 then 40 else 42) = 2 * n ^ 2 + 24 * n ∧
      opt = (n ^ 2 + 12 * n - 20) / 4 := by
  sorry

/--
**Ern & Sayson (2026), Proposition 6** (minimum trips by person 1, OEIS `A109613`).

For all `n ≥ 1`, among schedules achieving the optimal capacity-2 time `T(n)`,
the minimum number of trips (forward or return) made by person `1` is
`a(n) = 2 * ⌈n / 2⌉ - 1`.
-/
theorem prop6_min_person1_trips (n : ℕ) (hn : 1 ≤ n) :
    ∀ opt : ℕ, IsOptimalTime n 2 opt →
      (∃ sched : List (Finset (Fin n)),
        ValidSchedule n 2 sched ∧ scheduleCost sched = opt ∧
          person1Trips sched = 2 * ceilDiv n 2 - 1) ∧
      (∀ sched : List (Finset (Fin n)),
        ValidSchedule n 2 sched → scheduleCost sched = opt →
          2 * ceilDiv n 2 - 1 ≤ person1Trips sched) := by
  sorry

/--
**Ern & Sayson (2026), Proposition 8** (capacity `c = 3` initial values).

`T₃(1) = 1, T₃(2) = 2, T₃(3) = 3, T₃(4) = 7, T₃(5) = 9, T₃(6) = 14`.
-/
theorem prop8_capacity_three_initial :
    IsOptimalTime 1 3 1 ∧ IsOptimalTime 2 3 2 ∧ IsOptimalTime 3 3 3 ∧
    IsOptimalTime 4 3 7 ∧ IsOptimalTime 5 3 9 ∧ IsOptimalTime 6 3 14 := by
  sorry

/--
**Ern & Sayson (2026), Theorem 12 & Theorem 20** (capacity `c = 3`, OEIS `A392834`).

For all `n ≥ 7`, the optimal capacity-3 crossing time `T₃(n)` satisfies
`T₃(n) = n^2 / 6 + 2n - 181 / 36 + (-1)^n / 4 - 2 / 9 * cos(2nπ / 3)`,
expressed equivalently in division-free `ℕ` form after clearing denominators by `36`
using `-8 * cos(2nπ / 3) = if n % 3 = 0 then -8 else 4`.
-/
theorem thm20_capacity_three_optimal (n : ℕ) (hn : 7 ≤ n) :
    ∃ opt : ℕ, IsOptimalTime n 3 opt ∧
      36 * opt + 168 + (if n % 2 = 0 then 0 else 18) + (if n % 3 = 0 then 12 else 0) =
        6 * n ^ 2 + 72 * n := by
  sorry

/--
**Ern & Sayson (2026), Proposition 11 & Corollary 21** (capacity `c = 3` recurrence).

For all `n ≥ 13`, `T₃(n) = T₃(n - 6) + 2n + 6`.
-/
theorem cor21_capacity_three_recurrence (n : ℕ) (hn : 13 ≤ n) :
    ∀ optPrev optCurr : ℕ,
      IsOptimalTime (n - 6) 3 optPrev →
      IsOptimalTime n 3 optCurr →
      optCurr = optPrev + 2 * n + 6 := by
  sorry

/--
**Ern & Sayson (2026), Theorem 26, Eqs. (16)–(17)** (star graph `S(k)`).

For `n ≥ 2`, `k ≥ 1`, `t ≥ 1`, let `m = min k t` and `s = ⌈n / (2m)⌉`. Then:
1. `s * n - m * s * (s - 1) ≤ T(n, k, t) ≤ T(n)` (with `m * s * (s - 1) ≤ s * n`);
2. equality `T(n, k, t) = s * n - m * s * (s - 1)` holds whenever `⌈n / 2⌉ ≤ t`;
3. writing `r = n % (2 * m)`, `4m * (sn - ms(s - 1)) = n^2 + 2mn + r(2m - r)`.
-/
theorem thm26_star_graph_optimal (n k t : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    let m := min k t
    let s := ceilDiv n (2 * m)
    let r := n % (2 * m)
    ∃ optStar opt2 : ℕ,
      IsStarOptimalTime n k t optStar ∧
      IsOptimalTime n 2 opt2 ∧
      m * s * (s - 1) ≤ s * n ∧
      s * n ≤ optStar + m * s * (s - 1) ∧
      optStar ≤ opt2 ∧
      (ceilDiv n 2 ≤ t → optStar + m * s * (s - 1) = s * n) ∧
      4 * m * (s * n - m * s * (s - 1)) = n ^ 2 + 2 * m * n + r * (2 * m - r) := by
  sorry

/--
**Ern & Sayson (2026), Theorem 26, Eq. (18)** (abundant-torch floor-sum identity).

For all `n ≥ 1` and `k ≥ 2`, with `t = ⌈n / 2⌉` torches on `S(k)`, the optimal
duration equals `∑_{j=0}^{n + 2k - 1} ⌊j / (2k)⌋`.
-/
theorem thm26_star_floor_sum (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    IsStarOptimalTime n k (ceilDiv n 2) (∑ j ∈ Finset.range (n + 2 * k), j / (2 * k)) := by
  sorry

end BridgeTorch
