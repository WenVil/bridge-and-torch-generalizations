module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Shared Definitions (`BridgeTorch.Defs`)

This module mirrors the types and definitions of `Challenge.lean` verbatim
so that `BridgeTorch` and `Solution.lean` remain decoupled from `Challenge.lean`
and satisfy Comparator's identical-statement check.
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

end BridgeTorch
