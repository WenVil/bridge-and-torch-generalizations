module

public import BridgeTorch.CapacityThreeInit

@[expose] public section

/-!
# Capacity-Three Optimal Schedules & Recurrence (`BridgeTorch.CapacityThree`)

Proves **Theorem 20** (`thm20_capacity_three_optimal`) and **Corollary 21**
(`cor21_capacity_three_recurrence`) of Ern & Sayson (2026, Section 3):
- Closed-form formula `targetT3 n = U(n)` for `n ≥ 7` with denominator `36` cleared.
- Recursive optimal `c = 3` construction `optSched3` using explicit optimal witnesses for
  `n = 7..12` and the 6-step reduction of **Proposition 11** for `n ≥ 13`.
- Global lower bound `thm20_lower_bound` combining **Proposition 17** (`prop17_exact_slack`)
  and **Lemma 19** (`0 ≤ 36 * U(n) - 36 * V(n) < 36`) in integer arithmetic (`ℤ`/`ℕ`).
-/

namespace BridgeTorch

open scoped BigOperators

/-! ### Closed-Form Formula `U(n)` & Algebraic Properties (`n ≥ 7`) -/

/-- Closed-form target time `U(n)` for `c = 3`, `n ≥ 7` with denominator `36` cleared. -/
def targetT3 (n : ℕ) : ℕ :=
  (6 * n ^ 2 + 72 * n - 168 - (if n % 2 = 0 then 0 else 18) - (if n % 3 = 0 then 12 else 0)) / 36

lemma targetT3_cleared (n : ℕ) (hn : 7 ≤ n) :
    36 * targetT3 n + 168 + (if n % 2 = 0 then 0 else 18) + (if n % 3 = 0 then 12 else 0) =
      6 * n ^ 2 + 72 * n := by
  unfold targetT3
  set q := n / 6
  set r := n % 6
  have hqr : 6 * q + r = n := Nat.div_add_mod n 6
  have hq1 : 1 ≤ q := by omega
  have hn2 : n % 2 = r % 2 := by omega
  have hn3 : n % 3 = r % 3 := by omega
  set a := if n % 2 = 0 then 0 else 18
  set b := if n % 3 = 0 then 12 else 0
  have hge : 168 + a + b ≤ 6 * n ^ 2 + 72 * n := by
    have : a ≤ 18 := by dsimp [a]; split_ifs <;> omega
    have : b ≤ 12 := by dsimp [b]; split_ifs <;> omega
    nlinarith
  have hmul : ∃ m, 6 * n ^ 2 + 72 * n - 168 - a - b = 36 * m := by
    have ha : a = if r % 2 = 0 then 0 else 18 := by dsimp [a]; rw [hn2]
    have hb : b = if r % 3 = 0 then 12 else 0 := by dsimp [b]; rw [hn3]
    rw [ha, hb]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
        hr | hr | hr | hr | hr | hr
    · rw [hr, show (if (0 : ℕ) % 2 = 0 then 0 else 18) = 0 by decide,
          show (if (0 : ℕ) % 3 = 0 then 12 else 0) = 12 by decide]
      refine ⟨6 * q ^ 2 + 12 * q - 5, ?_⟩
      rw [show 6 * n ^ 2 + 72 * n - 168 - 0 - 12 = 6 * n ^ 2 + 72 * n - 180 by omega]
      have h1 : 180 ≤ 6 * n ^ 2 + 72 * n := by nlinarith
      have h2 : 5 ≤ 6 * q ^ 2 + 12 * q := by nlinarith
      zify [h1, h2]; rw [← hqr, hr]; push_cast; ring
    · rw [hr, show (if (1 : ℕ) % 2 = 0 then 0 else 18) = 18 by decide,
          show (if (1 : ℕ) % 3 = 0 then 12 else 0) = 0 by decide]
      refine ⟨6 * q ^ 2 + 14 * q - 3, ?_⟩
      rw [show 6 * n ^ 2 + 72 * n - 168 - 18 - 0 = 6 * n ^ 2 + 72 * n - 186 by omega]
      have h1 : 186 ≤ 6 * n ^ 2 + 72 * n := by nlinarith
      have h2 : 3 ≤ 6 * q ^ 2 + 14 * q := by nlinarith
      zify [h1, h2]; rw [← hqr, hr]; push_cast; ring
    · rw [hr, show (if (2 : ℕ) % 2 = 0 then 0 else 18) = 0 by decide,
          show (if (2 : ℕ) % 3 = 0 then 12 else 0) = 0 by decide]
      refine ⟨6 * q ^ 2 + 16 * q, ?_⟩
      rw [show 6 * n ^ 2 + 72 * n - 168 - 0 - 0 = 6 * n ^ 2 + 72 * n - 168 by omega]
      have h1 : 168 ≤ 6 * n ^ 2 + 72 * n := by nlinarith
      zify [h1]; rw [← hqr, hr]; push_cast; ring
    · rw [hr, show (if (3 : ℕ) % 2 = 0 then 0 else 18) = 18 by decide,
          show (if (3 : ℕ) % 3 = 0 then 12 else 0) = 12 by decide]
      refine ⟨6 * q ^ 2 + 18 * q + 2, ?_⟩
      rw [show 6 * n ^ 2 + 72 * n - 168 - 18 - 12 = 6 * n ^ 2 + 72 * n - 198 by omega]
      have h1 : 198 ≤ 6 * n ^ 2 + 72 * n := by nlinarith
      zify [h1]; rw [← hqr, hr]; push_cast; ring
    · rw [hr, show (if (4 : ℕ) % 2 = 0 then 0 else 18) = 0 by decide,
          show (if (4 : ℕ) % 3 = 0 then 12 else 0) = 0 by decide]
      refine ⟨6 * q ^ 2 + 20 * q + 6, ?_⟩
      rw [show 6 * n ^ 2 + 72 * n - 168 - 0 - 0 = 6 * n ^ 2 + 72 * n - 168 by omega]
      have h1 : 168 ≤ 6 * n ^ 2 + 72 * n := by nlinarith
      zify [h1]; rw [← hqr, hr]; push_cast; ring
    · rw [hr, show (if (5 : ℕ) % 2 = 0 then 0 else 18) = 18 by decide,
          show (if (5 : ℕ) % 3 = 0 then 12 else 0) = 0 by decide]
      refine ⟨6 * q ^ 2 + 22 * q + 9, ?_⟩
      rw [show 6 * n ^ 2 + 72 * n - 168 - 18 - 0 = 6 * n ^ 2 + 72 * n - 186 by omega]
      have h1 : 186 ≤ 6 * n ^ 2 + 72 * n := by nlinarith
      zify [h1]; rw [← hqr, hr]; push_cast; ring
  obtain ⟨m, hm⟩ := hmul
  change 36 * ((6 * n ^ 2 + 72 * n - 168 - a - b) / 36) + 168 + a + b = 6 * n ^ 2 + 72 * n
  rw [hm, Nat.mul_div_right _ (by decide), ← hm]
  omega

lemma targetT3_step (k : ℕ) (hk : 7 ≤ k) :
    targetT3 (k + 6) = targetT3 k + 2 * (k + 6) + 6 := by
  have h1 := targetT3_cleared k hk
  have h2 := targetT3_cleared (k + 6) (by omega)
  have hm2 : (k + 6) % 2 = k % 2 := by omega
  have hm3 : (k + 6) % 3 = k % 3 := by omega
  rw [hm2, hm3] at h2
  nlinarith

/-! ### Proposition 11 Reduction & Optimal Construction (`optSched3`) -/

def s3_7_steps : List (List ℕ) := [[0, 1, 2], [0], [0, 3, 4], [0], [0, 5, 6]]
def s3_8_steps : List (List ℕ) := [[0, 1], [0], [5, 6, 7], [1], [0, 1, 2], [0], [0, 3, 4]]
def s3_9_steps : List (List ℕ) := [[0, 1, 2], [0], [6, 7, 8], [1], [0, 1, 3], [0], [0, 4, 5]]
def s3_10_steps : List (List ℕ) :=
  [[0, 1], [0], [7, 8, 9], [1], [0, 1, 2], [0], [0, 3, 4], [0], [0, 5, 6]]
def s3_11_steps : List (List ℕ) :=
  [[0, 1, 2], [0], [8, 9, 10], [1], [0, 1, 3], [0], [0, 4, 5], [0], [0, 6, 7]]
def s3_12_steps : List (List ℕ) :=
  [[0, 1], [0], [6, 7, 8], [1], [0, 1, 2], [0], [9, 10, 11], [1], [0, 1, 3], [0], [0, 4, 5]]

/-- Six-step batch reduction of Proposition 11 carrying `{k+7..k+12}` to right bank. -/
def prop11Pfx (k : ℕ) : List (Finset (Fin (k + 13))) :=
  [{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩},
   {⟨0, by omega⟩},
   {⟨k + 10, by omega⟩, ⟨k + 11, by omega⟩, ⟨k + 12, by omega⟩},
   {⟨1, by omega⟩},
   {⟨k + 7, by omega⟩, ⟨k + 8, by omega⟩, ⟨k + 9, by omega⟩},
   {⟨2, by omega⟩}]

/-- Optimal `c = 3` schedule for `n ≥ 7` achieving `U(n)`. -/
def optSched3 : (n : ℕ) → List (Finset (Fin n))
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => []
  | 7 => s3_7_steps.map (listToFinset 7)
  | 8 => s3_8_steps.map (listToFinset 8)
  | 9 => s3_9_steps.map (listToFinset 9)
  | 10 => s3_10_steps.map (listToFinset 10)
  | 11 => s3_11_steps.map (listToFinset 11)
  | 12 => s3_12_steps.map (listToFinset 12)
  | k + 13 =>
    prop11Pfx k ++ (optSched3 (k + 7)).map (embedMovers (k + 13) (k + 7) (by omega))
termination_by n => n

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  le_trans (Finset.card_insert_le a {b, c}) (by have := Finset.card_le_two (a := b) (b := c); omega)

private lemma stepCost_triple {n : ℕ} (a b c : Fin n)
    (hac : a.val ≤ c.val) (hbc : b.val ≤ c.val) :
    stepCost ({a, b, c} : Finset (Fin n)) = c.val + 1 := by
  unfold stepCost
  simp only [Finset.sup_insert, Finset.sup_singleton]
  omega

private lemma prop11Pfx_valid (k : ℕ) :
    ValidMovesFrom 3 ⟨Finset.univ, Bank.left⟩ (prop11Pfx k) := by
  let m0 : Finset (Fin (k + 13)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let m1 : Finset (Fin (k + 13)) := {⟨0, by omega⟩}
  let m2 : Finset (Fin (k + 13)) := {⟨k + 10, by omega⟩, ⟨k + 11, by omega⟩, ⟨k + 12, by omega⟩}
  let m3 : Finset (Fin (k + 13)) := {⟨1, by omega⟩}
  let m4 : Finset (Fin (k + 13)) := {⟨k + 7, by omega⟩, ⟨k + 8, by omega⟩, ⟨k + 9, by omega⟩}
  let m5 : Finset (Fin (k + 13)) := {⟨2, by omega⟩}
  change ValidMovesFrom 3 ⟨Finset.univ, Bank.left⟩ [m0, m1, m2, m3, m4, m5]
  simp only [ValidMovesFrom, ValidStep, applyStep]
  refine ⟨⟨⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩, card_triple_le_three _ _ _, by simp⟩,
    ⟨⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩,
      by simp only [m1, Finset.card_singleton]; omega, ?_⟩,
    ⟨⟨⟨k + 10, by omega⟩, Finset.mem_insert_self _ _⟩, card_triple_le_three _ _ _, ?_⟩,
    ⟨⟨⟨1, by omega⟩, Finset.mem_singleton_self _⟩,
      by simp only [m3, Finset.card_singleton]; omega, ?_⟩,
    ⟨⟨⟨k + 7, by omega⟩, Finset.mem_insert_self _ _⟩, card_triple_le_three _ _ _, ?_⟩,
    ⟨⟨⟨2, by omega⟩, Finset.mem_singleton_self _⟩,
      by simp only [m5, Finset.card_singleton]; omega, ?_⟩, trivial⟩
  · intro i hi
    simp only [m1, Finset.mem_singleton] at hi; subst hi
    simp [m0]
  · intro i hi
    simp only [m2, Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, m0, m1,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases hi with rfl | rfl | rfl <;> dsimp only [Fin.val_mk] <;> omega
  · intro i hi
    simp only [m3, Finset.mem_singleton] at hi; subst hi
    simp [m0, m1, m2]
  · intro i hi
    simp only [m4, Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, m0, m1, m2, m3,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases hi with rfl | rfl | rfl <;> dsimp only [Fin.val_mk] <;> omega
  · intro i hi
    simp only [m5, Finset.mem_singleton] at hi; subst hi
    simp [m0, m1, m2, m3, m4]

private lemma prop11Pfx_applySeq (k : ℕ) :
    applySeq ⟨Finset.univ, Bank.left⟩ (prop11Pfx k) =
      ⟨(Finset.univ : Finset (Fin (k + 7))).map (Fin.castLEEmb (by omega : k + 7 ≤ k + 13)),
        Bank.left⟩ := by
  let m0 : Finset (Fin (k + 13)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let m1 : Finset (Fin (k + 13)) := {⟨0, by omega⟩}
  let m2 : Finset (Fin (k + 13)) := {⟨k + 10, by omega⟩, ⟨k + 11, by omega⟩, ⟨k + 12, by omega⟩}
  let m3 : Finset (Fin (k + 13)) := {⟨1, by omega⟩}
  let m4 : Finset (Fin (k + 13)) := {⟨k + 7, by omega⟩, ⟨k + 8, by omega⟩, ⟨k + 9, by omega⟩}
  let m5 : Finset (Fin (k + 13)) := {⟨2, by omega⟩}
  change applySeq ⟨Finset.univ, Bank.left⟩ [m0, m1, m2, m3, m4, m5] = _
  simp only [applySeq, applyStep]
  congr 1
  ext x
  simp only [m0, m1, m2, m3, m4, m5, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Fin.castLEEmb_apply,
    Fin.ext_iff]
  constructor
  · intro hx
    refine ⟨⟨x.val, ?_⟩, rfl⟩
    omega
  · rintro ⟨y, hy⟩
    have hy_lt : y.val < k + 7 := y.isLt
    have hx_val : y.val = x.val := by simpa using hy
    omega

private lemma prop11Pfx_cost (k : ℕ) :
    scheduleCost (prop11Pfx k) = 2 * (k + 13) + 6 := by
  unfold prop11Pfx
  simp only [scheduleCost_cons, scheduleCost_nil, add_zero]
  rw [stepCost_triple _ _ _ (by simp) (by simp),
    stepCost_singleton,
    stepCost_triple _ _ _ (by simp) (by simp),
    stepCost_singleton,
    stepCost_triple _ _ _ (by simp) (by simp),
    stepCost_singleton]
  simp
  omega

lemma optSched3_valid : ∀ n : ℕ, 7 ≤ n → ValidSchedule n 3 (optSched3 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | 7 => simp only [optSched3]; exact (valid_and_cost_of_checkSched 7 3 s3_7_steps (by decide)).1
    | 8 => simp only [optSched3]; exact (valid_and_cost_of_checkSched 8 3 s3_8_steps (by decide)).1
    | 9 => simp only [optSched3]; exact (valid_and_cost_of_checkSched 9 3 s3_9_steps (by decide)).1
    | 10 => simp only [optSched3]; exact (valid_and_cost_of_checkSched 10 3 s3_10_steps (by decide)).1
    | 11 => simp only [optSched3]; exact (valid_and_cost_of_checkSched 11 3 s3_11_steps (by decide)).1
    | 12 => simp only [optSched3]; exact (valid_and_cost_of_checkSched 12 3 s3_12_steps (by decide)).1
    | k + 13 =>
      have hsuff := validScheduleFrom_map_embedMovers (n := k + 13) (k := k + 7) (c := 3)
        (by omega) ⟨Finset.univ, Bank.left⟩ (optSched3 (k + 7)) (ih (k + 7) (by omega) (by omega))
      rw [← prop11Pfx_applySeq k] at hsuff
      unfold optSched3 ValidSchedule
      exact validScheduleFrom_append (prop11Pfx_valid k) hsuff

lemma optSched3_cost : ∀ n : ℕ, 7 ≤ n → scheduleCost (optSched3 n) = targetT3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | 7 => rw [optSched3, (valid_and_cost_of_checkSched 7 3 s3_7_steps (by decide)).2]; decide
    | 8 => rw [optSched3, (valid_and_cost_of_checkSched 8 3 s3_8_steps (by decide)).2]; decide
    | 9 => rw [optSched3, (valid_and_cost_of_checkSched 9 3 s3_9_steps (by decide)).2]; decide
    | 10 => rw [optSched3, (valid_and_cost_of_checkSched 10 3 s3_10_steps (by decide)).2]; decide
    | 11 => rw [optSched3, (valid_and_cost_of_checkSched 11 3 s3_11_steps (by decide)).2]; decide
    | 12 => rw [optSched3, (valid_and_cost_of_checkSched 12 3 s3_12_steps (by decide)).2]; decide
    | k + 13 =>
      have ihk := ih (k + 7) (by omega) (by omega)
      unfold optSched3
      rw [scheduleCost_append, prop11Pfx_cost k, scheduleCost_map_embedMovers, ihk]
      have hst := targetT3_step (k + 7) (by omega)
      rw [show k + 7 + 6 = k + 13 by omega] at hst
      omega

/-! ### Global Lower Bound & Lemma 19 (`n ≥ 7`) -/

theorem thm20_lower_bound {n : ℕ} (hn : 7 ≤ n) (sched : List (Finset (Fin n)))
    (hv : ValidSchedule n 3 sched) :
    targetT3 n ≤ scheduleCost sched := by
  have hprop := prop17_exact_slack (by omega : 1 ≤ n) sched hv
  obtain ⟨_, hfwd, hret, _, _, _⟩ := schedule_decomp sched hv
  have hsf_nn := sum_fwdSlack6_nonneg (forwardMoves sched) hfwd
  have hsr_nn := sum_retSlack6_nonneg (returnMoves sched) hret
  have hsum_y : ∑ i : Fin n, (Y6 (i.val + 1) : ℤ) = 4 * (n : ℤ) ^ 2 - 12 * (n : ℤ) - 6 := by
    have h := sum_Y6_ge6 n (by omega)
    have hsub1 : 12 * n ≤ 4 * n ^ 2 := by nlinarith
    have hsub2_aux : 12 * n + 6 ≤ 4 * n ^ 2 := by nlinarith
    have hsub2 : 6 ≤ 4 * n ^ 2 - 12 * n := by omega
    have hz : ((∑ i : Fin n, Y6 (i.val + 1) : ℕ) : ℤ) =
        ((4 * n ^ 2 - 12 * n - 6 : ℕ) : ℤ) := congrArg Nat.cast h
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1] at hz
    push_cast at hz
    exact hz
  have hsum_id : 2 * ∑ i : Fin n, ((i.val + 1 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    have hz : ((2 * ∑ i : Fin n, (i.val + 1) : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast (sum_nat_id_fin n)
    push_cast at hz
    exact hz
  have hV : (n : ℤ) ^ 2 + 12 * (n : ℤ) - 33 ≤ 6 * (scheduleCost sched : ℤ) := by
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rfl
    linarith
  have hcl := targetT3_cleared n hn
  have hz_cl : 36 * (targetT3 n : ℤ) + 168 + (if n % 2 = 0 then (0 : ℤ) else 18) +
      (if n % 3 = 0 then (12 : ℤ) else 0) = 6 * (n : ℤ) ^ 2 + 72 * (n : ℤ) := by
    have hz : ((36 * targetT3 n + 168 + (if n % 2 = 0 then 0 else 18) +
        (if n % 3 = 0 then 12 else 0) : ℕ) : ℤ) = ((6 * n ^ 2 + 72 * n : ℕ) : ℤ) :=
      congrArg Nat.cast hcl
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ite,
      Nat.cast_ofNat, Nat.cast_zero] at hz
    exact hz
  have hgap : (168 : ℤ) ≤ 168 + (if n % 2 = 0 then (0 : ℤ) else 18) +
      (if n % 3 = 0 then (12 : ℤ) else 0) := by
    split_ifs <;> omega
  have h36 : 36 * (targetT3 n : ℤ) ≤ 36 * (scheduleCost sched : ℤ) + 30 := by
    linarith
  omega

/-! ### Public Theorems for `Solution.lean` -/

theorem thm20_proof (n : ℕ) (hn : 7 ≤ n) :
    ∃ opt : ℕ, IsOptimalTime n 3 opt ∧
      36 * opt + 168 + (if n % 2 = 0 then 0 else 18) + (if n % 3 = 0 then 12 else 0) =
        6 * n ^ 2 + 72 * n := by
  refine ⟨targetT3 n, ⟨⟨optSched3 n, optSched3_valid n hn, optSched3_cost n hn⟩, ?_⟩,
    targetT3_cleared n hn⟩
  intro sched hv
  exact thm20_lower_bound hn sched hv

theorem cor21_proof (n : ℕ) (hn : 13 ≤ n) :
    ∀ optPrev optCurr : ℕ,
      IsOptimalTime (n - 6) 3 optPrev →
      IsOptimalTime n 3 optCurr →
      optCurr = optPrev + 2 * n + 6 := by
  intro optPrev optCurr hprev hcurr
  obtain ⟨op, hop, _⟩ := thm20_proof (n - 6) (by omega)
  obtain ⟨oc, hoc, _⟩ := thm20_proof n (by omega)
  have hp_eq : optPrev = targetT3 (n - 6) :=
    hprev.unique ⟨⟨optSched3 (n - 6), optSched3_valid (n - 6) (by omega), optSched3_cost (n - 6) (by omega)⟩,
      fun s hs => thm20_lower_bound (by omega) s hs⟩
  have hc_eq : optCurr = targetT3 n :=
    hcurr.unique ⟨⟨optSched3 n, optSched3_valid n (by omega), optSched3_cost n (by omega)⟩,
      fun s hs => thm20_lower_bound (by omega) s hs⟩
  have hstep := targetT3_step (n - 6) (by omega)
  rw [show n - 6 + 6 = n by omega] at hstep
  omega

end BridgeTorch
