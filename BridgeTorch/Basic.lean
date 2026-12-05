module

public import BridgeTorch.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Shared Infrastructure (`BridgeTorch.Basic`)

Common optimality-uniqueness, arithmetic (`ceilDiv`), cost, and schedule-composition
lemmas used by both the single-bridge and star-graph formalizations.
-/

namespace BridgeTorch

open scoped BigOperators

/-! ### Ceiling Division (`ceilDiv`) -/

lemma ceilDiv_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ ceilDiv a b := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hb

lemma le_mul_ceilDiv {a b : ℕ} (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  omega

lemma mul_ceilDiv_sub_one_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    b * (ceilDiv a b - 1) < a := by
  have hpos : 1 ≤ ceilDiv a b := ceilDiv_pos ha hb
  have hmul : b * (ceilDiv a b - 1) + b = b * ceilDiv a b := by
    calc b * (ceilDiv a b - 1) + b
        = b * (ceilDiv a b - 1 + 1) := by ring
      _ = b * ceilDiv a b := by rw [Nat.sub_add_cancel hpos]
  have hle : b * ceilDiv a b ≤ a + b - 1 := by
    unfold ceilDiv
    exact Nat.mul_div_le (a + b - 1) b
  omega

lemma ceilDiv_eq_iff {a b s : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ceilDiv a b = s ↔ b * (s - 1) < a ∧ a ≤ b * s ∧ 1 ≤ s := by
  constructor
  · rintro rfl
    exact ⟨mul_ceilDiv_sub_one_lt ha hb, le_mul_ceilDiv hb, ceilDiv_pos ha hb⟩
  · rintro ⟨hlt, hle, hs⟩
    have hpos : 1 ≤ ceilDiv a b := ceilDiv_pos ha hb
    have h1 : b * (ceilDiv a b - 1) < a := mul_ceilDiv_sub_one_lt ha hb
    have h2 : a ≤ b * ceilDiv a b := le_mul_ceilDiv hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_s | hgt_s
    · have hle1 : ceilDiv a b ≤ s - 1 := Nat.le_pred_of_lt hlt_s
      have : b * ceilDiv a b ≤ b * (s - 1) := Nat.mul_le_mul_left b hle1
      omega
    · have hle1 : s ≤ ceilDiv a b - 1 := Nat.le_pred_of_lt hgt_s
      have : b * s ≤ b * (ceilDiv a b - 1) := Nat.mul_le_mul_left b hle1
      omega

lemma ceilDiv_two_mul_self (b : ℕ) :
    ceilDiv (2 * b) 2 = b := by
  unfold ceilDiv
  omega

lemma two_mul_ceilDiv_two (n : ℕ) :
    2 * ceilDiv n 2 = if n % 2 = 0 then n else n + 1 := by
  unfold ceilDiv
  split_ifs <;> omega

/-! ### Optimality Uniqueness -/

theorem IsOptimalTime.unique {n c opt₁ opt₂ : ℕ}
    (h₁ : IsOptimalTime n c opt₁) (h₂ : IsOptimalTime n c opt₂) : opt₁ = opt₂ := by
  obtain ⟨s₁, hs₁, hc₁⟩ := h₁.1
  obtain ⟨s₂, hs₂, hc₂⟩ := h₂.1
  have h12 : opt₁ ≤ opt₂ := hc₂ ▸ h₁.2 s₂ hs₂
  have h21 : opt₂ ≤ opt₁ := hc₁ ▸ h₂.2 s₁ hs₁
  omega

theorem IsStarOptimalTime.unique {n k t opt₁ opt₂ : ℕ}
    (h₁ : IsStarOptimalTime n k t opt₁) (h₂ : IsStarOptimalTime n k t opt₂) :
    opt₁ = opt₂ := by
  obtain ⟨s₁, hs₁, hc₁⟩ := h₁.1
  obtain ⟨s₂, hs₂, hc₂⟩ := h₂.1
  have h12 : opt₁ ≤ opt₂ := hc₂ ▸ h₁.2 s₂ hs₂
  have h21 : opt₂ ≤ opt₁ := hc₁ ▸ h₂.2 s₁ hs₁
  omega

/-! ### Step Costs and Schedule Composition -/

@[simp] lemma stepCost_empty {n : ℕ} : stepCost (∅ : Finset (Fin n)) = 0 := by
  simp [stepCost]

lemma le_stepCost {n : ℕ} {m : Finset (Fin n)} {i : Fin n} (hi : i ∈ m) :
    i.val + 1 ≤ stepCost m :=
  Finset.le_sup (f := fun j : Fin n => j.val + 1) hi

lemma stepCost_pos {n : ℕ} {m : Finset (Fin n)} (hm : m.Nonempty) :
    1 ≤ stepCost m := by
  obtain ⟨i, hi⟩ := hm
  exact le_trans (by omega) (le_stepCost hi)

@[simp] lemma stepCost_singleton {n : ℕ} (i : Fin n) :
    stepCost ({i} : Finset (Fin n)) = i.val + 1 := by
  simp [stepCost]

lemma stepCost_pair {n : ℕ} (i j : Fin n) :
    stepCost ({i, j} : Finset (Fin n)) = max (i.val + 1) (j.val + 1) := by
  simp [stepCost, Finset.sup_insert]

lemma stepCost_le_iff {n : ℕ} {m : Finset (Fin n)} {b : ℕ} :
    stepCost m ≤ b ↔ ∀ i ∈ m, i.val + 1 ≤ b :=
  Finset.sup_le_iff

@[simp] lemma scheduleCost_nil {n : ℕ} :
    scheduleCost ([] : List (Finset (Fin n))) = 0 := rfl

@[simp] lemma scheduleCost_cons {n : ℕ} (m : Finset (Fin n)) (ms : List (Finset (Fin n))) :
    scheduleCost (m :: ms) = stepCost m + scheduleCost ms := rfl

lemma scheduleCost_append {n : ℕ} (s₁ s₂ : List (Finset (Fin n))) :
    scheduleCost (s₁ ++ s₂) = scheduleCost s₁ + scheduleCost s₂ := by
  simp [scheduleCost, List.map_append, List.sum_append]

/-- Final state reached after executing a sequence of steps from `s`. -/
def applySeq {n : ℕ} : BridgeState n → List (Finset (Fin n)) → BridgeState n
  | s, [] => s
  | s, m :: ms => applySeq (applyStep s m) ms

/-- Stepwise validity without imposing the terminal configuration condition. -/
def ValidMovesFrom {n : ℕ} (c : ℕ) : BridgeState n → List (Finset (Fin n)) → Prop
  | _, [] => True
  | s, m :: ms => ValidStep c s m ∧ ValidMovesFrom c (applyStep s m) ms

@[simp] lemma applySeq_nil {n : ℕ} (s : BridgeState n) : applySeq s [] = s := rfl

@[simp] lemma applySeq_cons {n : ℕ} (s : BridgeState n) (m : Finset (Fin n))
    (ms : List (Finset (Fin n))) :
    applySeq s (m :: ms) = applySeq (applyStep s m) ms := rfl

lemma applySeq_append {n : ℕ} (s : BridgeState n) (s₁ s₂ : List (Finset (Fin n))) :
    applySeq s (s₁ ++ s₂) = applySeq (applySeq s s₁) s₂ := by
  induction s₁ generalizing s with
  | nil => rfl
  | cons m ms ih => exact ih (applyStep s m)

lemma validMovesFrom_append {n : ℕ} (c : ℕ) (s : BridgeState n)
    (s₁ s₂ : List (Finset (Fin n))) :
    ValidMovesFrom c s (s₁ ++ s₂) ↔
      ValidMovesFrom c s s₁ ∧ ValidMovesFrom c (applySeq s s₁) s₂ := by
  induction s₁ generalizing s with
  | nil => simp [ValidMovesFrom]
  | cons m ms ih =>
    simp only [List.cons_append, ValidMovesFrom, applySeq_cons, ih (applyStep s m), and_assoc]

lemma validScheduleFrom_iff {n : ℕ} (c : ℕ) (s : BridgeState n)
    (sched : List (Finset (Fin n))) :
    ValidScheduleFrom c s sched ↔
      ValidMovesFrom c s sched ∧ applySeq s sched = ⟨∅, Bank.right⟩ := by
  induction sched generalizing s with
  | nil =>
    simp [ValidScheduleFrom, ValidMovesFrom, applySeq]
    constructor
    · rintro ⟨h1, h2⟩; cases s; simp_all
    · intro h; simp [h]
  | cons m ms ih =>
    simp only [ValidScheduleFrom, ValidMovesFrom, applySeq_cons, ih (applyStep s m), and_assoc]

lemma validScheduleFrom_append {n : ℕ} {c : ℕ} {s : BridgeState n}
    {s₁ s₂ : List (Finset (Fin n))}
    (h₁ : ValidMovesFrom c s s₁)
    (h₂ : ValidScheduleFrom c (applySeq s s₁) s₂) :
    ValidScheduleFrom c s (s₁ ++ s₂) := by
  rw [validScheduleFrom_iff] at h₂ ⊢
  rw [validMovesFrom_append, applySeq_append]
  exact ⟨⟨h₁, h₂.1⟩, h₂.2⟩

lemma person1Trips_append {n : ℕ} (s₁ s₂ : List (Finset (Fin n))) :
    person1Trips (s₁ ++ s₂) = person1Trips s₁ + person1Trips s₂ := by
  simp [person1Trips, List.countP_append]

/-- Embed a set of movers from `Fin k` into `Fin n` via `Fin.castLE`. -/
def embedMovers (n k : ℕ) (hkn : k ≤ n) (m : Finset (Fin k)) : Finset (Fin n) :=
  m.map (Fin.castLEEmb hkn)

lemma stepCost_embedMovers {n k : ℕ} (hkn : k ≤ n) (m : Finset (Fin k)) :
    stepCost (embedMovers n k hkn m) = stepCost m := by
  unfold stepCost embedMovers
  rw [Finset.sup_map]
  rfl

lemma scheduleCost_map_embedMovers {n k : ℕ} (hkn : k ≤ n) (sched : List (Finset (Fin k))) :
    scheduleCost (sched.map (embedMovers n k hkn)) = scheduleCost sched := by
  unfold scheduleCost
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun m _ => stepCost_embedMovers hkn m

lemma person1Trips_map_embedMovers {n k : ℕ} (hkn : k ≤ n) (sched : List (Finset (Fin k))) :
    person1Trips (sched.map (embedMovers n k hkn)) = person1Trips sched := by
  unfold person1Trips
  rw [List.countP_map]
  congr 1
  ext m
  simp [embedMovers]

lemma validScheduleFrom_map_embedMovers {n k c : ℕ} (hkn : k ≤ n)
    (s : BridgeState k) (sched : List (Finset (Fin k)))
    (hs : ValidScheduleFrom c s sched) :
    ValidScheduleFrom c ⟨s.left.map (Fin.castLEEmb hkn), s.torch⟩
      (sched.map (embedMovers n k hkn)) := by
  induction sched generalizing s with
  | nil =>
    obtain ⟨hl, ht⟩ := hs
    simp [ValidScheduleFrom, hl, ht]
  | cons m ms ih =>
    obtain ⟨⟨hne, hcard, hside⟩, hrest⟩ := hs
    refine ⟨?_, ?_⟩
    · refine ⟨hne.map, ?_, ?_⟩
      · simpa [embedMovers, Finset.card_map] using hcard
      · cases htb : s.torch <;> rw [htb] at hside
        · simpa [embedMovers, Finset.map_subset_map] using hside
        · intro i hi
          simp only [embedMovers, Finset.mem_map, Fin.castLEEmb_apply] at hi ⊢
          rcases hi with ⟨j', hj', hji'⟩
          rintro ⟨j, hj, hji⟩
          have heq : j = j' := Fin.ext (by
            have h1 : (j : ℕ) = (i : ℕ) := by simpa using congrArg Fin.val hji
            have h2 : (j' : ℕ) = (i : ℕ) := by simpa using congrArg Fin.val hji'
            omega)
          exact hside j' hj' (heq ▸ hj)
    · have happ :
          applyStep ⟨s.left.map (Fin.castLEEmb hkn), s.torch⟩ (embedMovers n k hkn m) =
            ⟨(applyStep s m).left.map (Fin.castLEEmb hkn), (applyStep s m).torch⟩ := by
        cases htb : s.torch
        · simp [applyStep, htb, embedMovers, Finset.map_sdiff]
        · simp [applyStep, htb, embedMovers, Finset.map_union]
      rw [happ]
      exact ih (applyStep s m) hrest

end BridgeTorch
