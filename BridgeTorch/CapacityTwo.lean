module

public import BridgeTorch.Basic

@[expose] public section

/-!
# Capacity-Two Bridge and Torch Problem (`BridgeTorch.CapacityTwo`)

Proves **Theorem 1** (`thm1_capacity_two_optimal`) and **Proposition 6**
(`prop6_min_person1_trips`) of Ern & Sayson (2026):
- Upper bounds via the recursive Rote/block optimal schedule `optSched2 n`.
- Theorem 1 global lower bound via exact LP dual weights `price2` (`λ = 5`).
- Proposition 6 trip lower bound via **Lemma 7** and layer-cake summation.
-/

namespace BridgeTorch

open scoped BigOperators

/-! ### Alternating Forward/Return Decomposition (for arbitrary capacity `c`) -/

/-- Forward (`Bank.left → Bank.right`) moves in a bridge schedule. -/
def forwardMoves {n : ℕ} : List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => []
  | [m] => [m]
  | m :: _ :: rest => m :: forwardMoves rest

/-- Return (`Bank.right → Bank.left`) moves in a bridge schedule. -/
def returnMoves {n : ℕ} : List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => []
  | [_] => []
  | _ :: r :: rest => r :: returnMoves rest

lemma schedule_decomp_aux {n c : ℕ} :
    ∀ k : ℕ, ∀ (s : BridgeState n) (_hs : s.torch = Bank.left)
      (sched : List (Finset (Fin n))), sched.length = k →
      ValidScheduleFrom c s sched →
      (forwardMoves sched).length = (returnMoves sched).length + 1 ∧
      (∀ T ∈ forwardMoves sched, T.Nonempty ∧ T.card ≤ c) ∧
      (∀ R ∈ returnMoves sched, R.Nonempty ∧ R.card ≤ c) ∧
      scheduleCost sched =
        ((forwardMoves sched).map stepCost).sum + ((returnMoves sched).map stepCost).sum ∧
      (∀ i : Fin n,
        (forwardMoves sched).countP (fun m => decide (i ∈ m)) =
          (returnMoves sched).countP (fun m => decide (i ∈ m)) + (if i ∈ s.left then 1 else 0)) ∧
      person1Trips sched =
        (forwardMoves sched).countP (fun m => decide (∃ i ∈ m, i.val = 0)) +
          (returnMoves sched).countP (fun m => decide (∃ i ∈ m, i.val = 0)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs sched hlen hv
    match sched with
    | [] =>
      exfalso
      have ht := hv.2
      rw [hs] at ht
      cases ht
    | [m] =>
      obtain ⟨⟨hne, hcard, hside⟩, hterm⟩ := hv
      rw [hs] at hside
      have hterm_left : s.left \ m = ∅ := by simpa [applyStep, hs] using hterm.1
      have hiff : ∀ i : Fin n, i ∈ m ↔ i ∈ s.left := fun i => by
        constructor
        · intro hi; exact hside hi
        · intro hi
          by_contra hnm
          have : i ∈ s.left \ m := Finset.mem_sdiff.mpr ⟨hi, hnm⟩
          rw [hterm_left] at this
          exact Finset.notMem_empty i this
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro T hT
        simp only [forwardMoves, List.mem_singleton] at hT
        exact hT ▸ ⟨hne, hcard⟩
      · intro R hR
        simp [returnMoves] at hR
      · simp [forwardMoves, returnMoves, scheduleCost]
      · intro i
        simp only [forwardMoves, returnMoves, List.countP_cons, List.countP_nil, Nat.zero_add]
        by_cases him : i ∈ m
        · have his : i ∈ s.left := (hiff i).mp him
          simp [him, his]
        · have hnis : i ∉ s.left := fun his => him ((hiff i).mpr his)
          simp [him, hnis]
      · simp [person1Trips, forwardMoves, returnMoves]
    | m :: r :: rest =>
      obtain ⟨⟨hm_ne, hm_card, hm_side⟩, ⟨hr_ne, hr_card, hr_side⟩, hrest⟩ := hv
      have hstep1 : applyStep s m = ⟨s.left \ m, Bank.right⟩ := by
        cases hsb : s.torch with
        | left => simp [applyStep, hsb]
        | right => rw [hsb] at hs; cases hs
      have hstep2 : applyStep (applyStep s m) r = ⟨(s.left \ m) ∪ r, Bank.left⟩ := by
        rw [hstep1]
        simp [applyStep]
      rw [hs] at hm_side
      rw [hstep1] at hr_side
      have hr_side' : ∀ i ∈ r, i ∉ s.left \ m := hr_side
      rw [hstep2] at hrest
      obtain ⟨hlen', hfwd', hret', hcost', hcnt', hp1'⟩ :=
        ih rest.length (by simp [← hlen]) ⟨(s.left \ m) ∪ r, Bank.left⟩ rfl rest rfl hrest
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [forwardMoves, returnMoves, List.length_cons]
        omega
      · intro T hT
        simp only [forwardMoves, List.mem_cons] at hT
        rcases hT with rfl | hT
        · exact ⟨hm_ne, hm_card⟩
        · exact hfwd' T hT
      · intro R hR
        simp only [returnMoves, List.mem_cons] at hR
        rcases hR with rfl | hR
        · exact ⟨hr_ne, hr_card⟩
        · exact hret' R hR
      · simp only [forwardMoves, returnMoves, scheduleCost, List.map_cons, List.sum_cons] at hcost' ⊢
        omega
      · intro i
        have hi' := hcnt' i
        simp only [forwardMoves, returnMoves, List.countP_cons, Finset.mem_union,
          Finset.mem_sdiff] at hi' ⊢
        by_cases him : i ∈ m
        · have his : i ∈ s.left := hm_side him
          by_cases hir : i ∈ r <;> simp [him, hir, his] at hi' ⊢ <;> omega
        · by_cases hir : i ∈ r
          · have hnis : i ∉ s.left := fun his => hr_side' i hir (Finset.mem_sdiff.mpr ⟨his, him⟩)
            simp [him, hir, hnis] at hi' ⊢; omega
          · by_cases his : i ∈ s.left <;> simp [him, hir, his] at hi' ⊢ <;> omega
      · simp only [person1Trips, forwardMoves, returnMoves, List.countP_cons] at hp1' ⊢
        omega

lemma schedule_decomp {n c : ℕ} (sched : List (Finset (Fin n))) (hv : ValidSchedule n c sched) :
    (forwardMoves sched).length = (returnMoves sched).length + 1 ∧
    (∀ T ∈ forwardMoves sched, T.Nonempty ∧ T.card ≤ c) ∧
    (∀ R ∈ returnMoves sched, R.Nonempty ∧ R.card ≤ c) ∧
    scheduleCost sched =
      ((forwardMoves sched).map stepCost).sum + ((returnMoves sched).map stepCost).sum ∧
    (∀ i : Fin n,
      (forwardMoves sched).countP (fun m => decide (i ∈ m)) =
        (returnMoves sched).countP (fun m => decide (i ∈ m)) + 1) ∧
    person1Trips sched =
      (forwardMoves sched).countP (fun m => decide (∃ i ∈ m, i.val = 0)) +
        (returnMoves sched).countP (fun m => decide (∃ i ∈ m, i.val = 0)) := by
  have h := schedule_decomp_aux sched.length ⟨Finset.univ, Bank.left⟩ rfl sched rfl hv
  simpa using h

lemma sum_countP_mul {n : ℕ} (ms : List (Finset (Fin n))) (w : Fin n → ℕ) :
    (∑ i : Fin n, ms.countP (fun m => decide (i ∈ m)) * w i) =
      (ms.map (fun m => ∑ i ∈ m, w i)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    have hstep : ∀ i : Fin n,
        (m :: ms).countP (fun x => decide (i ∈ x)) * w i =
          (if i ∈ m then w i else 0) + ms.countP (fun x => decide (i ∈ x)) * w i := by
      intro i
      by_cases hi : i ∈ m <;> simp [hi, Nat.add_mul, Nat.add_comm]
    calc (∑ i : Fin n, (m :: ms).countP (fun x => decide (i ∈ x)) * w i)
        = ∑ i : Fin n, ((if i ∈ m then w i else 0) + ms.countP (fun x => decide (i ∈ x)) * w i) := by
            simp_rw [hstep]
      _ = (∑ i : Fin n, if i ∈ m then w i else 0) +
            ∑ i : Fin n, ms.countP (fun x => decide (i ∈ x)) * w i :=
            Finset.sum_add_distrib
      _ = (∑ i ∈ m, w i) + ∑ i : Fin n, ms.countP (fun x => decide (i ∈ x)) * w i := by
            congr 1
            rw [← Finset.sum_filter]
            congr 1
            ext i
            simp

/-! ### Exact Target Formula & LP Dual Lower Bound (`c = 2`) -/

/-- Closed-form target time `⌊(n^2 + 12n - 20) / 4⌋` for `c = 2`, `n ≥ 2`. -/
def targetT2 (n : ℕ) : ℕ :=
  (n ^ 2 + 12 * n - 20) / 4

lemma targetT2_cleared (n : ℕ) (hn : 2 ≤ n) :
    8 * targetT2 n + (if n % 2 = 0 then 40 else 42) = 2 * n ^ 2 + 24 * n := by
  unfold targetT2
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : ((2 * m) ^ 2 + 12 * (2 * m) - 20) / 4 = m ^ 2 + 6 * m - 5 := by
      have h1 : 5 ≤ m ^ 2 + 6 * m := by nlinarith
      have heq : (2 * m) ^ 2 + 12 * (2 * m) - 20 = 4 * (m ^ 2 + 6 * m - 5) := by
        zify [h1, show 20 ≤ (2 * m) ^ 2 + 12 * (2 * m) by nlinarith]
        ring
      rw [heq, Nat.mul_div_right _ (by decide)]
    simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte, hdiv]
    zify [show 5 ≤ m ^ 2 + 6 * m by nlinarith]
    ring
  · have hm : 1 ≤ m := by omega
    have hdiv : ((2 * m + 1) ^ 2 + 12 * (2 * m + 1) - 20) / 4 = m ^ 2 + 7 * m - 2 := by
      have h1 : 2 ≤ m ^ 2 + 7 * m := by nlinarith
      have heq : (2 * m + 1) ^ 2 + 12 * (2 * m + 1) - 20 = 4 * (m ^ 2 + 7 * m - 2) + 1 := by
        zify [h1, show 20 ≤ (2 * m + 1) ^ 2 + 12 * (2 * m + 1) by nlinarith]
        ring
      rw [heq, show 4 * (m ^ 2 + 7 * m - 2) + 1 = 1 + 4 * (m ^ 2 + 7 * m - 2) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
      norm_num
    simp only [show ¬ ((2 * m + 1) % 2 = 0) by omega, ↓reduceIte, hdiv]
    zify [show 2 ≤ m ^ 2 + 7 * m by nlinarith]
    ring

lemma targetT2_step (k : ℕ) (hk : 2 ≤ k) :
    targetT2 (k + 2) = targetT2 k + (k + 2) + 5 := by
  have h1 := targetT2_cleared k hk
  have h2 := targetT2_cleared (k + 2) (by omega)
  have hmod : (k + 2) % 2 = k % 2 := by omega
  rw [hmod] at h2
  nlinarith

/-- Dual price `y(t)` for crossing time `t ≥ 1` in the `c = 2` LP lower bound (`λ = 5`). -/
def price2 (t : ℕ) : ℕ :=
  if t ≤ 2 then 0 else (3 * t - 4) / 2

lemma local_ineq_c2 {n : ℕ} (T : Finset (Fin n)) (hne : T.Nonempty) (hc : T.card ≤ 2) :
    (∑ i ∈ T, price2 (i.val + 1)) + 5 * (T.card - 1) ≤
      stepCost T + ∑ i ∈ T, (i.val + 1) := by
  have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hne
  rcases (by omega : T.card = 1 ∨ T.card = 2) with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, mul_zero,
      add_zero, stepCost_singleton]
    unfold price2
    split_ifs <;> omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.card_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, stepCost_pair]
    unfold price2
    split_ifs <;> omega

lemma return_ineq_c2 {n : ℕ} (R : Finset (Fin n)) (hne : R.Nonempty) (hc : R.card ≤ 2) :
    ∑ i ∈ R, (i.val + 1) ≤
      5 * (R.card - 1) + stepCost R + ∑ i ∈ R, price2 (i.val + 1) := by
  have hpos : 1 ≤ R.card := Finset.Nonempty.card_pos hne
  rcases (by omega : R.card = 1 ∨ R.card = 2) with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, mul_zero,
      zero_add, stepCost_singleton]
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.card_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, stepCost_pair]
    unfold price2
    split_ifs <;> omega

lemma price2_pair_sum (n : ℕ) (hn : 2 ≤ n) :
    price2 (n + 1) + price2 (n + 2) = 3 * n := by
  unfold price2
  split_ifs <;> omega

lemma sum_price2_exact (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Fin n, price2 (i.val + 1)) + 5 * (n - 1) =
      targetT2 n + ∑ i : Fin n, (i.val + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · decide
    · decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk : 2 ≤ k := by omega
      have ihk := ih k (by omega) hk
      have hsum_y :
          ∑ i : Fin (k + 2), price2 (i.val + 1) =
            (∑ i : Fin k, price2 (i.val + 1)) + price2 (k + 1) + price2 (k + 2) := by
        have h1 : ∀ m : ℕ, ∑ i : Fin (m + 1), price2 (i.val + 1) =
            (∑ i : Fin m, price2 (i.val + 1)) + price2 (m + 1) := fun m => by
          rw [Fin.sum_univ_castSucc]; rfl
        rw [h1 (k + 1), h1 k]
      have hsum_id :
          ∑ i : Fin (k + 2), (i.val + 1) =
            (∑ i : Fin k, (i.val + 1)) + (k + 1) + (k + 2) := by
        have h1 : ∀ m : ℕ, ∑ i : Fin (m + 1), (i.val + 1) =
            (∑ i : Fin m, (i.val + 1)) + (m + 1) := fun m => by
          rw [Fin.sum_univ_castSucc]; rfl
        rw [h1 (k + 1), h1 k]
      have hp := price2_pair_sum k hk
      have hT := targetT2_step k hk
      omega

private lemma sum_local_fwd_c2 {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty ∧ T.card ≤ 2) :
    (ms.map (fun T => ∑ i ∈ T, price2 (i.val + 1))).sum +
        5 * (ms.map (fun T => T.card - 1)).sum ≤
      (ms.map stepCost).sum + (ms.map (fun T => ∑ i ∈ T, (i.val + 1))).sum := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hT := hm T List.mem_cons_self
    have hloc := local_ineq_c2 T hT.1 hT.2
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons] at iht ⊢
    omega

private lemma sum_local_ret_c2 {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ R ∈ ms, R.Nonempty ∧ R.card ≤ 2) :
    (ms.map (fun R => ∑ i ∈ R, (i.val + 1))).sum ≤
      5 * (ms.map (fun R => R.card - 1)).sum + (ms.map stepCost).sum +
        (ms.map (fun R => ∑ i ∈ R, price2 (i.val + 1))).sum := by
  induction ms with
  | nil => simp
  | cons R rs ih =>
    have hR := hm R List.mem_cons_self
    have hrl := return_ineq_c2 R hR.1 hR.2
    have ihr := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons] at ihr ⊢
    omega

private lemma sum_card_sub_one_add_length {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty) :
    (ms.map (fun T => T.card - 1)).sum + ms.length = (ms.map Finset.card).sum := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos (hm T List.mem_cons_self)
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at iht ⊢
    omega

private lemma sum_countP_eq_sum_card {n : ℕ} (ms : List (Finset (Fin n))) :
    (∑ i : Fin n, ms.countP (fun m => decide (i ∈ m))) = (ms.map Finset.card).sum := by
  have h := sum_countP_mul ms (fun _ => (1 : ℕ))
  simpa only [mul_one, Finset.sum_const, smul_eq_mul] using h

theorem thm1_lower_bound {n : ℕ} (hn : 2 ≤ n) (sched : List (Finset (Fin n)))
    (hv : ValidSchedule n 2 sched) :
    targetT2 n ≤ scheduleCost sched := by
  obtain ⟨hlen, hfwd, hret, hcost, hcnt, _⟩ := schedule_decomp sched hv
  let fwd := forwardMoves sched
  let ret := returnMoves sched
  have hlen' : fwd.length = ret.length + 1 := hlen
  have hcost' : scheduleCost sched = (fwd.map stepCost).sum + (ret.map stepCost).sum := hcost
  let d : Fin n → ℕ := fun i => fwd.countP (fun m => decide (i ∈ m))
  let b : Fin n → ℕ := fun i => ret.countP (fun m => decide (i ∈ m))
  have hsum_fwd_le :
      (∑ i : Fin n, d i * price2 (i.val + 1)) + 5 * (fwd.map (fun T => T.card - 1)).sum ≤
        (fwd.map stepCost).sum + ∑ i : Fin n, d i * (i.val + 1) := by
    rw [sum_countP_mul, sum_countP_mul]
    exact sum_local_fwd_c2 fwd hfwd
  have hsum_ret_le :
      ∑ i : Fin n, b i * (i.val + 1) ≤
        5 * (ret.map (fun R => R.card - 1)).sum + (ret.map stepCost).sum +
          ∑ i : Fin n, b i * price2 (i.val + 1) := by
    rw [sum_countP_mul, sum_countP_mul]
    exact sum_local_ret_c2 ret hret
  have hcard_fwd : (fwd.map (fun T => T.card - 1)).sum + fwd.length = ∑ i : Fin n, d i := by
    rw [sum_card_sub_one_add_length fwd (fun T hT => (hfwd T hT).1)]
    exact (sum_countP_eq_sum_card fwd).symm
  have hcard_ret : (ret.map (fun R => R.card - 1)).sum + ret.length = ∑ i : Fin n, b i := by
    rw [sum_card_sub_one_add_length ret (fun R hR => (hret R hR).1)]
    exact (sum_countP_eq_sum_card ret).symm
  have hsum_db : ∑ i : Fin n, d i = (∑ i : Fin n, b i) + n := by
    have hcon : ∑ i : Fin n, d i = ∑ i : Fin n, (b i + 1) :=
      Finset.sum_congr rfl fun i _ => hcnt i
    rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcard_diff :
      (fwd.map (fun T => T.card - 1)).sum = (ret.map (fun R => R.card - 1)).sum + (n - 1) := by
    omega
  have hd_y : ∑ i : Fin n, d i * price2 (i.val + 1) =
      (∑ i : Fin n, b i * price2 (i.val + 1)) + ∑ i : Fin n, price2 (i.val + 1) := by
    have hcon : ∑ i : Fin n, d i * price2 (i.val + 1) =
        ∑ i : Fin n, (b i + 1) * price2 (i.val + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [show d i = b i + 1 from hcnt i]
    simp_rw [hcon, Nat.add_mul, one_mul, Finset.sum_add_distrib]
  have hd_id : ∑ i : Fin n, d i * (i.val + 1) =
      (∑ i : Fin n, b i * (i.val + 1)) + ∑ i : Fin n, (i.val + 1) := by
    have hcon : ∑ i : Fin n, d i * (i.val + 1) =
        ∑ i : Fin n, (b i + 1) * (i.val + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [show d i = b i + 1 from hcnt i]
    simp_rw [hcon, Nat.add_mul, one_mul, Finset.sum_add_distrib]
  have hcomb : (∑ i : Fin n, price2 (i.val + 1)) + 5 * (n - 1) ≤
      scheduleCost sched + ∑ i : Fin n, (i.val + 1) := by
    rw [hd_y, hd_id, hcard_diff] at hsum_fwd_le
    omega
  have hid := sum_price2_exact n hn
  omega

/-! ### Classical Optimal Construction (`optSched2`) -/

/-- Recursive classical optimal `c = 2` schedule for `n` people. -/
def optSched2 : (n : ℕ) → List (Finset (Fin n))
  | 0 => []
  | 1 => [{⟨0, by decide⟩}]
  | 2 => [{⟨0, by decide⟩, ⟨1, by decide⟩}]
  | 3 => [{⟨0, by decide⟩, ⟨1, by decide⟩}, {⟨0, by decide⟩}, {⟨0, by decide⟩, ⟨2, by decide⟩}]
  | k + 4 =>
    let pfx : List (Finset (Fin (k + 4))) :=
      [{⟨0, by omega⟩, ⟨1, by omega⟩}, {⟨0, by omega⟩},
       {⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩}, {⟨1, by omega⟩}]
    pfx ++ (optSched2 (k + 2)).map (embedMovers (k + 4) (k + 2) (by omega))
termination_by n => n

lemma optSched2_valid : ∀ n : ℕ, 1 ≤ n → ValidSchedule n 2 (optSched2 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      simp only [optSched2, ValidSchedule, ValidScheduleFrom, ValidStep, applyStep]
      refine ⟨⟨⟨⟨0, by decide⟩, Finset.mem_singleton_self _⟩, by decide, ?_⟩, ?_, trivial⟩
      · intro i _; exact Finset.mem_univ i
      · ext x; fin_cases x; simp
    | 2 =>
      simp only [optSched2, ValidSchedule, ValidScheduleFrom, ValidStep, applyStep]
      refine ⟨⟨⟨⟨0, by decide⟩, Finset.mem_insert_self _ _⟩, Finset.card_le_two, ?_⟩, ?_, trivial⟩
      · intro i _; simp
      · ext x; fin_cases x <;> simp
    | 3 =>
      simp only [optSched2, ValidSchedule, ValidScheduleFrom, ValidStep, applyStep]
      refine ⟨⟨⟨⟨0, by decide⟩, Finset.mem_insert_self _ _⟩, Finset.card_le_two, ?_⟩,
        ⟨⟨⟨0, by decide⟩, Finset.mem_singleton_self _⟩, by decide, ?_⟩,
        ⟨⟨⟨0, by decide⟩, Finset.mem_insert_self _ _⟩, Finset.card_le_two, ?_⟩, ?_, trivial⟩
      · intro i _; simp
      · intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; simp
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp
      · ext x; fin_cases x <;> simp
    | k + 4 =>
      let m0 : Finset (Fin (k + 4)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      let m1 : Finset (Fin (k + 4)) := {⟨0, by omega⟩}
      let m2 : Finset (Fin (k + 4)) := {⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩}
      let m3 : Finset (Fin (k + 4)) := {⟨1, by omega⟩}
      let pfx : List (Finset (Fin (k + 4))) := [m0, m1, m2, m3]
      have hpfx_valid : ValidMovesFrom 2 ⟨Finset.univ, Bank.left⟩ pfx := by
        simp only [pfx, ValidMovesFrom, ValidStep, applyStep]
        refine ⟨⟨⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩, Finset.card_le_two, by simp⟩,
          ⟨⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩,
            by simp only [m1, Finset.card_singleton]; omega, ?_⟩,
          ⟨⟨⟨k + 2, by omega⟩, Finset.mem_insert_self _ _⟩, Finset.card_le_two, ?_⟩,
          ⟨⟨⟨1, by omega⟩, Finset.mem_singleton_self _⟩,
            by simp only [m3, Finset.card_singleton]; omega, ?_⟩, trivial⟩
        · intro i hi
          simp only [m1, Finset.mem_singleton] at hi; subst hi
          simp [m0]
        · intro i hi
          simp only [m2, Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, m0, m1,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          rcases hi with rfl | rfl <;> dsimp only [Fin.val_mk] <;> omega
        · intro i hi
          simp only [m3, Finset.mem_singleton] at hi; subst hi
          simp [m0, m1, m2, Fin.ext_iff]
      have happ_eq :
          applySeq ⟨Finset.univ, Bank.left⟩ pfx =
            ⟨(Finset.univ : Finset (Fin (k + 2))).map (Fin.castLEEmb (by omega : k + 2 ≤ k + 4)),
              Bank.left⟩ := by
        simp only [pfx, applySeq, applyStep]
        congr 1
        ext x
        simp only [m0, m1, m2, m3, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Fin.castLEEmb_apply, Fin.ext_iff]
        constructor
        · intro hx
          refine ⟨⟨x.val, ?_⟩, rfl⟩
          omega
        · rintro ⟨y, hy⟩
          have hy_lt : y.val < k + 2 := y.isLt
          have hx_val : y.val = x.val := by simpa using hy
          omega
      have hsuff := validScheduleFrom_map_embedMovers (n := k + 4) (k := k + 2) (c := 2)
        (by omega) ⟨Finset.univ, Bank.left⟩ (optSched2 (k + 2)) (ih (k + 2) (by omega) (by omega))
      rw [← happ_eq] at hsuff
      unfold optSched2 ValidSchedule
      exact validScheduleFrom_append hpfx_valid hsuff

lemma optSched2_cost : ∀ n : ℕ, 2 ≤ n → scheduleCost (optSched2 n) = targetT2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 | 1 => omega
    | 2 =>
      unfold optSched2 scheduleCost targetT2
      simp [stepCost_pair]
    | 3 =>
      unfold optSched2 scheduleCost targetT2
      simp [stepCost_pair, stepCost_singleton]
    | k + 4 =>
      have hk : 2 ≤ k + 2 := by omega
      have ihk := ih (k + 2) (by omega) hk
      unfold optSched2
      rw [scheduleCost_append, scheduleCost_map_embedMovers, ihk]
      simp only [scheduleCost_cons, scheduleCost_nil, add_zero, stepCost_pair, stepCost_singleton]
      have hmax1 : max (0 + 1) (1 + 1) = 2 := by decide
      have hmax2 : max (k + 2 + 1) (k + 3 + 1) = k + 4 := by omega
      have hv0 : ((⟨0, by omega⟩ : Fin (k + 4)).val + 1) = 1 := rfl
      have hv1 : ((⟨1, by omega⟩ : Fin (k + 4)).val + 1) = 2 := rfl
      have hv2 : ((⟨k + 2, by omega⟩ : Fin (k + 4)).val + 1) = k + 3 := rfl
      have hv3 : ((⟨k + 3, by omega⟩ : Fin (k + 4)).val + 1) = k + 4 := rfl
      rw [hv0, hv1, hv2, hv3, hmax1, hmax2]
      have ht := targetT2_step (k + 2) (by omega)
      rw [show k + 2 + 2 = k + 4 by omega] at ht
      omega

lemma optSched2_p1_trips : ∀ n : ℕ, 1 ≤ n →
    person1Trips (optSched2 n) = 2 * ceilDiv n 2 - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      unfold optSched2 person1Trips ceilDiv
      decide
    | 2 =>
      unfold optSched2 person1Trips ceilDiv
      decide
    | 3 =>
      unfold optSched2 person1Trips ceilDiv
      decide
    | k + 4 =>
      have ihk := ih (k + 2) (by omega) (by omega)
      unfold optSched2
      rw [person1Trips_append, person1Trips_map_embedMovers, ihk]
      simp only [person1Trips, List.countP_cons, List.countP_nil]
      have c1 : (∃ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (k + 4))), i.val = 0) :=
        ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, rfl⟩
      have c2 : (∃ i ∈ ({⟨0, by omega⟩} : Finset (Fin (k + 4))), i.val = 0) :=
        ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, rfl⟩
      have c3 : ¬ (∃ i ∈ ({⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩} : Finset (Fin (k + 4))),
          i.val = 0) := by
        rintro ⟨i, hi, hi0⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
        omega
      have c4 : ¬ (∃ i ∈ ({⟨1, by omega⟩} : Finset (Fin (k + 4))), i.val = 0) := by
        rintro ⟨i, hi, hi0⟩
        simp only [Finset.mem_singleton, Fin.ext_iff] at hi
        omega
      simp only [decide_eq_true_eq, c1, c2, c3, c4, ↓reduceIte]
      have hceil : ceilDiv (k + 4) 2 = ceilDiv (k + 2) 2 + 1 := by unfold ceilDiv; omega
      have hpos : 1 ≤ ceilDiv (k + 2) 2 := ceilDiv_pos (by omega) (by decide)
      rw [hceil]
      omega

theorem thm1_proof (n : ℕ) (hn : 2 ≤ n) :
    ∃ opt : ℕ, IsOptimalTime n 2 opt ∧
      8 * opt + (if n % 2 = 0 then 40 else 42) = 2 * n ^ 2 + 24 * n ∧
      opt = (n ^ 2 + 12 * n - 20) / 4 := by
  refine ⟨targetT2 n, ⟨⟨optSched2 n, optSched2_valid n (by omega), optSched2_cost n hn⟩, ?_⟩,
    targetT2_cleared n hn, rfl⟩
  intro sched hv
  exact thm1_lower_bound hn sched hv

/-! ### Lemma 7 & Proposition 6 (Minimum Trips by Person 1) -/

private lemma list_sum_ge_layerCount (xs : List ℕ) (N : ℕ) :
    (∑ c ∈ Finset.Icc 1 N, xs.countP (fun x => decide (c ≤ x))) ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.sum_cons]
    have hsplit :
        (∑ c ∈ Finset.Icc 1 N,
            (xs.countP (fun y => decide (c ≤ y)) + if decide (c ≤ x) = true then 1 else 0)) =
          (∑ c ∈ Finset.Icc 1 N, xs.countP (fun y => decide (c ≤ y))) +
            ∑ c ∈ Finset.Icc 1 N, (if c ≤ x then 1 else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => by simp
    rw [hsplit]
    have hcard : (∑ c ∈ Finset.Icc 1 N, (if c ≤ x then 1 else 0)) ≤ x := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : (Finset.Icc 1 N).filter (fun c => c ≤ x) ⊆ Finset.Icc 1 x := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_Icc] at hc ⊢
        exact ⟨hc.1.1, hc.2⟩
      calc ((Finset.Icc 1 N).filter (fun c => c ≤ x)).card
          ≤ (Finset.Icc 1 x).card := Finset.card_le_card hsub
        _ = x := by simp
    omega

private lemma list_card_ge_cover {n : ℕ} (H : Finset (Fin n)) (ms : List (Finset (Fin n)))
    (hcov : ∀ p ∈ H, ∃ T ∈ ms, p ∈ T) (hc2 : ∀ T ∈ ms, T.card ≤ 2) :
    H.card ≤ 2 * ms.length := by
  have hsub : H ⊆ ms.foldr (· ∪ ·) (∅ : Finset (Fin n)) := by
    intro p hp
    obtain ⟨T, hT, hpT⟩ := hcov p hp
    clear hcov hc2
    induction ms with
    | nil => simp at hT
    | cons m ms ih =>
      simp only [List.mem_cons] at hT
      simp only [List.foldr_cons, Finset.mem_union]
      rcases hT with rfl | hT
      · left; exact hpT
      · right; exact ih hT
  have hfold : (ms.foldr (· ∪ ·) (∅ : Finset (Fin n))).card ≤ 2 * ms.length := by
    clear hsub hcov H
    induction ms with
    | nil => simp
    | cons m ms ih =>
      have hm := hc2 m List.mem_cons_self
      have ih' := ih (fun T hT => hc2 T (List.mem_cons_of_mem _ hT))
      simp only [List.foldr_cons, List.length_cons]
      exact le_trans (Finset.card_union_le _ _) (by omega)
  exact le_trans (Finset.card_le_card hsub) hfold

private lemma T2_layer_identity (n : ℕ) (hn : 3 ≤ n) :
    4 * n - 5 + ∑ c ∈ Finset.Icc 3 n, ((n - c) / 2 + 1) = targetT2 n + ceilDiv n 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | hn5
    · decide
    · decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk : 3 ≤ k := by omega
      have ihk := ih k (by omega) hk
      have hsplit : Finset.Icc 3 (k + 2) = {3, 4} ∪ Finset.Icc 5 (k + 2) := by
        ext c; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
        omega
      have hdisj : Disjoint ({3, 4} : Finset ℕ) (Finset.Icc 5 (k + 2)) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hc1 hc2
        omega
      have hshift :
          ∑ c ∈ Finset.Icc 5 (k + 2), ((k + 2 - c) / 2 + 1) =
            ∑ c ∈ Finset.Icc 3 k, ((k - c) / 2 + 1) := by
        refine Finset.sum_bij (fun c _ => c - 2) ?hi ?hinj ?hsurj ?hh
        · intro c hc; simp only [Finset.mem_Icc] at hc ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; exact ⟨b + 2, by omega, by omega⟩
        · intro c hc; simp only [Finset.mem_Icc] at hc; rw [show k + 2 - c = k - (c - 2) by omega]
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide), hshift]
      have h34 : ((k + 2 - 3) / 2 + 1) + ((k + 2 - 4) / 2 + 1) = k := by omega
      have hceil : ceilDiv (k + 2) 2 = ceilDiv k 2 + 1 := by unfold ceilDiv; omega
      have hT := targetT2_step k (by omega)
      omega

private lemma sum_card_plus_singletons {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty ∧ T.card ≤ 2) :
    (ms.map Finset.card).sum + ms.countP (fun T => decide (T.card = 1)) = 2 * ms.length := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hT := hm T List.mem_cons_self
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    have hpos := Finset.Nonempty.card_pos hT.1
    rcases (by omega : T.card = 1 ∨ T.card = 2) with h1 | h2
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons, h1,
        decide_true, ↓reduceIte]
      omega
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons, h2,
        show ¬ (2 = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma sum_card_eq_len_plus_pairs {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ R ∈ ms, R.Nonempty ∧ R.card ≤ 2) :
    (ms.map Finset.card).sum = ms.length + ms.countP (fun R => decide (R.card = 2)) := by
  induction ms with
  | nil => simp
  | cons R rs ih =>
    have hR := hm R List.mem_cons_self
    have ihr := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    have hpos := Finset.Nonempty.card_pos hR.1
    rcases (by omega : R.card = 1 ∨ R.card = 2) with h1 | h2
    · simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, h1,
        show ¬ (1 = 2) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, h2,
        decide_true, ↓reduceIte]
      omega

private lemma ret_cost_bound {n : ℕ} (p0 : Fin n) (hp0 : p0.val = 0) (ms : List (Finset (Fin n)))
    (hm : ∀ R ∈ ms, R.Nonempty ∧ R.card ≤ 2) :
    2 * ms.length ≤ (ms.map stepCost).sum + ms.countP (fun R => decide (p0 ∈ R)) := by
  induction ms with
  | nil => simp
  | cons R rs ih =>
    have hR := hm R List.mem_cons_self
    have ihr := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hmem : p0 ∈ R
    · have hpos := stepCost_pos hR.1
      simp only [hmem, decide_true, ↓reduceIte]
      omega
    · obtain ⟨j, hj⟩ := hR.1
      have hjne : j ≠ p0 := fun h => hmem (h ▸ hj)
      have hjpos : 1 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hjne (Fin.ext (by omega))
        omega
      have hcost2 : 2 ≤ stepCost R := le_trans (by omega) (le_stepCost hj)
      simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma fwd_layer2_bound {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty ∧ T.card ≤ 2) :
    ms.length ≤
      ms.countP (fun T => decide (2 ≤ stepCost T)) + ms.countP (fun T => decide (T.card = 1)) := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hT := hm T List.mem_cons_self
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.countP_cons]
    have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hT.1
    rcases (by omega : T.card = 1 ∨ T.card = 2) with h1 | h2
    · simp only [h1, decide_true, ↓reduceIte]
      omega
    · obtain ⟨x, y, hxy, hTxy⟩ := Finset.card_eq_two.mp h2
      have hcost2 : 2 ≤ stepCost T := by
        by_cases hx0 : x.val = 0
        · have hy0 : y.val ≠ 0 := fun h => hxy (Fin.ext (by omega))
          have hyT : y ∈ T := hTxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact le_trans (by omega) (le_stepCost hyT)
        · have hxT : x ∈ T := hTxy ▸ Finset.mem_insert_self _ _
          exact le_trans (by omega) (le_stepCost hxT)
      simp only [hcost2, decide_true, ↓reduceIte]
      omega

private lemma length_filter_eq_countP' {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : p a <;> simp [ha, ih]

theorem lem7_capacity_two {n : ℕ} (hn : 3 ≤ n) (sched : List (Finset (Fin n)))
    (hv : ValidSchedule n 2 sched) :
    let fwd := forwardMoves sched
    let ret := returnMoves sched
    let p0 : Fin n := ⟨0, by omega⟩
    let a := fwd.countP (fun T => decide (p0 ∈ T))
    let m := ret.countP (fun R => decide (R.card = 2))
    let s := fwd.countP (fun T => decide (T.card = 1))
    1 ≤ a ∧
    (scheduleCost sched : ℤ) + (a : ℤ) ≥
      (targetT2 n : ℤ) + (ceilDiv n 2 : ℤ) + 4 * (m : ℤ) + 3 * (s : ℤ) := by
  intro fwd ret p0 a m s
  obtain ⟨hlen, hfwd, hret, hcost, hcnt, _⟩ := schedule_decomp sched hv
  have hlen' : fwd.length = ret.length + 1 := hlen
  have hcost' : scheduleCost sched = (fwd.map stepCost).sum + (ret.map stepCost).sum := hcost
  have ha_pos : 1 ≤ a := by
    have := hcnt p0
    dsimp only [a, fwd, ret]
    omega
  refine ⟨ha_pos, ?_⟩
  have hsum_fwd_card : (fwd.map Finset.card).sum + s = 2 * fwd.length :=
    sum_card_plus_singletons fwd hfwd
  have hsum_ret_card : (ret.map Finset.card).sum = ret.length + m :=
    sum_card_eq_len_plus_pairs ret hret
  have hfwd_eq : fwd.length + 1 = n + m + s := by
    have hsum_d := (sum_countP_eq_sum_card fwd).symm
    have hsum_b := (sum_countP_eq_sum_card ret).symm
    have hsum_cnt : ∑ i : Fin n, fwd.countP (fun T => decide (i ∈ T)) =
        (∑ i : Fin n, ret.countP (fun R => decide (i ∈ R))) + n := by
      rw [Finset.sum_congr rfl (fun i _ => hcnt i), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hret_cost : 2 * ret.length ≤ (ret.map stepCost).sum + (a - 1) := by
    have hb : ret.countP (fun R => decide (p0 ∈ R)) = a - 1 := by
      have := hcnt p0; dsimp only [a, fwd, ret] at this ⊢; omega
    rw [← hb]
    exact ret_cost_bound p0 rfl ret hret
  have hfwd_layer1 : fwd.countP (fun T => decide (1 ≤ stepCost T)) = fwd.length := by
    rw [List.countP_eq_length]
    exact fun T hT => decide_eq_true (stepCost_pos (hfwd T hT).1)
  have hfwd_layer2 : fwd.length ≤ fwd.countP (fun T => decide (2 ≤ stepCost T)) + s :=
    fwd_layer2_bound fwd hfwd
  have hfwd_layer3 : ∀ c ∈ Finset.Icc 3 n,
      (n - c) / 2 + 1 ≤ fwd.countP (fun T => decide (c ≤ stepCost T)) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    let H : Finset (Fin n) := Finset.univ.filter (fun p => c ≤ p.val + 1)
    let fc := fwd.filter (fun T => decide (c ≤ stepCost T))
    have hcov : ∀ p ∈ H, ∃ T ∈ fc, p ∈ T := by
      intro p hp
      have hp' : c ≤ p.val + 1 := (Finset.mem_filter.mp hp).2
      have hdp : 1 ≤ fwd.countP (fun T => decide (p ∈ T)) := by
        have := hcnt p; dsimp only [fwd]; omega
      obtain ⟨T, hT, hpT⟩ : ∃ T ∈ fwd, p ∈ T := by
        by_contra hnone
        have hzero : fwd.countP (fun T => decide (p ∈ T)) = 0 := by
          rw [List.countP_eq_zero]
          intro T hT
          simp only [decide_eq_true_eq]
          exact fun hpT => hnone ⟨T, hT, hpT⟩
        omega
      refine ⟨T, List.mem_filter.mpr ⟨hT, decide_eq_true (le_trans hp' (le_stepCost hpT))⟩, hpT⟩
    have hc2 : ∀ T ∈ fc, T.card ≤ 2 := fun T hT => (hfwd T (List.mem_filter.mp hT).1).2
    have hcov_card := list_card_ge_cover H fc hcov hc2
    have hH_card : H.card = n + 1 - c := by
      have hico : (Finset.Ico (c - 1) n).card = n + 1 - c := by
        simp; omega
      rw [← hico]
      refine Finset.card_bij (fun p _ => p.val) ?hi ?hinj ?hsurj
      · intro p hp
        have := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_Ico]; omega
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro b hb
        rw [Finset.mem_Ico] at hb
        have hbc : c ≤ b + 1 := by omega
        exact ⟨⟨b, hb.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩, rfl⟩
    have hlen_fc : fc.length = fwd.countP (fun T => decide (c ≤ stepCost T)) := by
      simp [fc, length_filter_eq_countP']
    rw [hH_card, hlen_fc] at hcov_card
    omega
  have hlayer_total :
      (∑ c ∈ Finset.Icc 1 n, (fwd.map stepCost).countP (fun x => decide (c ≤ x))) ≤
        (fwd.map stepCost).sum :=
    list_sum_ge_layerCount (fwd.map stepCost) n
  have hcount_map : ∀ c : ℕ,
      (fwd.map stepCost).countP (fun x => decide (c ≤ x)) =
        fwd.countP (fun T => decide (c ≤ stepCost T)) := fun c => by
    rw [List.countP_map]; rfl
  simp_rw [hcount_map] at hlayer_total
  have hsplit1 : Finset.Icc 1 n = {1, 2} ∪ Finset.Icc 3 n := by
    ext c; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 n) := by
    rw [Finset.disjoint_left]; intro c hc1 hc2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hc1 hc2; omega
  rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_pair (by decide), hfwd_layer1] at hlayer_total
  have hsum3 : ∑ c ∈ Finset.Icc 3 n, ((n - c) / 2 + 1) ≤
      ∑ c ∈ Finset.Icc 3 n, fwd.countP (fun T => decide (c ≤ stepCost T)) :=
    Finset.sum_le_sum hfwd_layer3
  have hs_le_fwd : s ≤ fwd.length := by
    simpa [s] using List.countP_le_length (p := fun T => decide (T.card = 1)) (l := fwd)
  have hid := T2_layer_identity n hn
  zify [ha_pos, hs_le_fwd, show 5 ≤ 4 * n by omega] at hcost' hlen' hfwd_eq hret_cost hfwd_layer2 hlayer_total hsum3 hid ⊢
  linarith

theorem prop6_proof (n : ℕ) (hn : 1 ≤ n) :
    ∀ opt : ℕ, IsOptimalTime n 2 opt →
      (∃ sched : List (Finset (Fin n)),
        ValidSchedule n 2 sched ∧ scheduleCost sched = opt ∧
          person1Trips sched = 2 * ceilDiv n 2 - 1) ∧
      (∀ sched : List (Finset (Fin n)),
        ValidSchedule n 2 sched → scheduleCost sched = opt →
          2 * ceilDiv n 2 - 1 ≤ person1Trips sched) := by
  intro opt hopt
  constructor
  · refine ⟨optSched2 n, optSched2_valid n hn, ?_, optSched2_p1_trips n hn⟩
    have hopt_s : IsOptimalTime n 2 (scheduleCost (optSched2 n)) :=
      ⟨⟨optSched2 n, optSched2_valid n hn, rfl⟩, fun sched hv => ?_⟩
    · exact hopt_s.unique hopt
    · rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
      · obtain ⟨hlen, hfwd, _, hcost, _, _⟩ := schedule_decomp sched hv
        have hlen1 : 0 < (forwardMoves sched).length := by omega
        cases hf : forwardMoves sched with
        | nil => rw [hf] at hlen1; simp at hlen1
        | cons T ts =>
          have hT := hfwd T (hf ▸ List.mem_cons_self)
          have hcostT := stepCost_pos hT.1
          have hopt1 : scheduleCost (optSched2 1) = 1 := by
            simp [optSched2, scheduleCost, stepCost_singleton]
          rw [hopt1, hcost, hf]
          simp only [List.map_cons, List.sum_cons]
          omega
      · rw [optSched2_cost n hn2]
        exact thm1_lower_bound hn2 sched hv
  · intro sched hv hcost_eq
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · have hp1 := (schedule_decomp sched hv).2.2.2.2.2
      have hcnt0 := (schedule_decomp sched hv).2.2.2.2.1 ⟨0, by decide⟩
      have hc : (forwardMoves sched).countP (fun T => decide (∃ i ∈ T, i.val = 0)) ≥ 1 := by
        have h_eq : (forwardMoves sched).countP (fun T => decide (∃ i ∈ T, i.val = 0)) =
            (forwardMoves sched).countP (fun T => decide ((⟨0, by decide⟩ : Fin 1) ∈ T)) := by
          congr 1; ext T; simp
        omega
      have hceil1 : 2 * ceilDiv 1 2 - 1 = 1 := by unfold ceilDiv; decide
      omega
    · have hp1 := (schedule_decomp sched hv).2.2.2.2.2
      have hcnt0 := (schedule_decomp sched hv).2.2.2.2.1 ⟨0, by decide⟩
      have hc : (forwardMoves sched).countP (fun T => decide (∃ i ∈ T, i.val = 0)) ≥ 1 := by
        have h_eq : (forwardMoves sched).countP (fun T => decide (∃ i ∈ T, i.val = 0)) =
            (forwardMoves sched).countP (fun T => decide ((⟨0, by decide⟩ : Fin 2) ∈ T)) := by
          congr 1; ext T
          simp only [decide_eq_decide]
          exact ⟨fun ⟨i, hi, hi0⟩ => (by exact Fin.ext hi0 : i = ⟨0, by decide⟩) ▸ hi,
            fun h => ⟨_, h, rfl⟩⟩
        omega
      have hceil2 : 2 * ceilDiv 2 2 - 1 = 1 := by unfold ceilDiv; decide
      omega
    · obtain ⟨opt_t, hopt_t, _, _⟩ := thm1_proof n (by omega)
      have hopt_eq : opt = targetT2 n := by
        have : IsOptimalTime n 2 (targetT2 n) :=
          ⟨⟨optSched2 n, optSched2_valid n (by omega), optSched2_cost n (by omega)⟩,
            fun s' hs' => thm1_lower_bound (by omega) s' hs'⟩
        exact hopt.unique this
      rw [hopt_eq] at hcost_eq
      obtain ⟨ha_pos, hlem⟩ := lem7_capacity_two hn3 sched hv
      rw [hcost_eq] at hlem
      have hm_nn : (0 : ℤ) ≤ ↑((returnMoves sched).countP (fun R => decide (R.card = 2))) :=
        Nat.cast_nonneg _
      have hs_nn : (0 : ℤ) ≤ ↑((forwardMoves sched).countP (fun T => decide (T.card = 1))) :=
        Nat.cast_nonneg _
      have ha_ge : ceilDiv n 2 ≤ (forwardMoves sched).countP (fun T => decide (⟨0, by omega⟩ ∈ T)) := by
        omega
      have hp1_eq : person1Trips sched =
          2 * (forwardMoves sched).countP (fun T => decide (⟨0, by omega⟩ ∈ T)) - 1 := by
        have hp1 := (schedule_decomp sched hv).2.2.2.2.2
        have hcnt0 := (schedule_decomp sched hv).2.2.2.2.1 ⟨0, by omega⟩
        have h_eq1 : (forwardMoves sched).countP (fun T => decide (∃ i ∈ T, i.val = 0)) =
            (forwardMoves sched).countP (fun T => decide ((⟨0, by omega⟩ : Fin n) ∈ T)) := by
          congr 1; ext T
          simp only [decide_eq_decide]
          exact ⟨fun ⟨i, hi, hi0⟩ => (by exact Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hi,
            fun h => ⟨_, h, rfl⟩⟩
        have h_eq2 : (returnMoves sched).countP (fun R => decide (∃ i ∈ R, i.val = 0)) =
            (returnMoves sched).countP (fun R => decide ((⟨0, by omega⟩ : Fin n) ∈ R)) := by
          congr 1; ext R
          simp only [decide_eq_decide]
          exact ⟨fun ⟨i, hi, hi0⟩ => (by exact Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hi,
            fun h => ⟨_, h, rfl⟩⟩
        omega
      omega

end BridgeTorch
