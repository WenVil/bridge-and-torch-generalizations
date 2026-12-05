module

public import BridgeTorch.CapacityTwo

@[expose] public section

/-!
# Capacity-Three Bridge and Torch Initialization & LP Dual (`BridgeTorch.CapacityThreeInit`)

Establishes:
1. Decidable `List ℕ` schedule simulator `valid_and_cost_of_checkSched` for small concrete
   witnesses (`n = 1..12`).
2. Integerized LP dual (`D = 6`) for `c = 3` (Ern & Sayson 2026, Section 3.2:
   **Lemma 15**, **Lemma 16**, and **Proposition 17** with explicit nonnegative slack).
3. **Proposition 8** (`prop8_proof`): exact values `T_3(1)..T_3(6) = 1, 2, 3, 7, 9, 14`.
-/

namespace BridgeTorch

open scoped BigOperators

/-! ### Decidable Concrete Schedule Checker -/

/-- Convert a list of 0-based person indices into a `Finset (Fin n)`. -/
def listToFinset (n : ℕ) (mv : List ℕ) : Finset (Fin n) :=
  (mv.filterMap (fun x => if h : x < n then some (⟨x, h⟩ : Fin n) else none)).toFinset

lemma mem_listToFinset (n : ℕ) (mv : List ℕ) (p : Fin n) :
    p ∈ listToFinset n mv ↔ p.val ∈ mv := by
  unfold listToFinset
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hsome⟩
    split_ifs at hsome with hlt
    simp only [Option.some.injEq] at hsome
    rw [← hsome]
    exact hx
  · intro hp
    exact ⟨p.val, hp, by simp only [p.isLt, ↓reduceDIte]⟩

private lemma card_toFinset_filterMap_le {n : ℕ} (mv : List ℕ) :
    (listToFinset n mv).card ≤ mv.length := by
  classical
  unfold listToFinset
  have h1 :
      (mv.filterMap (fun x => if h : x < n then some (⟨x, h⟩ : Fin n) else none)).toFinset.card ≤
        (mv.filterMap (fun x => if h : x < n then some (⟨x, h⟩ : Fin n) else none)).length :=
    List.toFinset_card_le _
  have h2 :
      (mv.filterMap (fun x => if h : x < n then some (⟨x, h⟩ : Fin n) else none)).length ≤
        mv.length := by
    clear h1
    induction mv with
    | nil => simp
    | cons a mv ih =>
      rw [List.filterMap_cons]
      by_cases ha : a < n
      · simp [ha, ih]
      · simp [ha]
        exact le_trans ih (Nat.le_succ _)
  exact le_trans h1 h2

lemma stepCost_listToFinset (n : ℕ) (mv : List ℕ) (hlt : ∀ x ∈ mv, x < n) :
    stepCost (listToFinset n mv) = mv.foldr (fun x acc => max (x + 1) acc) 0 := by
  unfold listToFinset stepCost
  induction mv with
  | nil => simp
  | cons a mv ih =>
    have ha : a < n := hlt a List.mem_cons_self
    have ih' := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    simp only [List.filterMap_cons, ha, ↓reduceDIte, List.toFinset_cons, Finset.sup_insert,
      List.foldr_cons, ← ih']

def listIn (x : ℕ) (xs : List ℕ) : Bool := xs.any (· == x)

private lemma listIn_eq_true_iff (x : ℕ) (xs : List ℕ) : listIn x xs = true ↔ x ∈ xs := by
  simp [listIn]

def checkSchedAux (n c : ℕ) (left : List ℕ) (torchLeft : Bool) : List (List ℕ) → Bool
  | [] => (!torchLeft) && left.isEmpty
  | mv :: rest =>
    (!mv.isEmpty) && (mv.length ≤ c) &&
    mv.all (fun x => decide (x < n) && (listIn x left == torchLeft)) &&
    let left' :=
      if torchLeft then left.filter (fun x => !(listIn x mv))
      else (List.range n).filter (fun x => listIn x left || listIn x mv)
    checkSchedAux n c left' (!torchLeft) rest

/-- Purely decidable validity check for explicit `List (List ℕ)` schedules. -/
def checkSchedCost (n c : ℕ) (steps : List (List ℕ)) : Bool :=
  checkSchedAux n c (List.range n) true steps

/-- Expected total cost for an explicit `List (List ℕ)` schedule. -/
def listSchedCost (steps : List (List ℕ)) : ℕ :=
  (steps.map (fun mv => mv.foldr (fun x acc => max (x + 1) acc) 0)).sum

private lemma valid_of_checkSchedAux (n c : ℕ) :
    ∀ (steps : List (List ℕ)) (s : BridgeState n) (left : List ℕ) (torchLeft : Bool),
      (∀ p : Fin n, p ∈ s.left ↔ p.val ∈ left) →
      s.torch = (if torchLeft then Bank.left else Bank.right) →
      checkSchedAux n c left torchLeft steps = true →
      ValidScheduleFrom c s (steps.map (listToFinset n)) ∧
      scheduleCost (steps.map (listToFinset n)) = listSchedCost steps
  | [], s, left, torchLeft, hiff, htorch, hok => by
    simp only [checkSchedAux, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hok
    rcases hok with ⟨htf, hnil⟩
    have hempty : s.left = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      rw [hiff p, hnil]
      simp
    have hbank : s.torch = Bank.right := by rw [htorch, htf]; rfl
    refine ⟨⟨hempty, hbank⟩, rfl⟩
  | mv :: rest, s, left, torchLeft, hiff, htorch, hok => by
    simp only [checkSchedAux, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hmv_empty, hcard⟩, hall⟩, hrest⟩
    have hlt : ∀ x ∈ mv, x < n := fun x hx => (hall x hx).1
    have hne_mv : mv ≠ [] := by intro h; rw [h] at hmv_empty; cases hmv_empty
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil mv hne_mv
    have hmv_ne : (listToFinset n mv).Nonempty :=
      ⟨⟨x0, hlt x0 hx0⟩, (mem_listToFinset n mv _).mpr hx0⟩
    have hmv_card : (listToFinset n mv).card ≤ c :=
      le_trans (card_toFinset_filterMap_le mv) hcard
    have hside : match s.torch with
        | Bank.left => listToFinset n mv ⊆ s.left
        | Bank.right => ∀ p ∈ listToFinset n mv, p ∉ s.left := by
      cases htb : torchLeft
      · rw [htorch, htb]; simp only [Bool.false_eq_true, ↓reduceIte]
        intro p hp hp_left
        have hpmv := (mem_listToFinset n mv p).mp hp
        have hpleft := (hiff p).mp hp_left
        have heq := (hall p.val hpmv).2
        rw [htb] at heq
        have hf : listIn p.val left = false := by simpa using heq
        have htrue : listIn p.val left = true := (listIn_eq_true_iff _ _).mpr hpleft
        rw [htrue] at hf
        cases hf
      · rw [htorch, htb]; simp only [↓reduceIte]
        intro p hp
        have hpmv := (mem_listToFinset n mv p).mp hp
        have heq := (hall p.val hpmv).2
        rw [htb] at heq
        have ht' : listIn p.val left = true := by simpa using heq
        exact (hiff p).mpr ((listIn_eq_true_iff _ _).mp ht')
    let s' := applyStep s (listToFinset n mv)
    let left' :=
      if torchLeft then left.filter (fun x => !(listIn x mv))
      else (List.range n).filter (fun x => listIn x left || listIn x mv)
    have hiff' : ∀ p : Fin n, p ∈ s'.left ↔ p.val ∈ left' := by
      intro p
      cases htb : torchLeft
      · have hsb : s.torch = Bank.right := by rw [htorch, htb]; rfl
        simp only [s', left', applyStep, hsb, htb, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_union, List.mem_filter, List.mem_range, p.isLt, true_and,
          mem_listToFinset, hiff p, Bool.or_eq_true, listIn_eq_true_iff]
      · have hsb : s.torch = Bank.left := by rw [htorch, htb]; rfl
        simp only [s', left', applyStep, hsb, htb, ↓reduceIte, Finset.mem_sdiff,
          List.mem_filter, mem_listToFinset, hiff p, Bool.not_eq_true',
          ← Bool.not_eq_true (listIn p.val mv), listIn_eq_true_iff]
    have htorch' : s'.torch = (if !torchLeft then Bank.left else Bank.right) := by
      cases htb : torchLeft <;> simp [s', applyStep, htorch, htb]
    have hrest_res := valid_of_checkSchedAux n c rest s' left' (!torchLeft) hiff' htorch' hrest
    refine ⟨⟨⟨hmv_ne, hmv_card, hside⟩, hrest_res.1⟩, ?_⟩
    simp only [List.map_cons, scheduleCost, List.sum_cons, listSchedCost] at hrest_res ⊢
    rw [stepCost_listToFinset n mv hlt]
    omega

lemma valid_and_cost_of_checkSched (n c : ℕ) (steps : List (List ℕ))
    (hok : checkSchedCost n c steps = true) :
    ValidSchedule n c (steps.map (listToFinset n)) ∧
    scheduleCost (steps.map (listToFinset n)) = listSchedCost steps := by
  unfold checkSchedCost at hok
  exact valid_of_checkSchedAux n c steps ⟨Finset.univ, Bank.left⟩ (List.range n) true
    (fun p => by simp [p.isLt]) rfl hok

/-! ### Integerized Capacity-Three LP Dual (Denominator `D = 6`) -/

/-- Six times the dual weight `y_t` from Ern & Sayson (2026, Lemma 15), `t = i.val + 1`. -/
def Y6 (t : ℕ) : ℕ :=
  if t ≤ 3 then 0
  else if t = 4 then 12
  else if t = 5 then 24
  else if t = 6 then 30
  else 8 * t - 16

private lemma Y6_le_8_sub_16 {t : ℕ} (_ht : 2 ≤ t) : Y6 t ≤ 8 * t - 16 := by
  unfold Y6; split_ifs <;> omega

private lemma Y6_le_12_sub_36 {t : ℕ} (_ht : 3 ≤ t) : Y6 t ≤ 12 * t - 36 := by
  unfold Y6; split_ifs <;> omega

private lemma Y6_le_12_sub_42 {t : ℕ} (_ht : 6 ≤ t) : Y6 t ≤ 12 * t - 42 := by
  unfold Y6; split_ifs <;> omega

private lemma Y6_ge_6_sub_18 {t : ℕ} (_ht : 1 ≤ t) : (6 * (t : ℤ) - 18 : ℤ) ≤ (Y6 t : ℤ) := by
  unfold Y6; split_ifs <;> omega

/-- Six times the forward local slack of Lemma 15 on `T : Finset (Fin n)`. -/
def fwdSlack6 {n : ℕ} (T : Finset (Fin n)) : ℤ :=
  6 * (stepCost T : ℤ) + 6 * ∑ i ∈ T, ((i.val + 1 : ℕ) : ℤ) -
    ∑ i ∈ T, (Y6 (i.val + 1) : ℤ) - 27 * ((T.card - 1 : ℕ) : ℤ)

/-- Six times the return local slack `g(R)` of Lemma 16 on `R : Finset (Fin n)`. -/
def retSlack6 {n : ℕ} (R : Finset (Fin n)) : ℤ :=
  27 * ((R.card - 1 : ℕ) : ℤ) + 6 * (stepCost R : ℤ) +
    ∑ i ∈ R, ((Y6 (i.val + 1) : ℤ) - 6 * ((i.val + 1 : ℕ) : ℤ))

private lemma finset_card_three_sorted {α : Type*} [LinearOrder α] {T : Finset α}
    (h3 : T.card = 3) : ∃ a b c : α, a < b ∧ b < c ∧ T = {a, b, c} := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' hne
  have ha : a ∈ T := Finset.min'_mem T hne
  let T' := T.erase a
  have h2 : T'.card = 2 := by rw [Finset.card_erase_of_mem ha, h3]
  obtain ⟨x, y, hxy, hxT⟩ := Finset.card_eq_two.mp h2
  have hax : a < x :=
    lt_of_le_of_ne
      (Finset.min'_le T x (Finset.mem_of_mem_erase (hxT ▸ Finset.mem_insert_self _ _)))
      (fun heq => by
        have : a ∈ T' := heq ▸ hxT ▸ Finset.mem_insert_self _ _
        exact Finset.notMem_erase a T this)
  have hay : a < y :=
    lt_of_le_of_ne
      (Finset.min'_le T y
        (Finset.mem_of_mem_erase (hxT ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      (fun heq => by
        have : a ∈ T' := heq ▸ hxT ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.notMem_erase a T this)
  have hT_eq : T = insert a T' := (Finset.insert_erase ha).symm
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨a, x, y, hax, hlt, ?_⟩
    rw [hT_eq, hxT]
  · refine ⟨a, y, x, hay, hgt, ?_⟩
    rw [hT_eq, hxT, Finset.pair_comm]

lemma local_ineq_c3 {n : ℕ} (T : Finset (Fin n)) (hne : T.Nonempty) (hc : T.card ≤ 3) :
    0 ≤ fwdSlack6 T := by
  have hpos := Finset.Nonempty.card_pos hne
  rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [fwdSlack6, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self,
      Nat.cast_zero, mul_zero, sub_zero, stepCost_singleton]
    have hy : Y6 (a.val + 1) ≤ 12 * (a.val + 1) := by unfold Y6; split_ifs <;> omega
    omega
  · obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, b, hab, hTab⟩ : ∃ a b : Fin n, a < b ∧ T = {a, b} := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, hT⟩
      · exact ⟨y, x, hgt, by rw [hT, Finset.pair_comm]⟩
    subst hTab
    have hne_ab : a ≠ b := hab.ne
    have hval : a.val < b.val := hab
    have hmax : stepCost ({a, b} : Finset (Fin n)) = b.val + 1 := by
      rw [stepCost_pair]; omega
    simp only [fwdSlack6, Finset.sum_pair hne_ab, Finset.card_pair hne_ab, hmax]
    have hcard : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
    rw [hcard]
    rcases (by omega : a.val = 0 ∨ 1 ≤ a.val) with ha0 | ha1
    · have hy_a : Y6 (a.val + 1) = 0 := by rw [ha0]; decide
      have htb : b.val + 1 = 2 ∨ 3 ≤ b.val + 1 := by omega
      rcases htb with hb2 | hb3
      · have hy_b : Y6 (b.val + 1) = 0 := by rw [hb2]; decide
        omega
      · have hy_b := Y6_le_12_sub_36 hb3
        omega
    · have hy_a := Y6_le_8_sub_16 (by omega : 2 ≤ a.val + 1)
      have hy_b := Y6_le_8_sub_16 (by omega : 2 ≤ b.val + 1)
      omega
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted h3
    have hne_ab : a ≠ b := hab.ne
    have hne_ac : a ≠ c := (hab.trans hbc).ne
    have hne_bc : b ≠ c := hbc.ne
    have hnin_a : a ∉ ({b, c} : Finset (Fin n)) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hne_ab, hne_ac]
    have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnin_a, Finset.card_pair hne_bc]
    have hmax : stepCost ({a, b, c} : Finset (Fin n)) = c.val + 1 := by
      unfold stepCost
      simp only [Finset.sup_insert, Finset.sup_singleton]
      have ha : a.val < b.val := hab
      have hb : b.val < c.val := hbc
      omega
    simp only [fwdSlack6, Finset.sum_insert hnin_a, Finset.sum_pair hne_bc, hcard3, hmax]
    have hcard : ((3 - 1 : ℕ) : ℤ) = 2 := rfl
    rw [hcard]
    have ha : a.val < b.val := hab
    have hb : b.val < c.val := hbc
    rcases (by omega : a.val = 0 ∨ 1 ≤ a.val) with ha0 | ha1
    · have hy_a : Y6 (a.val + 1) = 0 := by rw [ha0]; decide
      rcases (by omega : b.val + 1 ≤ 4 ∨ b.val + 1 = 5 ∨ 6 ≤ b.val + 1) with hb4 | hb5 | hb6
      · have hy_b : Y6 (b.val + 1) ≤ 6 * (b.val + 1) - 12 := by unfold Y6; split_ifs <;> omega
        have hy_c := Y6_le_12_sub_36 (by omega : 3 ≤ c.val + 1)
        omega
      · have hy_b : Y6 (b.val + 1) = 24 := by rw [hb5]; decide
        have hy_c := Y6_le_12_sub_42 (by omega : 6 ≤ c.val + 1)
        omega
      · have hy_b := Y6_le_8_sub_16 (by omega : 2 ≤ b.val + 1)
        have hy_c := Y6_le_8_sub_16 (by omega : 2 ≤ c.val + 1)
        omega
    · have hy_a := Y6_le_8_sub_16 (by omega : 2 ≤ a.val + 1)
      have hy_b := Y6_le_8_sub_16 (by omega : 2 ≤ b.val + 1)
      have hy_c := Y6_le_8_sub_16 (by omega : 2 ≤ c.val + 1)
      omega

lemma return_ineq_c3 {n : ℕ} (R : Finset (Fin n)) (hne : R.Nonempty) (hc : R.card ≤ 3) :
    0 ≤ retSlack6 R ∧ (2 ≤ R.card → 9 ≤ retSlack6 R) := by
  have hpos := Finset.Nonempty.card_pos hne
  rcases (by omega : R.card = 1 ∨ R.card = 2 ∨ R.card = 3) with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [retSlack6, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self,
      Nat.cast_zero, mul_zero, zero_add, stepCost_singleton]
    exact ⟨by omega, fun h => by simp at h⟩
  · obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b : Fin n, a < b ∧ R = {a, b} := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, hR⟩
      · exact ⟨y, x, hgt, by rw [hR, Finset.pair_comm]⟩
    have hne_ab : a ≠ b := hab.ne
    have hval : a.val < b.val := hab
    have hmax : stepCost ({a, b} : Finset (Fin n)) = b.val + 1 := by rw [stepCost_pair]; omega
    simp only [retSlack6, Finset.sum_pair hne_ab, Finset.card_pair hne_ab, hmax]
    have hcard : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
    rw [hcard]
    have ha := Y6_ge_6_sub_18 (by omega : 1 ≤ a.val + 1)
    omega
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted h3
    have hne_ab : a ≠ b := hab.ne
    have hne_ac : a ≠ c := (hab.trans hbc).ne
    have hne_bc : b ≠ c := hbc.ne
    have hnin_a : a ∉ ({b, c} : Finset (Fin n)) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hne_ab, hne_ac]
    have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnin_a, Finset.card_pair hne_bc]
    have hmax : stepCost ({a, b, c} : Finset (Fin n)) = c.val + 1 := by
      unfold stepCost
      simp only [Finset.sup_insert, Finset.sup_singleton]
      have ha : a.val < b.val := hab
      have hb : b.val < c.val := hbc
      omega
    simp only [retSlack6, Finset.sum_insert hnin_a, Finset.sum_pair hne_bc, hcard3, hmax]
    have hcard : ((3 - 1 : ℕ) : ℤ) = 2 := rfl
    rw [hcard]
    have ha := Y6_ge_6_sub_18 (by omega : 1 ≤ a.val + 1)
    have hb := Y6_ge_6_sub_18 (by omega : 1 ≤ b.val + 1)
    omega

lemma sum_Y6_5 : ∑ i : Fin 5, Y6 (i.val + 1) = 36 := by
  decide

lemma sum_Y6_ge6 (n : ℕ) (hn : 6 ≤ n) :
    ∑ i : Fin n, Y6 (i.val + 1) = 4 * n ^ 2 - 12 * n - 6 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases (by omega : k = 5 ∨ 6 ≤ k) with rfl | hk6
    · decide
    · have ihk := ih hk6
      have hcast : ∑ i : Fin (k + 1), Y6 (i.val + 1) =
          (∑ i : Fin k, Y6 (i.val + 1)) + Y6 (k + 1) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hy : Y6 (k + 1) = 8 * (k + 1) - 16 := by
        unfold Y6; split_ifs <;> omega
      rw [hcast, ihk, hy, Nat.sub_sub, Nat.sub_sub]
      have h1 : 12 * k + 6 ≤ 4 * k ^ 2 := by nlinarith
      have h2 : 12 * (k + 1) + 6 ≤ 4 * (k + 1) ^ 2 := by nlinarith
      have h3 : 16 ≤ 8 * (k + 1) := by omega
      rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
      push_cast
      ring

lemma sum_nat_id_fin (n : ℕ) : 2 * ∑ i : Fin n, (i.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ i : Fin (k + 1), (i.val + 1) = (∑ i : Fin k, (i.val + 1)) + (k + 1) := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [h1, mul_add, ih]
    ring

private lemma sum_fwdSlack6_eq {n : ℕ} (fwd : List (Finset (Fin n))) :
    (fwd.map fwdSlack6).sum =
      6 * ((fwd.map stepCost).sum : ℤ) +
      6 * ((∑ i : Fin n, fwd.countP (fun T => decide (i ∈ T)) * (i.val + 1) : ℕ) : ℤ) -
      ((∑ i : Fin n, fwd.countP (fun T => decide (i ∈ T)) * Y6 (i.val + 1) : ℕ) : ℤ) -
      27 * (((fwd.map (fun T => T.card - 1)).sum : ℕ) : ℤ) := by
  rw [sum_countP_mul, sum_countP_mul]
  induction fwd with
  | nil => simp
  | cons T ts ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, fwdSlack6] at ih ⊢
    push_cast at ih ⊢
    omega

private lemma sum_retSlack6_eq {n : ℕ} (ret : List (Finset (Fin n))) :
    (ret.map retSlack6).sum =
      27 * (((ret.map (fun R => R.card - 1)).sum : ℕ) : ℤ) +
      6 * ((ret.map stepCost).sum : ℤ) +
      ((∑ i : Fin n, ret.countP (fun R => decide (i ∈ R)) * Y6 (i.val + 1) : ℕ) : ℤ) -
      6 * ((∑ i : Fin n, ret.countP (fun R => decide (i ∈ R)) * (i.val + 1) : ℕ) : ℤ) := by
  rw [sum_countP_mul, sum_countP_mul]
  induction ret with
  | nil => simp
  | cons R rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, retSlack6,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at ih ⊢
    push_cast at ih ⊢
    omega

private lemma sum_card_sub_one_c3 {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty) :
    (ms.map (fun T => T.card - 1)).sum + ms.length = (ms.map Finset.card).sum := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos (hm T List.mem_cons_self)
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at iht ⊢
    omega

lemma sum_fwdSlack6_nonneg {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty ∧ T.card ≤ 3) :
    0 ≤ (ms.map fwdSlack6).sum := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hT := hm T List.mem_cons_self
    have hloc := local_ineq_c3 T hT.1 hT.2
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma sum_retSlack6_nonneg {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ R ∈ ms, R.Nonempty ∧ R.card ≤ 3) :
    0 ≤ (ms.map retSlack6).sum := by
  induction ms with
  | nil => simp
  | cons R rs ih =>
    have hR := hm R List.mem_cons_self
    have hloc := (return_ineq_c3 R hR.1 hR.2).1
    have ihr := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma prop17_exact_slack {n : ℕ} (_hn : 1 ≤ n) (sched : List (Finset (Fin n)))
    (hv : ValidSchedule n 3 sched) :
    6 * (scheduleCost sched : ℤ) =
      (∑ i : Fin n, (Y6 (i.val + 1) : ℤ)) + 27 * ((n - 1 : ℕ) : ℤ) -
      6 * (∑ i : Fin n, ((i.val + 1 : ℕ) : ℤ)) +
      (forwardMoves sched |>.map fwdSlack6).sum +
      (returnMoves sched |>.map retSlack6).sum := by
  obtain ⟨hlen, hfwd, hret, hcost, hcnt, _⟩ := schedule_decomp sched hv
  let fwd := forwardMoves sched
  let ret := returnMoves sched
  have hlen' : fwd.length = ret.length + 1 := hlen
  have hcost' : scheduleCost sched = (fwd.map stepCost).sum + (ret.map stepCost).sum := hcost
  let d : Fin n → ℕ := fun i => fwd.countP (fun m => decide (i ∈ m))
  let b : Fin n → ℕ := fun i => ret.countP (fun m => decide (i ∈ m))
  have hsum_d : ∑ i : Fin n, d i = (fwd.map Finset.card).sum := by
    have h := sum_countP_mul fwd (fun _ => (1 : ℕ))
    simpa only [mul_one, Finset.sum_const, smul_eq_mul] using h
  have hsum_b : ∑ i : Fin n, b i = (ret.map Finset.card).sum := by
    have h := sum_countP_mul ret (fun _ => (1 : ℕ))
    simpa only [mul_one, Finset.sum_const, smul_eq_mul] using h
  have hsum_db : ∑ i : Fin n, d i = (∑ i : Fin n, b i) + n := by
    have hcon : ∑ i : Fin n, d i = ∑ i : Fin n, (b i + 1) :=
      Finset.sum_congr rfl fun i _ => hcnt i
    rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcf := sum_card_sub_one_c3 fwd (fun T hT => (hfwd T hT).1)
  have hcr := sum_card_sub_one_c3 ret (fun R hR => (hret R hR).1)
  have hcard_diff :
      (fwd.map (fun T => T.card - 1)).sum = (ret.map (fun R => R.card - 1)).sum + (n - 1) := by
    omega
  have hd_id : ∑ i : Fin n, d i * (i.val + 1) =
      (∑ i : Fin n, b i * (i.val + 1)) + ∑ i : Fin n, (i.val + 1) := by
    have hcon : ∑ i : Fin n, d i * (i.val + 1) = ∑ i : Fin n, (b i + 1) * (i.val + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [show d i = b i + 1 from hcnt i]
    simp_rw [hcon, Nat.add_mul, one_mul, Finset.sum_add_distrib]
  have hd_y : ∑ i : Fin n, d i * Y6 (i.val + 1) =
      (∑ i : Fin n, b i * Y6 (i.val + 1)) + ∑ i : Fin n, Y6 (i.val + 1) := by
    have hcon : ∑ i : Fin n, d i * Y6 (i.val + 1) = ∑ i : Fin n, (b i + 1) * Y6 (i.val + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [show d i = b i + 1 from hcnt i]
    simp_rw [hcon, Nat.add_mul, one_mul, Finset.sum_add_distrib]
  have hsf := sum_fwdSlack6_eq fwd
  have hsr := sum_retSlack6_eq ret
  change (forwardMoves sched |>.map fwdSlack6).sum = _ at hsf
  change (returnMoves sched |>.map retSlack6).sum = _ at hsr
  rw [hsf, hsr]
  have hz_card : (((fwd.map (fun T => T.card - 1)).sum : ℕ) : ℤ) =
      (((ret.map (fun R => R.card - 1)).sum : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ) := by
    exact_mod_cast hcard_diff
  have hz_id : ((∑ i : Fin n, d i * (i.val + 1) : ℕ) : ℤ) =
      ((∑ i : Fin n, b i * (i.val + 1) : ℕ) : ℤ) + ((∑ i : Fin n, (i.val + 1) : ℕ) : ℤ) := by
    exact_mod_cast hd_id
  have hz_y : ((∑ i : Fin n, d i * Y6 (i.val + 1) : ℕ) : ℤ) =
      ((∑ i : Fin n, b i * Y6 (i.val + 1) : ℕ) : ℤ) + ((∑ i : Fin n, Y6 (i.val + 1) : ℕ) : ℤ) := by
    exact_mod_cast hd_y
  have hz_cost : (scheduleCost sched : ℤ) =
      ((fwd.map stepCost).sum : ℤ) + ((ret.map stepCost).sum : ℤ) := by
    exact_mod_cast hcost'
  dsimp only [d, b] at hz_id hz_y
  rw [hz_card, hz_id, hz_y, hz_cost]
  push_cast
  ring

/-! ### Standalone List Helpers for Proposition 8 (`n = 1..6`) -/

private lemma list_sum_map_stepCost_ge_mem {n : ℕ} (ms : List (Finset (Fin n)))
    {T0 : Finset (Fin n)} (hmem : T0 ∈ ms) :
    stepCost T0 ≤ (ms.map stepCost).sum := by
  induction ms with
  | nil => simp at hmem
  | cons a as ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := ih hmem'; simp only [List.map_cons, List.sum_cons]; omega

private lemma list_sum_card_le_three_mul {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty ∧ T.card ≤ 3) :
    (ms.map Finset.card).sum ≤ 3 * ms.length := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hT := hm T List.mem_cons_self
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma list_sum_stepCost_ge_length {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty) :
    ms.length ≤ (ms.map stepCost).sum := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hpos := stepCost_pos (hm T List.mem_cons_self)
    have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma list_sum_stepCost_ge_mem_add {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty) {T0 : Finset (Fin n)} (hmem : T0 ∈ ms)
    {k : ℕ} (hk : k + 1 ≤ stepCost T0) :
    ms.length + k ≤ (ms.map stepCost).sum := by
  induction ms with
  | nil => simp at hmem
  | cons T ts ih =>
    have hT := hm T List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hts := list_sum_stepCost_ge_length ts (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      omega
    · have hpos := stepCost_pos hT
      have iht := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hmem'
      omega

private lemma mem_sum_retSlack6_ge_nine {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ R ∈ ms, R.Nonempty ∧ R.card ≤ 3) {R0 : Finset (Fin n)}
    (hmem : R0 ∈ ms) (hR0 : 9 ≤ retSlack6 R0) :
    9 ≤ (ms.map retSlack6).sum := by
  induction ms with
  | nil => simp at hmem
  | cons a as ih =>
    have ha := hm a List.mem_cons_self
    have ha_nn := (return_ineq_c3 a ha.1 ha.2).1
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have has := sum_retSlack6_nonneg as (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      omega
    · have := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hmem'
      omega

private lemma mem_fwdSlack6_le {n : ℕ} (ms : List (Finset (Fin n)))
    (hm : ∀ T ∈ ms, T.Nonempty ∧ T.card ≤ 3) {B : ℤ}
    (hsum : (ms.map fwdSlack6).sum ≤ B) :
    ∀ T ∈ ms, fwdSlack6 T ≤ B := by
  induction ms with
  | nil => intro _ h; simp at h
  | cons a as ih =>
    have ha := hm a List.mem_cons_self
    have ha_nn := local_ineq_c3 a ha.1 ha.2
    simp only [List.map_cons, List.sum_cons] at hsum
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hmem'
    · have has := sum_fwdSlack6_nonneg as (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      omega
    · exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) (by omega) T hmem'

private lemma sum_card_sub_one_even_of_three {n : ℕ} (ms : List (Finset (Fin n)))
    (h3 : ∀ T ∈ ms, T.card = 3) :
    2 ∣ (ms.map (fun T => T.card - 1)).sum := by
  induction ms with
  | nil => simp
  | cons T ts ih =>
    have hT3 := h3 T List.mem_cons_self
    have iht := ih (fun x hx => h3 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, hT3]
    omega

private lemma sum_card_sub_one_zero_of_one {n : ℕ} (ms : List (Finset (Fin n)))
    (h1 : ∀ R ∈ ms, R.card = 1) :
    (ms.map (fun R => R.card - 1)).sum = 0 := by
  induction ms with
  | nil => simp
  | cons R rs ih =>
    have hR1 := h1 R List.mem_cons_self
    have ihr := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, hR1, Nat.sub_self, zero_add, ihr]

private lemma list_countP_ge_one {α : Type*} (ms : List α) {p : α → Bool}
    {a : α} (ha : a ∈ ms) (hpa : p a = true) :
    1 ≤ ms.countP p := by
  induction ms with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp [hpa]
    · have := ih hmem; omega

private lemma list_countP_ge_two_of_ne {α : Type*} (ms : List α) {p : α → Bool}
    {a b : α} (ha : a ∈ ms) (hb : b ∈ ms) (hne : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ ms.countP p := by
  induction ms with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hne
        · exact hb'
      have h1 := list_countP_ge_one xs hb' hpb
      rw [hpa]
      simp only [↓reduceIte]
      omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have h1 := list_countP_ge_one xs ha' hpa
        rw [hpb]
        simp only [↓reduceIte]
        omega
      · have := ih ha' hb'
        omega

/-! ### Proposition 8: Base Values `T_3(1)..T_3(6) = 1, 2, 3, 7, 9, 14` -/

private def s3_1_steps : List (List ℕ) := [[0]]
private def s3_2_steps : List (List ℕ) := [[0, 1]]
private def s3_3_steps : List (List ℕ) := [[0, 1, 2]]
private def s3_4_steps : List (List ℕ) := [[0, 1], [0], [0, 2, 3]]
private def s3_5_steps : List (List ℕ) := [[0, 1, 2], [0], [0, 3, 4]]
private def s3_6_steps : List (List ℕ) := [[0, 1], [0], [0, 2, 3], [0], [0, 4, 5]]

private lemma last_person_lower_bound {n c : ℕ} (hn : 1 ≤ n)
    (sched : List (Finset (Fin n))) (hv : ValidSchedule n c sched) :
    n ≤ scheduleCost sched := by
  obtain ⟨_, _, _, hcost, hcnt, _⟩ := schedule_decomp sched hv
  let pmax : Fin n := ⟨n - 1, by omega⟩
  have hdp : 1 ≤ (forwardMoves sched).countP (fun T => decide (pmax ∈ T)) := by
    have := hcnt pmax; omega
  obtain ⟨T, hT, hpT⟩ : ∃ T ∈ forwardMoves sched, pmax ∈ T := by
    by_contra hnone
    have hzero : (forwardMoves sched).countP (fun T => decide (pmax ∈ T)) = 0 := by
      rw [List.countP_eq_zero]
      intro T hT
      simp only [decide_eq_true_eq]
      exact fun hp => hnone ⟨T, hT, hp⟩
    omega
  have hstep : n ≤ stepCost T := by
    have := le_stepCost hpT
    dsimp only [pmax] at this
    omega
  have hsum := list_sum_map_stepCost_ge_mem (forwardMoves sched) hT
  omega

private lemma lb_c3_n4 (sched : List (Finset (Fin 4))) (hv : ValidSchedule 4 3 sched) :
    7 ≤ scheduleCost sched := by
  obtain ⟨hlen, hfwd, hret, hcost, hcnt, _⟩ := schedule_decomp sched hv
  let fwd := forwardMoves sched
  let ret := returnMoves sched
  have hlen' : fwd.length = ret.length + 1 := hlen
  have hcost' : scheduleCost sched = (fwd.map stepCost).sum + (ret.map stepCost).sum := hcost
  have hsum_d : ∑ i : Fin 4, fwd.countP (fun T => decide (i ∈ T)) = (fwd.map Finset.card).sum := by
    have h := sum_countP_mul fwd (fun _ => (1 : ℕ))
    simpa only [mul_one, Finset.sum_const, smul_eq_mul] using h
  have hsum_le : (fwd.map Finset.card).sum ≤ 3 * fwd.length := list_sum_card_le_three_mul fwd hfwd
  have hd_ge : 4 ≤ (fwd.map Finset.card).sum := by
    calc (4 : ℕ)
        = ∑ _i : Fin 4, (1 : ℕ) := by decide
      _ ≤ ∑ i : Fin 4, fwd.countP (fun T => decide (i ∈ T)) :=
          Finset.sum_le_sum fun i _ => by
            have hi : fwd.countP (fun T => decide (i ∈ T)) =
                ret.countP (fun R => decide (i ∈ R)) + 1 := hcnt i
            omega
      _ = (fwd.map Finset.card).sum := hsum_d
  have hfwd_ge2 : 2 ≤ fwd.length := by omega
  rcases (by omega : fwd.length = 2 ∨ 3 ≤ fwd.length) with hlen2 | hlen3
  · have hret1 : ret.length = 1 := by omega
    obtain ⟨T1, T2, hfwd_eq⟩ : ∃ T1 T2, fwd = [T1, T2] := by
      cases hf : fwd with
      | nil => rw [hf] at hlen2; simp at hlen2
      | cons T1 ts =>
        cases hts : ts with
        | nil => rw [hf, hts] at hlen2; simp at hlen2
        | cons T2 ts' =>
          cases hts' : ts' with
          | nil => exact ⟨T1, T2, rfl⟩
          | cons _ _ => rw [hf, hts, hts'] at hlen2; simp at hlen2
    obtain ⟨R1, hret_eq⟩ : ∃ R1, ret = [R1] := by
      cases hr : ret with
      | nil => rw [hr] at hret1; simp at hret1
      | cons R1 rs =>
        cases hrs : rs with
        | nil => exact ⟨R1, rfl⟩
        | cons _ _ => rw [hr, hrs] at hret1; simp at hret1
    have hT1 := hfwd T1 (show T1 ∈ fwd from hfwd_eq ▸ List.mem_cons_self)
    have hT2 := hfwd T2 (show T2 ∈ fwd from hfwd_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hR1 := hret R1 (show R1 ∈ ret from hret_eq ▸ List.mem_cons_self)
    have hcost_eq : scheduleCost sched = stepCost T1 + stepCost T2 + stepCost R1 := by
      rw [hcost', hfwd_eq, hret_eq]; simp
    have hcnt_i : ∀ i : Fin 4,
        (if i ∈ T1 then 1 else 0) + (if i ∈ T2 then 1 else 0) = (if i ∈ R1 then 1 else 0) + 1 := by
      intro i
      have hi := hcnt i
      change fwd.countP (fun T => decide (i ∈ T)) = ret.countP (fun R => decide (i ∈ R)) + 1 at hi
      rw [hfwd_eq, hret_eq] at hi
      simp only [List.countP_cons, List.countP_nil, zero_add] at hi
      by_cases h1 : i ∈ T1 <;> by_cases h2 : i ∈ T2 <;> by_cases h3 : i ∈ R1 <;> simp_all
    have h3 : (3 : Fin 4) ∈ T1 ∨ (3 : Fin 4) ∈ T2 := by
      have hi3 := hcnt_i (3 : Fin 4)
      by_contra hnone
      obtain ⟨hn1, hn2⟩ := not_or.mp hnone
      simp only [hn1, hn2, ↓reduceIte, add_zero] at hi3
      omega
    by_cases h01 : (0 : Fin 4) ∈ T1
    · by_cases h31 : (3 : Fin 4) ∈ T1
      · have hc1 : 4 ≤ stepCost T1 := le_stepCost h31
        have hcR : 1 ≤ stepCost R1 := stepCost_pos hR1.1
        have hnot_both : ¬ ((1 : Fin 4) ∈ T1 ∧ (2 : Fin 4) ∈ T1) := by
          intro ⟨h1, h2⟩
          have hsub : ({(0 : Fin 4), 1, 2, 3} : Finset (Fin 4)) ⊆ T1 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have h4card : ({(0 : Fin 4), 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
          have := Finset.card_le_card hsub
          omega
        have hc2 : 2 ≤ stepCost T2 := by
          rcases not_and_or.mp hnot_both with hn1 | hn2
          · have h12 : (1 : Fin 4) ∈ T2 := by
              have hc1 := hcnt_i (1 : Fin 4)
              by_cases h : (1 : Fin 4) ∈ T2
              · exact h
              · exfalso
                by_cases hr : (1 : Fin 4) ∈ R1 <;> simp only [hn1, h, hr, ↓reduceIte] at hc1 <;> omega
            exact le_trans (by decide) (le_stepCost h12)
          · have h22 : (2 : Fin 4) ∈ T2 := by
              have hc2 := hcnt_i (2 : Fin 4)
              by_cases h : (2 : Fin 4) ∈ T2
              · exact h
              · exfalso
                by_cases hr : (2 : Fin 4) ∈ R1 <;> simp only [hn2, h, hr, ↓reduceIte] at hc2 <;> omega
            exact le_trans (by decide) (le_stepCost h22)
        omega
      · have h32 : (3 : Fin 4) ∈ T2 := by
          rcases h3 with h31' | h32'
          · exact absurd h31' h31
          · exact h32'
        have hc2 : 4 ≤ stepCost T2 := le_stepCost h32
        have hcR : 1 ≤ stepCost R1 := stepCost_pos hR1.1
        have hc1 : 2 ≤ stepCost T1 := by
          by_contra hlt1
          have h10 : ∀ p ∈ T1, p = (0 : Fin 4) := by
            intro p hp
            have hle := le_stepCost hp
            have hv0 : p.val = 0 := by omega
            exact Fin.ext hv0
          have hT1_eq : T1 = {(0 : Fin 4)} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h01, h10⟩
          have hR1_sub : ∀ p ∈ R1, p ∈ T1 := by
            intro p hp
            have hcp := hcnt_i p
            by_contra hnT1
            by_cases hp2 : p ∈ T2 <;> simp only [hnT1, hp2, hp, ↓reduceIte] at hcp <;> omega
          have hR1_eq : R1 = {(0 : Fin 4)} := by
            refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
            · obtain ⟨r, hr⟩ := hR1.1
              have hrt := hR1_sub r hr
              rw [hT1_eq, Finset.mem_singleton] at hrt
              exact hrt ▸ hr
            · intro r hr
              have hrt := hR1_sub r hr
              rw [hT1_eq, Finset.mem_singleton] at hrt
              exact hrt
          have h_in_T2 : ∀ i : Fin 4, i ≠ (0 : Fin 4) → i ∈ T2 := by
            intro i hi0
            have hci := hcnt_i i
            have hiT1 : i ∉ T1 := by rw [hT1_eq, Finset.mem_singleton]; exact hi0
            have hiR1 : i ∉ R1 := by rw [hR1_eq, Finset.mem_singleton]; exact hi0
            by_cases hi2 : i ∈ T2
            · exact hi2
            · exfalso; simp only [hiT1, hiR1, hi2, ↓reduceIte] at hci; omega
          have h0_in_T2 : (0 : Fin 4) ∈ T2 := by
            have hc0 := hcnt_i (0 : Fin 4)
            have h0T1 : (0 : Fin 4) ∈ T1 := by rw [hT1_eq]; simp
            have h0R1 : (0 : Fin 4) ∈ R1 := by rw [hR1_eq]; simp
            by_cases h02 : (0 : Fin 4) ∈ T2
            · exact h02
            · exfalso; simp only [h0T1, h0R1, h02, ↓reduceIte] at hc0; omega
          have hsub : ({(0 : Fin 4), 1, 2, 3} : Finset (Fin 4)) ⊆ T2 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact h0_in_T2
            · exact h_in_T2 _ (by decide)
            · exact h_in_T2 _ (by decide)
            · exact h_in_T2 _ (by decide)
          have h4card : ({(0 : Fin 4), 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
          have := Finset.card_le_card hsub
          omega
        omega
    · have hcR : 2 ≤ stepCost R1 := by
        obtain ⟨r, hr⟩ := hR1.1
        have hr1 : r ∈ T1 := by
          have hcr := hcnt_i r
          by_contra hn1
          by_cases hr2 : r ∈ T2 <;> simp only [hn1, hr2, hr, ↓reduceIte] at hcr <;> omega
        have hrne : r ≠ (0 : Fin 4) := fun heq => h01 (heq ▸ hr1)
        have hrpos : 1 ≤ r.val := by
          have : r.val ≠ 0 := fun h => hrne (Fin.ext h)
          omega
        exact le_trans (by omega) (le_stepCost hr)
      have hc12 : 5 ≤ stepCost T1 + stepCost T2 := by
        have hpos1 := stepCost_pos hT1.1
        have hpos2 := stepCost_pos hT2.1
        rcases h3 with h31 | h32
        · have h3le := le_stepCost h31
          have h3val : ((3 : Fin 4).val + 1) = 4 := rfl
          omega
        · have h3le := le_stepCost h32
          have h3val : ((3 : Fin 4).val + 1) = 4 := rfl
          omega
      omega
  · have hsum_ret_ge : ret.length ≤ (ret.map stepCost).sum :=
      list_sum_stepCost_ge_length ret (fun R hR => (hret R hR).1)
    have hdp : 1 ≤ fwd.countP (fun T => decide ((3 : Fin 4) ∈ T)) := by
      have hi3 : fwd.countP (fun T => decide ((3 : Fin 4) ∈ T)) =
          ret.countP (fun R => decide ((3 : Fin 4) ∈ R)) + 1 := hcnt (3 : Fin 4)
      omega
    obtain ⟨T0, hT0, h3T0⟩ : ∃ T ∈ fwd, (3 : Fin 4) ∈ T := by
      by_contra hnone
      have hzero : fwd.countP (fun T => decide ((3 : Fin 4) ∈ T)) = 0 := by
        rw [List.countP_eq_zero]
        intro T hT
        simp only [decide_eq_true_eq]
        exact fun hp => hnone ⟨T, hT, hp⟩
      omega
    have hcostT0 : 3 + 1 ≤ stepCost T0 := le_stepCost h3T0
    have hfwd_ge_sum : fwd.length + 3 ≤ (fwd.map stepCost).sum :=
      list_sum_stepCost_ge_mem_add fwd (fun T hT => (hfwd T hT).1) hT0 hcostT0
    omega

private lemma lb_c3_n5 (sched : List (Finset (Fin 5))) (hv : ValidSchedule 5 3 sched) :
    9 ≤ scheduleCost sched := by
  have hprop := prop17_exact_slack (by decide : 1 ≤ 5) sched hv
  obtain ⟨_, hfwd, hret, _, _, _⟩ := schedule_decomp sched hv
  have hsf_nn := sum_fwdSlack6_nonneg (forwardMoves sched) hfwd
  have hsr_nn := sum_retSlack6_nonneg (returnMoves sched) hret
  have hsum_y : ∑ i : Fin 5, (Y6 (i.val + 1) : ℤ) = 36 := by
    exact_mod_cast sum_Y6_5
  have hsum_id : ∑ i : Fin 5, ((i.val + 1 : ℕ) : ℤ) = 15 := by decide
  rw [hsum_y, hsum_id] at hprop
  omega

private lemma fwdSlack6_fin6_facts (T : Finset (Fin 6)) (hne : T.Nonempty) (hc : T.card ≤ 3)
    (hsl : fwdSlack6 T ≤ 3) :
    2 ≤ T.card ∧
    (T.card = 2 → T = {⟨0, by decide⟩, ⟨1, by decide⟩}) ∧
    ((⟨0, by decide⟩ : Fin 6) ∈ T) ∧
    ((⟨2, by decide⟩ : Fin 6) ∈ T → T = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}) := by
  have hpos := Finset.Nonempty.card_pos hne
  rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exfalso
    simp only [fwdSlack6, Finset.sum_singleton, Finset.card_singleton, Nat.sub_self,
      Nat.cast_zero, mul_zero, sub_zero, stepCost_singleton] at hsl
    have hy : Y6 (a.val + 1) ≤ 12 * (a.val + 1) - 12 := by
      have ha6 : a.val < 6 := a.isLt
      unfold Y6; split_ifs <;> omega
    omega
  · obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b : Fin 6, a < b ∧ T = {a, b} := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, hT⟩
      · exact ⟨y, x, hgt, by rw [hT, Finset.pair_comm]⟩
    have hne_ab : a ≠ b := hab.ne
    have hval : a.val < b.val := hab
    have hb6 : b.val < 6 := b.isLt
    have hmax : stepCost ({a, b} : Finset (Fin 6)) = b.val + 1 := by rw [stepCost_pair]; omega
    simp only [fwdSlack6, Finset.sum_pair hne_ab, Finset.card_pair hne_ab, hmax] at hsl
    have hcard : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
    rw [hcard] at hsl
    have ha0 : a.val = 0 := by unfold Y6 at hsl; split_ifs at hsl <;> omega
    have hb1 : b.val = 1 := by unfold Y6 at hsl; split_ifs at hsl <;> omega
    have ha_eq : a = ⟨0, by decide⟩ := Fin.ext ha0
    have hb_eq : b = ⟨1, by decide⟩ := Fin.ext hb1
    subst ha_eq hb_eq
    refine ⟨by decide, fun _ => rfl, Finset.mem_insert_self _ _, fun h2in => ?_⟩
    exfalso
    revert h2in
    decide
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted h3
    have hne_ab : a ≠ b := hab.ne
    have hne_ac : a ≠ c := (hab.trans hbc).ne
    have hne_bc : b ≠ c := hbc.ne
    have hnin_a : a ∉ ({b, c} : Finset (Fin 6)) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hne_ab, hne_ac]
    have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnin_a, Finset.card_pair hne_bc]
    have hmax : stepCost ({a, b, c} : Finset (Fin 6)) = c.val + 1 := by
      unfold stepCost
      simp only [Finset.sup_insert, Finset.sup_singleton]
      have ha : a.val < b.val := hab
      have hb : b.val < c.val := hbc
      omega
    simp only [fwdSlack6, Finset.sum_insert hnin_a, Finset.sum_pair hne_bc, hcard3, hmax] at hsl
    have hcard : ((3 - 1 : ℕ) : ℤ) = 2 := rfl
    rw [hcard] at hsl
    have ha : a.val < b.val := hab
    have hb : b.val < c.val := hbc
    have hc6 : c.val < 6 := c.isLt
    have ha0 : a.val = 0 := by unfold Y6 at hsl; split_ifs at hsl <;> omega
    have ha_eq : a = ⟨0, by decide⟩ := Fin.ext ha0
    subst ha_eq
    have hy0 : Y6 ((⟨0, by decide⟩ : Fin 6).val + 1) = 0 := by decide
    simp only [hy0, Nat.cast_zero, zero_add] at hsl
    refine ⟨by omega, fun h => by omega, Finset.mem_insert_self _ _, fun h2in => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2in
    have hbc_cases : b.val = 1 ∧ c.val = 2 := by
      rcases h2in with h0 | h2b | h2c
      · exfalso; exact absurd h0 (by decide)
      · exfalso
        have hb_eq : b = ⟨2, by decide⟩ := h2b.symm
        subst hb_eq
        have hy2 : Y6 ((⟨2, by decide⟩ : Fin 6).val + 1) = 0 := by decide
        simp only [hy2, Nat.cast_zero, zero_add] at hsl
        have hcval : (⟨2, by decide⟩ : Fin 6).val < c.val := hb
        unfold Y6 at hsl
        split_ifs at hsl <;> omega
      · have hcv : c.val = 2 := by simpa [Fin.ext_iff] using h2c.symm
        omega
    have hb_eq : b = ⟨1, by decide⟩ := Fin.ext hbc_cases.1
    have hc_eq : c = ⟨2, by decide⟩ := Fin.ext hbc_cases.2
    rw [hb_eq, hc_eq]

private lemma lb_c3_n6 (sched : List (Finset (Fin 6))) (hv : ValidSchedule 6 3 sched) :
    14 ≤ scheduleCost sched := by
  by_contra hlt
  have hle13 : scheduleCost sched ≤ 13 := by omega
  have hprop := prop17_exact_slack (by decide : 1 ≤ 6) sched hv
  obtain ⟨hlen, hfwd, hret, _, hcnt, _⟩ := schedule_decomp sched hv
  have hsum_y : ∑ i : Fin 6, (Y6 (i.val + 1) : ℤ) = 66 := by
    exact_mod_cast sum_Y6_ge6 6 (le_refl 6)
  have hsum_id : ∑ i : Fin 6, ((i.val + 1 : ℕ) : ℤ) = 21 := by decide
  rw [hsum_y, hsum_id] at hprop
  have hret_single : ∀ R ∈ returnMoves sched, R.card = 1 := by
    intro R hR_mem
    have hR := hret R hR_mem
    have hpos := Finset.Nonempty.card_pos hR.1
    by_contra hne1
    have hge2 : 2 ≤ R.card := by omega
    have hsr_ge9 : 9 ≤ retSlack6 R := (return_ineq_c3 R hR.1 hR.2).2 hge2
    have hsr_rest := mem_sum_retSlack6_ge_nine (returnMoves sched) hret hR_mem hsr_ge9
    have hsf_nn := sum_fwdSlack6_nonneg (forwardMoves sched) hfwd
    omega
  have hsr_nn := sum_retSlack6_nonneg (returnMoves sched) hret
  have hsf_le3 : (forwardMoves sched |>.map fwdSlack6).sum ≤ 3 := by omega
  have hfwd_slack_le3 : ∀ T ∈ forwardMoves sched, fwdSlack6 T ≤ 3 :=
    mem_fwdSlack6_le (forwardMoves sched) hfwd hsf_le3
  have hfwd_facts : ∀ T ∈ forwardMoves sched,
      (T.card = 2 ∨ T.card = 3) ∧
      (T.card = 2 → T = {⟨0, by decide⟩, ⟨1, by decide⟩}) ∧
      ((⟨0, by decide⟩ : Fin 6) ∈ T) ∧
      ((⟨2, by decide⟩ : Fin 6) ∈ T → T = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}) := by
    intro T hT
    have hTc := hfwd T hT
    have hf := fwdSlack6_fin6_facts T hTc.1 hTc.2 (hfwd_slack_le3 T hT)
    exact ⟨by omega, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  have hc_sum : (forwardMoves sched |>.map (fun T => T.card - 1)).sum = 5 := by
    have hsum_d : ∑ i : Fin 6, (forwardMoves sched).countP (fun T => decide (i ∈ T)) =
        (forwardMoves sched |>.map Finset.card).sum := by
      have h := sum_countP_mul (forwardMoves sched) (fun _ => (1 : ℕ))
      simpa only [mul_one, Finset.sum_const, smul_eq_mul] using h
    have hsum_b : ∑ i : Fin 6, (returnMoves sched).countP (fun R => decide (i ∈ R)) =
        (returnMoves sched |>.map Finset.card).sum := by
      have h := sum_countP_mul (returnMoves sched) (fun _ => (1 : ℕ))
      simpa only [mul_one, Finset.sum_const, smul_eq_mul] using h
    have hsum_db : ∑ i : Fin 6, (forwardMoves sched).countP (fun T => decide (i ∈ T)) =
        (∑ i : Fin 6, (returnMoves sched).countP (fun R => decide (i ∈ R))) + 6 := by
      rw [Finset.sum_congr rfl fun i _ => hcnt i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hcf := sum_card_sub_one_c3 (forwardMoves sched) (fun T hT => (hfwd T hT).1)
    have hcr := sum_card_sub_one_c3 (returnMoves sched) (fun R hR => (hret R hR).1)
    have hret_sum_one := sum_card_sub_one_zero_of_one (returnMoves sched) hret_single
    omega
  have hhas_pair : ∃ Tp ∈ forwardMoves sched, Tp.card = 2 := by
    by_contra hno_pair
    have h3 : ∀ T ∈ forwardMoves sched, T.card = 3 := fun T hT => by
      rcases (hfwd_facts T hT).1 with h2 | h3
      · exact absurd ⟨T, hT, h2⟩ hno_pair
      · exact h3
    have h_even := sum_card_sub_one_even_of_three (forwardMoves sched) h3
    rw [hc_sum] at h_even
    omega
  obtain ⟨Tp, hTp_mem, hTp_card⟩ := hhas_pair
  have hTp_eq : Tp = {⟨0, by decide⟩, ⟨1, by decide⟩} := (hfwd_facts Tp hTp_mem).2.1 hTp_card
  have hp0_all : (forwardMoves sched).countP (fun T => decide ((⟨0, by decide⟩ : Fin 6) ∈ T)) =
      (forwardMoves sched).length := by
    rw [List.countP_eq_length]
    intro T hT
    exact decide_eq_true (hfwd_facts T hT).2.2.1
  have hb0_all : (returnMoves sched).countP (fun R => decide ((⟨0, by decide⟩ : Fin 6) ∈ R)) =
      (returnMoves sched).length := by
    have := hcnt ⟨0, by decide⟩
    omega
  have hret_only0 : ∀ R ∈ returnMoves sched, (⟨0, by decide⟩ : Fin 6) ∈ R := by
    rw [List.countP_eq_length] at hb0_all
    intro R hR
    exact of_decide_eq_true (hb0_all R hR)
  have hret_not1 : ∀ R ∈ returnMoves sched, (⟨1, by decide⟩ : Fin 6) ∉ R := by
    intro R hR h1
    have h0 := hret_only0 R hR
    have h1card := hret_single R hR
    have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 6)) ⊆ R := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2card : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 6)).card = 2 := by decide
    have := Finset.card_le_card hsub
    omega
  have hd1_eq1 : (forwardMoves sched).countP (fun T => decide ((⟨1, by decide⟩ : Fin 6) ∈ T)) = 1 := by
    have hzero : (returnMoves sched).countP (fun R => decide ((⟨1, by decide⟩ : Fin 6) ∈ R)) = 0 := by
      rw [List.countP_eq_zero]
      intro R hR
      simp only [decide_eq_true_eq]
      exact hret_not1 R hR
    have := hcnt ⟨1, by decide⟩
    omega
  have hdp2 : 1 ≤ (forwardMoves sched).countP (fun T => decide ((⟨2, by decide⟩ : Fin 6) ∈ T)) := by
    have := hcnt ⟨2, by decide⟩; omega
  obtain ⟨Tt, hTt_mem, h2Tt⟩ : ∃ T ∈ forwardMoves sched, (⟨2, by decide⟩ : Fin 6) ∈ T := by
    by_contra hnone
    have hzero : (forwardMoves sched).countP (fun T => decide ((⟨2, by decide⟩ : Fin 6) ∈ T)) = 0 := by
      rw [List.countP_eq_zero]
      intro T hT
      simp only [decide_eq_true_eq]
      exact fun hp => hnone ⟨T, hT, hp⟩
    omega
  have hTt_eq : Tt = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} :=
    (hfwd_facts Tt hTt_mem).2.2.2 h2Tt
  have h1_in_Tp : (⟨1, by decide⟩ : Fin 6) ∈ Tp := by rw [hTp_eq]; simp
  have h1_in_Tt : (⟨1, by decide⟩ : Fin 6) ∈ Tt := by rw [hTt_eq]; simp
  have hne_Tp_Tt : Tp ≠ Tt := by
    intro heq
    have hc_eq := congrArg Finset.card heq
    rw [hTp_card, hTt_eq] at hc_eq
    simp at hc_eq
  have hd1_ge2 :
      2 ≤ (forwardMoves sched).countP (fun T => decide ((⟨1, by decide⟩ : Fin 6) ∈ T)) :=
    list_countP_ge_two_of_ne (forwardMoves sched) hTp_mem hTt_mem hne_Tp_Tt
      (decide_eq_true h1_in_Tp) (decide_eq_true h1_in_Tt)
  omega

theorem prop8_proof :
    IsOptimalTime 1 3 1 ∧ IsOptimalTime 2 3 2 ∧ IsOptimalTime 3 3 3 ∧
    IsOptimalTime 4 3 7 ∧ IsOptimalTime 5 3 9 ∧ IsOptimalTime 6 3 14 := by
  have w1 := valid_and_cost_of_checkSched 1 3 s3_1_steps (by decide)
  have w2 := valid_and_cost_of_checkSched 2 3 s3_2_steps (by decide)
  have w3 := valid_and_cost_of_checkSched 3 3 s3_3_steps (by decide)
  have w4 := valid_and_cost_of_checkSched 4 3 s3_4_steps (by decide)
  have w5 := valid_and_cost_of_checkSched 5 3 s3_5_steps (by decide)
  have w6 := valid_and_cost_of_checkSched 6 3 s3_6_steps (by decide)
  refine ⟨⟨⟨_, w1.1, w1.2⟩, fun s hs => last_person_lower_bound (by decide) s hs⟩,
    ⟨⟨_, w2.1, w2.2⟩, fun s hs => last_person_lower_bound (by decide) s hs⟩,
    ⟨⟨_, w3.1, w3.2⟩, fun s hs => last_person_lower_bound (by decide) s hs⟩,
    ⟨⟨_, w4.1, w4.2⟩, lb_c3_n4⟩,
    ⟨⟨_, w5.1, w5.2⟩, lb_c3_n5⟩,
    ⟨⟨_, w6.1, w6.2⟩, lb_c3_n6⟩⟩

end BridgeTorch
