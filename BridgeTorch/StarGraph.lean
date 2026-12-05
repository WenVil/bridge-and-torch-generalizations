module

public import BridgeTorch.CapacityTwo

@[expose] public section

/-!
# Star-Graph Generalization (`BridgeTorch.StarGraph`)

Proves **Theorem 26** (`thm26_star_graph_optimal` and `thm26_star_floor_sum`) of
Ern & Sayson (2026, Section 4):
- **Upper bound (`optStar ≤ opt2`)**: Embed any valid `c = 2` single-bridge schedule
  onto edge `0` and torch `0` of the star graph `S(k)`.
- **Lower bound (`s * n - m * s * (s - 1) ≤ optStar`)**: Layer-cake counting over all
  people forcing outward moves without assuming zero return trips, using the exact identity
  `∑ u ∈ Icc 1 n, ceilDiv u (2 * m) = s * n - m * s * (s - 1)`.
- **Abundant-torch optimal construction (`ceilDiv n 2 ≤ t`)**: Parallel batch schedule
  over descending people using distinct torches globally, achieving equality.
- **Eqs. (17) and (18)**: Algebraic identity modulo `2 * m` and floor-sum form when
  `t = ceilDiv n 2`.
-/

namespace BridgeTorch

open scoped BigOperators

/-! ### List & Parallel-Step Helpers -/

private lemma list_nodup_fin_length_le {k : ℕ} (l : List (Fin k)) (hnd : l.Nodup) :
    l.length ≤ k := by
  classical
  calc l.length
      = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

private lemma pairwise_filterMap_of_nodup {α β : Type*} (l : List α) (hnd : l.Nodup)
    (f : α → Option β) {R : β → β → Prop}
    (hrel : ∀ a₁ a₂ b₁ b₂, a₁ ≠ a₂ → f a₁ = some b₁ → f a₂ = some b₂ → R b₁ b₂) :
    (l.filterMap f).Pairwise R := by
  have hpw : l.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnd
  clear hnd
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.pairwise_cons.mp hpw with ⟨ha, hl⟩
    cases hfa : f a with
    | none => simpa [hfa] using ih hl
    | some b =>
      simp only [hfa, List.filterMap_cons, List.pairwise_cons]
      refine ⟨fun b' hb' => ?_, ih hl⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb'
      exact hrel a a' b b' (ha a' ha') hfa hfa'

private lemma applyStarStep_personLoc_of_not_mem {n k t : ℕ} (st : StarState n k t)
    (step : List (StarMove n k t)) (p : Fin n) (hnone : ∀ mv ∈ step, p ∉ mv.movers) :
    (applyStarStep st step).personLoc p = st.personLoc p := by
  unfold applyStarStep
  induction step generalizing st with
  | nil => rfl
  | cons mv mvs ih =>
    have hmvs := ih (applyStarMove st mv) (fun x hx => hnone x (List.mem_cons_of_mem _ hx))
    have hnot : p ∉ mv.movers := hnone mv List.mem_cons_self
    simp only [List.foldl_cons]
    rw [hmvs]
    simp [applyStarMove, hnot]

private lemma applyStarStep_personLoc_of_mem {n k t : ℕ} (st : StarState n k t)
    (step : List (StarMove n k t))
    (hpw : step.Pairwise (fun a b => Disjoint a.movers b.movers))
    (mv : StarMove n k t) (hmv : mv ∈ step) (p : Fin n) (hp : p ∈ mv.movers) :
    (applyStarStep st step).personLoc p = if mv.toLeaf then some mv.edge else none := by
  unfold applyStarStep
  induction step generalizing st with
  | nil => simp at hmv
  | cons a mvs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨ha_disj, hmvs_pw⟩
    rcases List.mem_cons.mp hmv with rfl | hmem
    · have hnot : ∀ b ∈ mvs, p ∉ b.movers := fun b hb hp' =>
        Finset.disjoint_left.mp (ha_disj b hb) hp hp'
      have htail := applyStarStep_personLoc_of_not_mem (applyStarMove st mv) mvs p hnot
      unfold applyStarStep at htail
      simp only [List.foldl_cons]
      rw [htail]
      simp [applyStarMove, hp]
    · exact ih (applyStarMove st a) hmvs_pw hmem

private lemma applyStarStep_torchLoc_of_not_mem {n k t : ℕ} (st : StarState n k t)
    (step : List (StarMove n k t)) (j : Fin t) (hnone : ∀ mv ∈ step, mv.torch ≠ j) :
    (applyStarStep st step).torchLoc j = st.torchLoc j := by
  unfold applyStarStep
  induction step generalizing st with
  | nil => rfl
  | cons mv mvs ih =>
    have hmvs := ih (applyStarMove st mv) (fun x hx => hnone x (List.mem_cons_of_mem _ hx))
    have hnot : mv.torch ≠ j := hnone mv List.mem_cons_self
    simp only [List.foldl_cons]
    rw [hmvs]
    simp [applyStarMove, hnot.symm]

private lemma le_starStepCost {n k t : ℕ} (step : List (StarMove n k t))
    (mv : StarMove n k t) (hmv : mv ∈ step) :
    stepCost mv.movers ≤ starStepCost step := by
  unfold starStepCost
  induction step with
  | nil => simp at hmv
  | cons a mvs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hmv with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma starStepCost_le_of_forall {n k t : ℕ} (step : List (StarMove n k t)) (M : ℕ)
    (h : ∀ mv ∈ step, stepCost mv.movers ≤ M) :
    starStepCost step ≤ M := by
  unfold starStepCost
  induction step with
  | nil => simp
  | cons a mvs ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ### Simulation Upper Bound (`optStar ≤ opt2`) -/

private def starStateOfBridge {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (s : BridgeState n) :
    StarState n k t :=
  { personLoc := fun p => if p ∈ s.left then none else some ⟨0, hk⟩
    torchLoc := fun j =>
      if j = ⟨0, ht⟩ then (match s.torch with | Bank.left => none | Bank.right => some ⟨0, hk⟩)
      else none }

private def embedBridgeStep {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (b : Bank)
    (mv : Finset (Fin n)) : List (StarMove n k t) :=
  [{ edge := ⟨0, hk⟩
     toLeaf := match b with | Bank.left => true | Bank.right => false
     torch := ⟨0, ht⟩
     movers := mv }]

private def embedBridgeSched {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Bank → List (Finset (Fin n)) → List (List (StarMove n k t))
  | _, [] => []
  | b, mv :: rest =>
    embedBridgeStep hk ht b mv ::
      embedBridgeSched hk ht (match b with | Bank.left => Bank.right | Bank.right => Bank.left) rest

private lemma validStarStep_embedBridgeStep {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (s : BridgeState n) (mv : Finset (Fin n)) (hstep : ValidStep 2 s mv) :
    ValidStarStep (starStateOfBridge hk ht s) (embedBridgeStep hk ht s.torch mv) := by
  obtain ⟨hne, hcard, hside⟩ := hstep
  refine ⟨List.cons_ne_nil _ _, ?_, by simp [embedBridgeStep], by simp [embedBridgeStep],
    by simp [embedBridgeStep]⟩
  intro x hx
  simp only [embedBridgeStep, List.mem_singleton] at hx
  subst hx
  cases hsb : s.torch with
  | left =>
    simp only [ValidStarMove, hsb, ↓reduceIte, starStateOfBridge]
    refine ⟨hne, hcard, trivial, fun p hp => ?_⟩
    rw [hsb] at hside
    simp [hside hp]
  | right =>
    simp only [ValidStarMove, hsb, Bool.false_eq_true, ↓reduceIte, starStateOfBridge]
    refine ⟨hne, hcard, trivial, fun p hp => ?_⟩
    rw [hsb] at hside
    simp [hside p hp]

private lemma applyStarStep_embedBridgeStep {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (s : BridgeState n) (mv : Finset (Fin n)) :
    applyStarStep (starStateOfBridge hk ht s) (embedBridgeStep hk ht s.torch mv) =
      starStateOfBridge hk ht (applyStep s mv) := by
  cases hsb : s.torch with
  | left =>
    simp only [applyStarStep, embedBridgeStep, List.foldl_cons, List.foldl_nil, applyStarMove,
      hsb, ↓reduceIte, starStateOfBridge, applyStep, Finset.mem_sdiff]
    congr 1
    · ext p; by_cases hp : p ∈ mv <;> by_cases hpl : p ∈ s.left <;> simp [hp, hpl]
    · ext j; by_cases hj : j = ⟨0, ht⟩ <;> simp [hj]
  | right =>
    simp only [applyStarStep, embedBridgeStep, List.foldl_cons, List.foldl_nil, applyStarMove,
      hsb, Bool.false_eq_true, ↓reduceIte, starStateOfBridge, applyStep, Finset.mem_union]
    congr 1
    · ext p; by_cases hp : p ∈ mv <;> by_cases hpl : p ∈ s.left <;> simp [hp, hpl]
    · ext j; by_cases hj : j = ⟨0, ht⟩ <;> simp [hj]

private lemma validStarScheduleFrom_embedBridgeSched {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∀ (sched : List (Finset (Fin n))) (s : BridgeState n),
      ValidScheduleFrom 2 s sched →
      ValidStarScheduleFrom (starStateOfBridge hk ht s) (embedBridgeSched hk ht s.torch sched)
  | [], s, hs => by
    intro p
    simp only [ValidScheduleFrom] at hs
    have hnot : p ∉ s.left := by rw [hs.1]; exact Finset.notMem_empty p
    simp [starStateOfBridge, hnot]
  | mv :: rest, s, hv => by
    obtain ⟨hstep, hrest⟩ := hv
    simp only [embedBridgeSched, ValidStarScheduleFrom]
    refine ⟨validStarStep_embedBridgeStep hk ht s mv hstep, ?_⟩
    have ih := validStarScheduleFrom_embedBridgeSched hk ht rest (applyStep s mv) hrest
    rw [applyStarStep_embedBridgeStep hk ht s mv]
    cases hsb : s.torch with
    | left => simpa [applyStep, hsb] using ih
    | right => simpa [applyStep, hsb] using ih

private lemma starSchedCost_embedBridgeSched {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∀ (b : Bank) (sched : List (Finset (Fin n))),
      starSchedCost (embedBridgeSched hk ht b sched) = scheduleCost sched
  | _, [] => rfl
  | b, mv :: rest => by
    have ih := starSchedCost_embedBridgeSched hk ht
      (match b with | Bank.left => Bank.right | Bank.right => Bank.left) rest
    simp only [embedBridgeSched, starSchedCost, scheduleCost, List.map_cons, List.map_nil,
      List.sum_cons, embedBridgeStep, starStepCost, List.foldr_cons, List.foldr_nil] at ih ⊢
    omega

private lemma exists_starOptimalTime {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ optStar : ℕ, IsStarOptimalTime n k t optStar := by
  classical
  have hex : ∃ c : ℕ, ∃ sched : List (List (StarMove n k t)),
      ValidStarSchedule n k t sched ∧ starSchedCost sched = c := by
    have hv : ValidStarSchedule n k t (embedBridgeSched hk ht Bank.left (optSched2 n)) := by
      have h := validStarScheduleFrom_embedBridgeSched hk ht (optSched2 n) ⟨Finset.univ, Bank.left⟩
        (optSched2_valid n hn)
      simpa [ValidStarSchedule, starStateOfBridge] using h
    exact ⟨_, embedBridgeSched hk ht Bank.left (optSched2 n), hv, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun sched hv => ?_⟩
  exact Nat.find_min' hex ⟨sched, hv, rfl⟩

private lemma optStar_le_opt2 {n k t optStar opt2 : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hstar : IsStarOptimalTime n k t optStar) (h2 : IsOptimalTime n 2 opt2) :
    optStar ≤ opt2 := by
  obtain ⟨⟨sched, hv, hcost⟩, _⟩ := h2
  have hv_star : ValidStarSchedule n k t (embedBridgeSched hk ht Bank.left sched) := by
    have h := validStarScheduleFrom_embedBridgeSched hk ht sched ⟨Finset.univ, Bank.left⟩ hv
    simpa [ValidStarSchedule, starStateOfBridge] using h
  calc optStar
      ≤ starSchedCost (embedBridgeSched hk ht Bank.left sched) := hstar.2 _ hv_star
    _ = scheduleCost sched := starSchedCost_embedBridgeSched hk ht Bank.left sched
    _ = opt2 := hcost

/-! ### Star Graph Layer-Cake Lower Bound (No Zero-Return Assumption) -/

private def outwardMovers {n k t : ℕ} (step : List (StarMove n k t)) : Finset (Fin n) :=
  (step.filter (fun mv => mv.toLeaf)).foldr (fun mv acc => mv.movers ∪ acc) ∅

private lemma mem_outwardMovers {n k t : ℕ} (step : List (StarMove n k t)) (p : Fin n) :
    p ∈ outwardMovers step ↔ ∃ mv ∈ step, mv.toLeaf = true ∧ p ∈ mv.movers := by
  unfold outwardMovers
  induction step with
  | nil => simp
  | cons mv mvs ih =>
    by_cases htl : mv.toLeaf
    · simp only [List.filter_cons, htl, ↓reduceIte, List.foldr_cons, Finset.mem_union, ih,
        List.mem_cons]
      constructor
      · rintro (hp | ⟨a, ha, htl', hpa⟩)
        · exact ⟨mv, Or.inl rfl, htl, hp⟩
        · exact ⟨a, Or.inr ha, htl', hpa⟩
      · rintro ⟨a, (rfl | ha), htl', hpa⟩
        · exact Or.inl hpa
        · exact Or.inr ⟨a, ha, htl', hpa⟩
    · have htlf : mv.toLeaf = false := Bool.eq_false_iff.mpr htl
      simp only [List.filter_cons, htlf, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨a, ha, htl', hpa⟩
        exact ⟨a, Or.inr ha, htl', hpa⟩
      · rintro ⟨a, (rfl | ha), htl', hpa⟩
        · simp [htlf] at htl'
        · exact ⟨a, ha, htl', hpa⟩

private lemma outwardMovers_card_le {n k t : ℕ} (step : List (StarMove n k t))
    (hcard : ∀ mv ∈ step, mv.movers.card ≤ 2) :
    (outwardMovers step).card ≤ 2 * step.length := by
  unfold outwardMovers
  induction step with
  | nil => simp
  | cons mv mvs ih =>
    have hmv := hcard mv List.mem_cons_self
    have ihm := ih (fun x hx => hcard x (List.mem_cons_of_mem _ hx))
    by_cases htl : mv.toLeaf
    · simp only [List.filter_cons, htl, ↓reduceIte, List.foldr_cons, List.length_cons]
      exact le_trans (Finset.card_union_le _ _) (by omega)
    · have htlf : mv.toLeaf = false := Bool.eq_false_iff.mpr htl
      simp only [List.filter_cons, htlf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private lemma person_outward_step_exists {n k t : ℕ} :
    ∀ (sched : List (List (StarMove n k t))) (st : StarState n k t),
      ValidStarScheduleFrom st sched →
      ∀ p : Fin n, st.personLoc p = none →
        ∃ step ∈ sched, p ∈ outwardMovers step
  | [], st, hterm, p, hp => by
    exfalso
    have hsome := hterm p
    rw [hp] at hsome
    simp at hsome
  | step :: rest, st, hv, p, hp => by
    obtain ⟨hstep, hrest⟩ := hv
    by_cases hp_in : p ∈ outwardMovers step
    · exact ⟨step, List.mem_cons_self, hp_in⟩
    · have hnot : ∀ mv ∈ step, p ∉ mv.movers := by
        intro mv hmv hp_mv
        have hvm := hstep.2.1 mv hmv
        cases htl : mv.toLeaf
        · have hloc := hvm.2.2.2 p hp_mv
          simp only [htl, Bool.false_eq_true, ↓reduceIte] at hloc
          rw [hp] at hloc
          cases hloc
        · exact hp_in ((mem_outwardMovers step p).mpr ⟨mv, hmv, htl, hp_mv⟩)
      have hp' : (applyStarStep st step).personLoc p = none := by
        rw [applyStarStep_personLoc_of_not_mem st step p hnot, hp]
      obtain ⟨step', hmem', hp_out⟩ :=
        person_outward_step_exists rest (applyStarStep st step) hrest p hp'
      exact ⟨step', List.mem_cons_of_mem _ hmem', hp_out⟩

private lemma foldr_union_card_le {n : ℕ} (sets : List (Finset (Fin n))) (B : ℕ)
    (hB : ∀ S ∈ sets, S.card ≤ B) :
    (sets.foldr (· ∪ ·) (∅ : Finset (Fin n))).card ≤ B * sets.length := by
  induction sets with
  | nil => simp
  | cons S ss ih =>
    have hS := hB S List.mem_cons_self
    have ihs := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    simp only [List.foldr_cons, List.length_cons]
    exact le_trans (Finset.card_union_le _ _) (by nlinarith)

private lemma list_card_ge_cover_B {n : ℕ} (H : Finset (Fin n)) (sets : List (Finset (Fin n)))
    (B : ℕ) (hcov : ∀ p ∈ H, ∃ S ∈ sets, p ∈ S) (hB : ∀ S ∈ sets, S.card ≤ B) :
    H.card ≤ B * sets.length := by
  have hsub : H ⊆ sets.foldr (· ∪ ·) (∅ : Finset (Fin n)) := by
    intro p hp
    obtain ⟨S, hS, hpS⟩ := hcov p hp
    clear hcov hB
    induction sets with
    | nil => simp at hS
    | cons x xs ih =>
      simp only [List.mem_cons] at hS
      simp only [List.foldr_cons, Finset.mem_union]
      rcases hS with rfl | hS
      · left; exact hpS
      · right; exact ih hS
  exact le_trans (Finset.card_le_card hsub) (foldr_union_card_le sets B hB)

private lemma list_sum_ge_layerCount_star (xs : List ℕ) (N : ℕ) :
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

private lemma sum_ceilDiv_identity (m : ℕ) (hm : 1 ≤ m) :
    ∀ n : ℕ,
      let s := ceilDiv n (2 * m)
      m * s * (s - 1) ≤ s * n ∧
      (∑ u ∈ Finset.Icc 1 n, ceilDiv u (2 * m)) = s * n - m * s * (s - 1) := by
  intro n
  induction n with
  | zero =>
    have hs0 : ceilDiv 0 (2 * m) = 0 := by unfold ceilDiv; simp [Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    simp [hs0]
  | succ n ih =>
    let s := ceilDiv n (2 * m)
    let s' := ceilDiv (n + 1) (2 * m)
    have hsplit : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ {n + 1} := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) ({n + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hu1 hu2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, ih.2]
    by_cases hdvd : 2 * m ∣ n
    · obtain ⟨q, hq⟩ := hdvd
      cases q with
      | zero =>
        simp only [mul_zero] at hq
        have hs0 : ceilDiv 0 (2 * m) = 0 := by
          unfold ceilDiv; simp [Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
        have hs1 : ceilDiv 1 (2 * m) = 1 := by
          unfold ceilDiv
          have : 1 + 2 * m - 1 = 2 * m := by omega
          rw [this, Nat.div_self (by omega)]
        refine ⟨by rw [hq, hs1]; simp, ?_⟩
        rw [hq, hs0, hs1]
        simp
      | succ q' =>
        have hs_eq : ceilDiv n (2 * m) = q' + 1 := by
          rw [hq]; unfold ceilDiv
          have h1 : 2 * m * (q' + 1) + 2 * m - 1 = 2 * m * (q' + 1) + (2 * m - 1) := by omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
        have hs'_eq : ceilDiv (n + 1) (2 * m) = q' + 2 := by
          rw [hq]; unfold ceilDiv
          have h1 : 2 * m * (q' + 1) + 1 + 2 * m - 1 = 2 * m * (q' + 2) := by
            have : 2 * m * (q' + 1) + 2 * m = 2 * m * (q' + 2) := by ring
            omega
          rw [h1, Nat.mul_div_right _ (by omega)]
        have hineq : m * (q' + 2) * (q' + 2 - 1) ≤ (q' + 2) * (n + 1) := by
          rw [hq, show q' + 2 - 1 = q' + 1 by omega]; nlinarith
        refine ⟨by change m * s' * (s' - 1) ≤ s' * (n + 1); dsimp only [s']; rw [hs'_eq]; exact hineq, ?_⟩
        change s * n - m * s * (s - 1) + ceilDiv (n + 1) (2 * m) = s' * (n + 1) - m * s' * (s' - 1)
        dsimp only [s, s']
        rw [hs_eq, hs'_eq, hq, show q' + 1 - 1 = q' by omega, show q' + 2 - 1 = q' + 1 by omega]
        have hprev : m * (q' + 1) * q' ≤ (q' + 1) * (2 * m * (q' + 1)) := by nlinarith
        have hcur : m * (q' + 2) * (q' + 1) ≤ (q' + 2) * (2 * m * (q' + 1) + 1) := by nlinarith
        zify [hprev, hcur]
        ring
    · let q := n / (2 * m)
      let r := n % (2 * m)
      have hr_lt : r < 2 * m := Nat.mod_lt n (by omega)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have hq : 2 * m * q + r = n := Nat.div_add_mod n (2 * m)
      have hs_eq : ceilDiv n (2 * m) = q + 1 := by
        rw [← hq]; unfold ceilDiv
        have h1 : 2 * m * q + r + 2 * m - 1 = 2 * m * (q + 1) + (r - 1) := by
          have : 2 * m * q + 2 * m = 2 * m * (q + 1) := by ring
          omega
        rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : r - 1 < 2 * m)]
      have hs'_eq : ceilDiv (n + 1) (2 * m) = q + 1 := by
        rw [← hq]; unfold ceilDiv
        have h1 : 2 * m * q + r + 1 + 2 * m - 1 = 2 * m * (q + 1) + r := by
          have : 2 * m * q + 2 * m = 2 * m * (q + 1) := by ring
          omega
        rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt]
      have hineq : m * (q + 1) * (q + 1 - 1) ≤ (q + 1) * (n + 1) := by
        rw [← hq, Nat.add_sub_cancel]; nlinarith
      refine ⟨by change m * s' * (s' - 1) ≤ s' * (n + 1); dsimp only [s']; rw [hs'_eq]; exact hineq, ?_⟩
      change s * n - m * s * (s - 1) + ceilDiv (n + 1) (2 * m) = s' * (n + 1) - m * s' * (s' - 1)
      dsimp only [s, s']
      rw [hs_eq, hs'_eq, Nat.add_sub_cancel]
      have hprev : m * (q + 1) * q ≤ (q + 1) * n := by rw [← hq]; nlinarith
      have hcur : m * (q + 1) * q ≤ (q + 1) * (n + 1) := by rw [← hq]; nlinarith
      zify [hprev, hcur]
      ring

private lemma validStarSchedule_all_steps_valid {n k t : ℕ} :
    ∀ (sched : List (List (StarMove n k t))) (st : StarState n k t),
      ValidStarScheduleFrom st sched → ∀ step ∈ sched, ∃ st', ValidStarStep st' step
  | [], _, _, _, h => by simp at h
  | step :: rest, st, ⟨hstep, hrest⟩, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact ⟨st, hstep⟩
    · exact validStarSchedule_all_steps_valid rest (applyStarStep st step) hrest s hmem

private lemma length_filter_eq_countP_star {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : p a <;> simp [ha, ih]

private lemma star_lower_bound {n k t : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (sched : List (List (StarMove n k t))) (hv : ValidStarSchedule n k t sched) :
    let m := min k t
    let s := ceilDiv n (2 * m)
    s * n - m * s * (s - 1) ≤ starSchedCost sched := by
  intro m s
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hlayer : ∀ c ∈ Finset.Icc 1 n,
      ceilDiv (n + 1 - c) (2 * m) ≤ sched.countP (fun step => decide (c ≤ starStepCost step)) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    let H : Finset (Fin n) := Finset.univ.filter (fun p => c ≤ p.val + 1)
    let fc := sched.filter (fun step => decide (c ≤ starStepCost step))
    let sets := fc.map outwardMovers
    have hcov : ∀ p ∈ H, ∃ S ∈ sets, p ∈ S := by
      intro p hp
      have hp' : c ≤ p.val + 1 := (Finset.mem_filter.mp hp).2
      obtain ⟨step, hstep_mem, hp_out⟩ :=
        person_outward_step_exists sched ⟨fun _ => none, fun _ => none⟩ hv p rfl
      obtain ⟨mv, hmv_mem, _, hp_mv⟩ := (mem_outwardMovers step p).mp hp_out
      have hcost_ge : c ≤ starStepCost step :=
        le_trans hp' (le_trans (le_stepCost hp_mv) (le_starStepCost step mv hmv_mem))
      have hfc_mem : step ∈ fc := List.mem_filter.mpr ⟨hstep_mem, decide_eq_true hcost_ge⟩
      exact ⟨outwardMovers step, List.mem_map.mpr ⟨step, hfc_mem, rfl⟩, hp_out⟩
    have hB : ∀ S ∈ sets, S.card ≤ 2 * m := by
      intro S hS
      obtain ⟨step, hstep_fc, rfl⟩ := List.mem_map.mp hS
      have hstep_mem : step ∈ sched := (List.mem_filter.mp hstep_fc).1
      obtain ⟨st', hvs⟩ :=
        validStarSchedule_all_steps_valid sched ⟨fun _ => none, fun _ => none⟩ hv step hstep_mem
      have hcard_mv : ∀ mv ∈ step, mv.movers.card ≤ 2 := fun mv hmv => (hvs.2.1 mv hmv).2.1
      have hlen_k : step.length ≤ k := by
        simpa using list_nodup_fin_length_le (step.map StarMove.edge) hvs.2.2.2.1
      have hlen_t : step.length ≤ t := by
        simpa using list_nodup_fin_length_le (step.map StarMove.torch) hvs.2.2.2.2
      have hlen_m : step.length ≤ m := le_min hlen_k hlen_t
      exact le_trans (outwardMovers_card_le step hcard_mv) (by omega)
    have hcov_card := list_card_ge_cover_B H sets (2 * m) hcov hB
    have hH_card : H.card = n + 1 - c := by
      have hico : (Finset.Ico (c - 1) n).card = n + 1 - c := by simp; omega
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
    have hlen_sets : sets.length = sched.countP (fun step => decide (c ≤ starStepCost step)) := by
      simp [sets, fc, length_filter_eq_countP_star]
    rw [hH_card, hlen_sets] at hcov_card
    have hmul_lt : n + 1 - c + 2 * m - 1 <
        (sched.countP (fun step => decide (c ≤ starStepCost step)) + 1) * (2 * m) := by
      have hmul_eq : (sched.countP (fun step => decide (c ≤ starStepCost step)) + 1) * (2 * m) =
          2 * m * sched.countP (fun step => decide (c ≤ starStepCost step)) + 2 * m := by ring
      omega
    have hlt : ceilDiv (n + 1 - c) (2 * m) <
        sched.countP (fun step => decide (c ≤ starStepCost step)) + 1 := by
      unfold ceilDiv
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * m)).mpr hmul_lt
    omega
  have hsum_layer :
      (∑ c ∈ Finset.Icc 1 n, ceilDiv (n + 1 - c) (2 * m)) ≤
        ∑ c ∈ Finset.Icc 1 n, sched.countP (fun step => decide (c ≤ starStepCost step)) :=
    Finset.sum_le_sum hlayer
  have hrev :
      (∑ c ∈ Finset.Icc 1 n, ceilDiv (n + 1 - c) (2 * m)) =
        ∑ u ∈ Finset.Icc 1 n, ceilDiv u (2 * m) := by
    refine Finset.sum_bij (fun c _ => n + 1 - c) ?hi2 ?hinj2 ?hsurj2 ?hh2
    · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨n + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro c _; rfl
  have hid := (sum_ceilDiv_identity m hm_pos n).2
  have hcount_map : ∀ c : ℕ,
      sched.countP (fun step => decide (c ≤ starStepCost step)) =
        (sched.map starStepCost).countP (fun x => decide (c ≤ x)) := fun c => by
    rw [List.countP_map]; rfl
  have hsum_cost := list_sum_ge_layerCount_star (sched.map starStepCost) n
  simp_rw [← hcount_map] at hsum_cost
  unfold starSchedCost
  dsimp only [s, m] at hid ⊢
  calc s * n - m * s * (s - 1)
      = ∑ u ∈ Finset.Icc 1 n, ceilDiv u (2 * m) := hid.symm
    _ = ∑ c ∈ Finset.Icc 1 n, ceilDiv (n + 1 - c) (2 * m) := hrev.symm
    _ ≤ ∑ c ∈ Finset.Icc 1 n, sched.countP (fun step => decide (c ≤ starStepCost step)) := hsum_layer
    _ ≤ (sched.map starStepCost).sum := hsum_cost

/-! ### Abundant-Torch Parallel Batch Construction (`ceilDiv n 2 ≤ t`) -/

private def batchMovers (n m b e : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n =>
    (n - 1 - p.val) / (2 * m) = b ∧ ((n - 1 - p.val) % (2 * m)) / 2 = e)

private lemma batchMovers_card_le (n m b e : ℕ) (_hm : 1 ≤ m) :
    (batchMovers n m b e).card ≤ 2 := by
  have hinj : Set.InjOn (fun p : Fin n => (⟨(n - 1 - p.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
      (batchMovers n m b e : Set (Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hmod_val : (n - 1 - p₁.val) % 2 = (n - 1 - p₂.val) % 2 := by
      simpa [Fin.ext_iff] using heq
    have h12 : (n - 1 - p₁.val) % (2 * m) % 2 = (n - 1 - p₁.val) % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)
    have h22 : (n - 1 - p₂.val) % (2 * m) % 2 = (n - 1 - p₂.val) % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)
    have hrem1 : (n - 1 - p₁.val) % (2 * m) = 2 * e + (n - 1 - p₁.val) % 2 := by
      have h := (Nat.div_add_mod ((n - 1 - p₁.val) % (2 * m)) 2).symm
      rw [hp₁.2, h12] at h; omega
    have hrem2 : (n - 1 - p₂.val) % (2 * m) = 2 * e + (n - 1 - p₂.val) % 2 := by
      have h := (Nat.div_add_mod ((n - 1 - p₂.val) % (2 * m)) 2).symm
      rw [hp₂.2, h22] at h; omega
    have hu1 : n - 1 - p₁.val = 2 * m * b + (2 * e + (n - 1 - p₁.val) % 2) := by
      have h := (Nat.div_add_mod (n - 1 - p₁.val) (2 * m)).symm
      rw [hp₁.1, hrem1] at h; omega
    have hu2 : n - 1 - p₂.val = 2 * m * b + (2 * e + (n - 1 - p₂.val) % 2) := by
      have h := (Nat.div_add_mod (n - 1 - p₂.val) (2 * m)).symm
      rw [hp₂.1, hrem2] at h; omega
    have hu_eq : n - 1 - p₁.val = n - 1 - p₂.val := by omega
    have hp1_lt : p₁.val < n := p₁.isLt
    have hp2_lt : p₂.val < n := p₂.isLt
    exact Fin.ext (by omega)
  calc (batchMovers n m b e).card
      ≤ (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 2 := Fintype.card_fin 2

private lemma torch_idx_lt_of_batchMovers {n m t b e : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m)
    (ht_ab : ceilDiv n 2 ≤ t) (hne : (batchMovers n m b e).Nonempty) :
    m * b + e < t := by
  obtain ⟨p, hp⟩ := hne
  simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hu_lt : n - 1 - p.val ≤ n - 1 := by omega
  have h1 : 2 * e ≤ (n - 1 - p.val) % (2 * m) := by
    have h := Nat.div_mul_le_self ((n - 1 - p.val) % (2 * m)) 2
    rw [hp.2] at h; omega
  have h2 : 2 * m * b + 2 * e ≤ n - 1 - p.val := by
    have h := (Nat.div_add_mod (n - 1 - p.val) (2 * m)).symm
    rw [hp.1] at h; omega
  have hmul : 2 * m * b = 2 * (m * b) := by ring
  have h3 : 2 * (m * b + e + 1) ≤ n + 1 := by omega
  have hdiv : m * b + e + 1 ≤ (n + 1) / 2 := by
    calc m * b + e + 1
        = 2 * (m * b + e + 1) / 2 := (Nat.mul_div_right _ (by decide)).symm
      _ ≤ (n + 1) / 2 := Nat.div_le_div_right h3
  have hceil : ceilDiv n 2 = (n + 1) / 2 := by unfold ceilDiv; rfl
  omega

private def mkBatchMove (n k t : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht_ab : ceilDiv n 2 ≤ t)
    (b : ℕ) (e : Fin (min k t)) : Option (StarMove n k t) :=
  let m := min k t
  let M := batchMovers n m b e.val
  if h : M.Nonempty then
    have hm : 1 ≤ m := by
      have : 1 ≤ t := le_trans (ceilDiv_pos hn (by decide)) ht_ab
      exact le_min hk this
    have hek : e.val < k := lt_of_lt_of_le e.isLt (min_le_left k t)
    have hjt : m * b + e.val < t := torch_idx_lt_of_batchMovers hn hm ht_ab h
    some ⟨⟨e.val, hek⟩, true, ⟨m * b + e.val, hjt⟩, M⟩
  else none

private lemma mkBatchMove_eq_some {n k t : ℕ} {hn : 1 ≤ n} {hk : 1 ≤ k} {ht_ab : ceilDiv n 2 ≤ t}
    {b : ℕ} {e : Fin (min k t)} {mv : StarMove n k t}
    (h : mkBatchMove n k t hn hk ht_ab b e = some mv) :
    (batchMovers n (min k t) b e.val).Nonempty ∧
    mv.edge.val = e.val ∧ mv.toLeaf = true ∧
    mv.torch.val = min k t * b + e.val ∧
    mv.movers = batchMovers n (min k t) b e.val := by
  unfold mkBatchMove at h
  dsimp only at h
  split_ifs at h with hne
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨hne, rfl, rfl, rfl, rfl⟩

private lemma mkBatchMove_some_of_ne {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht_ab : ceilDiv n 2 ≤ t)
    (b : ℕ) (e : Fin (min k t)) (hne : (batchMovers n (min k t) b e.val).Nonempty) :
    ∃ mv, mkBatchMove n k t hn hk ht_ab b e = some mv := by
  unfold mkBatchMove
  dsimp only
  simp only [hne, ↓reduceDIte]
  exact ⟨_, rfl⟩

private def batchStep (n k t : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht_ab : ceilDiv n 2 ≤ t)
    (b : ℕ) : List (StarMove n k t) :=
  (List.finRange (min k t)).filterMap (mkBatchMove n k t hn hk ht_ab b)

private def batchSchedFrom (n k t : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht_ab : ceilDiv n 2 ≤ t) :
    ℕ → ℕ → List (List (StarMove n k t))
  | _, 0 => []
  | b, cnt + 1 => batchStep n k t hn hk ht_ab b :: batchSchedFrom n k t hn hk ht_ab (b + 1) cnt

private lemma mem_batchStep_iff (n k t : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht_ab : ceilDiv n 2 ≤ t)
    (b : ℕ) (mv : StarMove n k t) :
    mv ∈ batchStep n k t hn hk ht_ab b →
      ∃ e : Fin (min k t),
        (batchMovers n (min k t) b e.val).Nonempty ∧
        mv.edge.val = e.val ∧ mv.toLeaf = true ∧
        mv.torch.val = min k t * b + e.val ∧
        mv.movers = batchMovers n (min k t) b e.val := by
  intro hmv
  unfold batchStep at hmv
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hmv
  exact ⟨e, mkBatchMove_eq_some he⟩

private lemma batchStep_properties (n k t : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht_ab : ceilDiv n 2 ≤ t)
    (b : ℕ) (hb : b < ceilDiv n (2 * min k t)) :
    let m := min k t
    let step := batchStep n k t hn hk ht_ab b
    step ≠ [] ∧
    step.Pairwise (fun a₁ a₂ => Disjoint a₁.movers a₂.movers) ∧
    (step.map StarMove.edge).Nodup ∧
    (step.map StarMove.torch).Nodup ∧
    starStepCost step = n - 2 * m * b := by
  intro m step
  have ht1 : 1 ≤ t := le_trans (ceilDiv_pos hn (by decide)) ht_ab
  have hm : 1 ≤ m := le_min hk ht1
  have hb' : b < ceilDiv n (2 * m) := hb
  have hlt_n : 2 * m * b < n := by
    have := mul_ceilDiv_sub_one_lt hn (by omega : 0 < 2 * m)
    have hle : b ≤ ceilDiv n (2 * m) - 1 := by omega
    calc 2 * m * b ≤ 2 * m * (ceilDiv n (2 * m) - 1) := Nat.mul_le_mul_left _ hle
      _ < n := this
  let e0 : Fin m := ⟨0, hm⟩
  let p0 : Fin n := ⟨n - 1 - 2 * m * b, by omega⟩
  have hp0_mem : p0 ∈ batchMovers n m b e0.val := by
    simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and, p0, e0]
    have hval : n - 1 - (n - 1 - 2 * m * b) = 2 * m * b := by omega
    rw [hval, Nat.mul_div_right _ (by omega), Nat.mul_mod_right]
    simp
  obtain ⟨mv0, hmv0⟩ := mkBatchMove_some_of_ne hn hk ht_ab b e0 ⟨p0, hp0_mem⟩
  have hmv0_step : mv0 ∈ step := List.mem_filterMap.mpr ⟨e0, List.mem_finRange e0, hmv0⟩
  have hmv0_spec := mkBatchMove_eq_some hmv0
  have hne_step : step ≠ [] := by
    intro hempty
    rw [hempty] at hmv0_step
    simp at hmv0_step
  have hpw_disj : step.Pairwise (fun a₁ a₂ => Disjoint a₁.movers a₂.movers) := by
    refine pairwise_filterMap_of_nodup (List.finRange m) (List.nodup_finRange m) _ ?_
    intro e₁ e₂ a₁ a₂ hne h₁ h₂
    have hs₁ := mkBatchMove_eq_some h₁
    have hs₂ := mkBatchMove_eq_some h₂
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [hs₁.2.2.2.2] at hp₁
    rw [hs₂.2.2.2.2] at hp₂
    simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (Fin.ext (by omega))
  have hnd_edge : (step.map StarMove.edge).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine pairwise_filterMap_of_nodup (List.finRange m) (List.nodup_finRange m) _ ?_
    intro e₁ e₂ a₁ a₂ hne h₁ h₂
    have hs₁ := mkBatchMove_eq_some h₁
    have hs₂ := mkBatchMove_eq_some h₂
    intro heq
    exact hne (Fin.ext (by have := congrArg Fin.val heq; omega))
  have hnd_torch : (step.map StarMove.torch).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine pairwise_filterMap_of_nodup (List.finRange m) (List.nodup_finRange m) _ ?_
    intro e₁ e₂ a₁ a₂ hne h₁ h₂
    have hs₁ := mkBatchMove_eq_some h₁
    have hs₂ := mkBatchMove_eq_some h₂
    intro heq
    have hval := congrArg Fin.val heq
    exact hne (Fin.ext (by omega))
  have hcost_le : starStepCost step ≤ n - 2 * m * b := by
    refine starStepCost_le_of_forall step (n - 2 * m * b) fun mv hmv => ?_
    obtain ⟨e, _, _, _, _, hmovers⟩ := mem_batchStep_iff n k t hn hk ht_ab b mv hmv
    rw [hmovers]
    refine stepCost_le_iff.mpr fun p hp => ?_
    simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hdiv : 2 * m * b ≤ n - 1 - p.val := by
      have h := Nat.div_mul_le_self (n - 1 - p.val) (2 * m)
      have hq : (n - 1 - p.val) / (2 * m) = b := hp.1
      have hcomm : b * (2 * m) = 2 * m * b := Nat.mul_comm _ _
      rw [hq, hcomm] at h
      exact h
    have hplt : p.val < n := p.isLt
    omega
  have hcost_ge : n - 2 * m * b ≤ starStepCost step := by
    have hle := le_starStepCost step mv0 hmv0_step
    have hp0_cost : n - 2 * m * b ≤ stepCost mv0.movers := by
      have hp0' : p0 ∈ mv0.movers := hmv0_spec.2.2.2.2 ▸ hp0_mem
      have := le_stepCost hp0'
      dsimp only [p0] at this
      omega
    exact le_trans hp0_cost hle
  exact ⟨hne_step, hpw_disj, hnd_edge, hnd_torch, le_antisymm hcost_le hcost_ge⟩

private lemma batchSchedFrom_valid_and_cost (n k t : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ht_ab : ceilDiv n 2 ≤ t) :
    ∀ (cnt b : ℕ) (st : StarState n k t),
      b + cnt = ceilDiv n (2 * min k t) →
      (∀ p : Fin n, (n - 1 - p.val) / (2 * min k t) < b → (st.personLoc p).isSome) →
      (∀ p : Fin n, b ≤ (n - 1 - p.val) / (2 * min k t) → st.personLoc p = none) →
      (∀ j : Fin t, min k t * b ≤ j.val → st.torchLoc j = none) →
      ValidStarScheduleFrom st (batchSchedFrom n k t hn hk ht_ab b cnt) ∧
      starSchedCost (batchSchedFrom n k t hn hk ht_ab b cnt) =
        ∑ i ∈ Finset.Ico b (b + cnt), (n - 2 * min k t * i) := by
  intro cnt
  have ht1 : 1 ≤ t := le_trans (ceilDiv_pos hn (by decide)) ht_ab
  have hm : 1 ≤ min k t := le_min hk ht1
  induction cnt with
  | zero =>
    intro b st hb_eq hp_done _ _
    simp only [batchSchedFrom, ValidStarScheduleFrom, starSchedCost, List.map_nil, List.sum_nil,
      Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    refine ⟨fun p => hp_done p ?_, trivial⟩
    have hlt_mul : n ≤ ceilDiv n (2 * min k t) * (2 * min k t) := by
      have h := le_mul_ceilDiv (by omega : 1 ≤ 2 * min k t) (a := n)
      rwa [Nat.mul_comm] at h
    have hp_lt : n - 1 - p.val < n := by omega
    have hdiv_lt : (n - 1 - p.val) / (2 * min k t) < ceilDiv n (2 * min k t) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * min k t)).mpr (Nat.lt_of_lt_of_le hp_lt hlt_mul)
    omega
  | succ cnt ih =>
    intro b st hsum hp_done hp_none hj_none
    have hb_lt : b < ceilDiv n (2 * min k t) := by omega
    obtain ⟨hne, hpw_disj, hnd_edge, hnd_torch, hcost_step⟩ :=
      batchStep_properties n k t hn hk ht_ab b hb_lt
    have hstep_valid : ValidStarStep st (batchStep n k t hn hk ht_ab b) := by
      refine ⟨hne, ?_, hpw_disj, hnd_edge, hnd_torch⟩
      intro mv hmv
      obtain ⟨e, hne_mv, _, htl, htorch, hmovers⟩ :=
        mem_batchStep_iff n k t hn hk ht_ab b mv hmv
      simp only [ValidStarMove, htl, ↓reduceIte]
      refine ⟨hmovers ▸ hne_mv, hmovers ▸ batchMovers_card_le n (min k t) b e.val hm, ?_, ?_⟩
      · exact hj_none mv.torch (by omega)
      · intro p hp_mv
        rw [hmovers] at hp_mv
        simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mv
        exact hp_none p (by omega)
    let st' := applyStarStep st (batchStep n k t hn hk ht_ab b)
    have hp_done' : ∀ p : Fin n, (n - 1 - p.val) / (2 * min k t) < b + 1 → (st'.personLoc p).isSome := by
      intro p hp_lt
      by_cases hprev : (n - 1 - p.val) / (2 * min k t) < b
      · have hnot : ∀ mv ∈ batchStep n k t hn hk ht_ab b, p ∉ mv.movers := by
          intro mv hmv hp_mem
          obtain ⟨_, _, _, _, _, hmovers⟩ := mem_batchStep_iff n k t hn hk ht_ab b mv hmv
          rw [hmovers] at hp_mem
          simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
          omega
        rw [applyStarStep_personLoc_of_not_mem st _ p hnot]
        exact hp_done p hprev
      · have hcur : (n - 1 - p.val) / (2 * min k t) = b := by omega
        let e : Fin (min k t) :=
          ⟨((n - 1 - p.val) % (2 * min k t)) / 2,
            by
              have hrem : (n - 1 - p.val) % (2 * min k t) < 2 * min k t :=
                Nat.mod_lt _ (by omega)
              omega⟩
        have hp_in_e : p ∈ batchMovers n (min k t) b e.val := by
          simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and, hcur, e]
        obtain ⟨mv, hmv_mk⟩ := mkBatchMove_some_of_ne hn hk ht_ab b e ⟨p, hp_in_e⟩
        have hmv_mem : mv ∈ batchStep n k t hn hk ht_ab b :=
          List.mem_filterMap.mpr ⟨e, List.mem_finRange e, hmv_mk⟩
        have hmv_spec := mkBatchMove_eq_some hmv_mk
        have hp_mv : p ∈ mv.movers := hmv_spec.2.2.2.2 ▸ hp_in_e
        rw [applyStarStep_personLoc_of_mem st _ hpw_disj mv hmv_mem p hp_mv, hmv_spec.2.2.1]
        simp
    have hp_none' : ∀ p : Fin n, b + 1 ≤ (n - 1 - p.val) / (2 * min k t) → st'.personLoc p = none := by
      intro p hp_ge
      have hnot : ∀ mv ∈ batchStep n k t hn hk ht_ab b, p ∉ mv.movers := by
        intro mv hmv hp_mem
        obtain ⟨_, _, _, _, _, hmovers⟩ := mem_batchStep_iff n k t hn hk ht_ab b mv hmv
        rw [hmovers] at hp_mem
        simp only [batchMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
        omega
      rw [applyStarStep_personLoc_of_not_mem st _ p hnot]
      exact hp_none p (by omega)
    have hj_none' : ∀ j : Fin t, min k t * (b + 1) ≤ j.val → st'.torchLoc j = none := by
      intro j hj_ge
      have hnot : ∀ mv ∈ batchStep n k t hn hk ht_ab b, mv.torch ≠ j := by
        intro mv hmv heq
        obtain ⟨e, _, _, _, htorch, _⟩ := mem_batchStep_iff n k t hn hk ht_ab b mv hmv
        have he_lt : e.val < min k t := e.isLt
        have hval : mv.torch.val = j.val := congrArg Fin.val heq
        nlinarith
      rw [applyStarStep_torchLoc_of_not_mem st _ j hnot]
      exact hj_none j (by nlinarith)
    obtain ⟨hrest_v, hrest_c⟩ := ih (b + 1) st' (by omega) hp_done' hp_none' hj_none'
    refine ⟨⟨hstep_valid, hrest_v⟩, ?_⟩
    simp only [batchSchedFrom, starSchedCost, List.map_cons, List.sum_cons]
    unfold starSchedCost at hrest_c
    rw [hcost_step, hrest_c]
    have hsplit : Finset.Ico b (b + (cnt + 1)) = {b} ∪ Finset.Ico (b + 1) (b + 1 + cnt) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint ({b} : Finset ℕ) (Finset.Ico (b + 1) (b + 1 + cnt)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma sum_Ico_zero_batch (n m s : ℕ) (hm : 1 ≤ m) (hn_lt : ∀ i < s, 2 * m * i < n) :
    (∑ i ∈ Finset.Ico 0 s, (n - 2 * m * i)) = s * n - m * s * (s - 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    cases s with
    | zero => simp
    | succ s' =>
      have hprev := ih (fun i hi => hn_lt i (by omega))
      have hsplit : Finset.Ico 0 (s' + 2) = Finset.Ico 0 (s' + 1) ∪ {s' + 1} := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico 0 (s' + 1)) ({s' + 1} : Finset ℕ) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_Ico, Finset.mem_singleton] at hi1 hi2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, hprev]
      have hlt_s : 2 * m * (s' + 1) < n := hn_lt (s' + 1) (by omega)
      have hcancel1 : s' + 1 - 1 = s' := Nat.add_sub_cancel s' 1
      have hcancel2 : s' + 2 - 1 = s' + 1 := by omega
      rw [hcancel1, hcancel2]
      have hineq1 : m * (s' + 1) * s' ≤ (s' + 1) * n := by nlinarith
      have hineq2 : m * (s' + 2) * (s' + 1) ≤ (s' + 2) * n := by nlinarith
      zify [hineq1, hineq2, hlt_s.le]
      ring

private lemma abundant_torch_optimal {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (ht_ab : ceilDiv n 2 ≤ t) :
    let m := min k t
    let s := ceilDiv n (2 * m)
    IsStarOptimalTime n k t (s * n - m * s * (s - 1)) := by
  intro m s
  have hm : 1 ≤ m := le_min hk ht
  obtain ⟨hv, hcost⟩ := batchSchedFrom_valid_and_cost n k t hn hk ht_ab (ceilDiv n (2 * m)) 0
    ⟨fun _ => none, fun _ => none⟩ (Nat.zero_add _)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hlt_i : ∀ i < s, 2 * m * i < n := by
    intro i hi
    have := mul_ceilDiv_sub_one_lt hn (by omega : 0 < 2 * m)
    have hle : i ≤ s - 1 := by omega
    calc 2 * m * i ≤ 2 * m * (s - 1) := Nat.mul_le_mul_left _ hle
      _ < n := this
  have hsum := sum_Ico_zero_batch n m s hm hlt_i
  change ∑ i ∈ Finset.Ico 0 s, (n - 2 * m * i) = s * n - m * s * (s - 1) at hsum
  rw [Nat.zero_add] at hcost
  change starSchedCost (batchSchedFrom n k t hn hk ht_ab 0 s) =
      ∑ i ∈ Finset.Ico 0 s, (n - 2 * m * i) at hcost
  refine ⟨⟨batchSchedFrom n k t hn hk ht_ab 0 s, hv, hcost.trans hsum⟩, ?_⟩
  intro sched hvs
  exact star_lower_bound hn hk ht sched hvs

/-! ### Equations (17) and (18) & Public Exports -/

private lemma eq17_identity (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let s := ceilDiv n (2 * m)
    let r := n % (2 * m)
    4 * m * (s * n - m * s * (s - 1)) = n ^ 2 + 2 * m * n + r * (2 * m - r) := by
  intro s r
  let q := n / (2 * m)
  have hqr : 2 * m * q + r = n := Nat.div_add_mod n (2 * m)
  have hr_lt : r < 2 * m := Nat.mod_lt n (by omega)
  have hs_bnd := (sum_ceilDiv_identity m hm n).1
  change m * s * (s - 1) ≤ s * n at hs_bnd
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, hr0] at hqr
      omega
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne
    rw [hq'] at hqr
    have hs_eq : ceilDiv n (2 * m) = q' + 1 := by
      rw [← hqr, hr0]; unfold ceilDiv
      have h1 : 2 * m * (q' + 1) + 0 + 2 * m - 1 = 2 * m * (q' + 1) + (2 * m - 1) := by omega
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    rw [show s = ceilDiv n (2 * m) from rfl, hs_eq, Nat.add_sub_cancel] at hs_bnd
    change 4 * m * (ceilDiv n (2 * m) * n - m * ceilDiv n (2 * m) * (ceilDiv n (2 * m) - 1)) =
      n ^ 2 + 2 * m * n + r * (2 * m - r)
    rw [hs_eq, Nat.add_sub_cancel, ← hqr, hr0, add_zero]
    rw [← hqr, hr0, add_zero] at hs_bnd
    zify [hs_bnd]
    ring
  · have hs_eq : ceilDiv n (2 * m) = q + 1 := by
      rw [← hqr]; unfold ceilDiv
      have h1 : 2 * m * q + r + 2 * m - 1 = 2 * m * (q + 1) + (r - 1) := by
        have : 2 * m * q + 2 * m = 2 * m * (q + 1) := by ring
        omega
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : r - 1 < 2 * m)]
    rw [show s = ceilDiv n (2 * m) from rfl, hs_eq, Nat.add_sub_cancel] at hs_bnd
    change 4 * m * (ceilDiv n (2 * m) * n - m * ceilDiv n (2 * m) * (ceilDiv n (2 * m) - 1)) =
      n ^ 2 + 2 * m * n + r * (2 * m - r)
    rw [hs_eq, Nat.add_sub_cancel, ← hqr]
    rw [← hqr] at hs_bnd
    zify [hs_bnd, hr_lt.le]
    ring

theorem thm26_opt_proof (n k t : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    let m := min k t; let s := ceilDiv n (2 * m); let r := n % (2 * m)
    ∃ optStar opt2 : ℕ,
      IsStarOptimalTime n k t optStar ∧ IsOptimalTime n 2 opt2 ∧
      m * s * (s - 1) ≤ s * n ∧ s * n ≤ optStar + m * s * (s - 1) ∧
      optStar ≤ opt2 ∧
      (ceilDiv n 2 ≤ t → optStar + m * s * (s - 1) = s * n) ∧
      4 * m * (s * n - m * s * (s - 1)) = n ^ 2 + 2 * m * n + r * (2 * m - r) := by
  intro m s r
  obtain ⟨optStar, hstar⟩ := exists_starOptimalTime (by omega : 1 ≤ n) hk ht
  obtain ⟨opt2, h2, _, _⟩ := thm1_proof n hn
  have hm : 1 ≤ m := le_min hk ht
  have hs_bnd := (sum_ceilDiv_identity m hm n).1
  change m * s * (s - 1) ≤ s * n at hs_bnd
  have ⟨⟨schedStar, hvStar, hcostStar⟩, _⟩ := hstar
  have hlb := star_lower_bound (by omega : 1 ≤ n) hk ht schedStar hvStar
  change s * n - m * s * (s - 1) ≤ starSchedCost schedStar at hlb
  rw [hcostStar] at hlb
  refine ⟨optStar, opt2, hstar, h2, hs_bnd, by omega, optStar_le_opt2 hk ht hstar h2, ?_,
    eq17_identity n m (by omega) hm⟩
  intro ht_ab
  have hab := abundant_torch_optimal (by omega : 1 ≤ n) hk ht ht_ab
  change IsStarOptimalTime n k t (s * n - m * s * (s - 1)) at hab
  have heq : optStar = s * n - m * s * (s - 1) := hstar.unique hab
  omega

private lemma sum_floor_eq_sum_ceilDiv (n M : ℕ) (hM : 1 ≤ M) :
    (∑ j ∈ Finset.range (n + M), j / M) = ∑ u ∈ Finset.Icc 1 n, ceilDiv u M := by
  rw [show n + M = M + n by omega, Finset.sum_range_add]
  have hzero : (∑ j ∈ Finset.range M, j / M) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact Nat.div_eq_of_lt hj
  rw [hzero, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ {n + 1} := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) ({n + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hu1 hu2; omega
    rw [Finset.sum_range_succ, ih, hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    congr 1
    unfold ceilDiv
    congr 1
    omega

theorem thm26_floor_sum_proof (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    IsStarOptimalTime n k (ceilDiv n 2) (∑ j ∈ Finset.range (n + 2 * k), j / (2 * k)) := by
  let t := ceilDiv n 2
  let m := min k t
  let s := ceilDiv n (2 * m)
  have ht : 1 ≤ t := ceilDiv_pos hn (by decide)
  have hopt := abundant_torch_optimal hn (by omega : 1 ≤ k) ht (le_refl t)
  change IsStarOptimalTime n k t (s * n - m * s * (s - 1)) at hopt
  have hsum_eq : (∑ j ∈ Finset.range (n + 2 * k), j / (2 * k)) =
      ∑ u ∈ Finset.Icc 1 n, ceilDiv u (2 * k) :=
    sum_floor_eq_sum_ceilDiv n (2 * k) (by omega)
  rw [hsum_eq]
  rcases le_or_gt k t with hkt | htk
  · have hm_eq : m = k := min_eq_left hkt
    have hid := (sum_ceilDiv_identity k (by omega : 1 ≤ k) n).2
    have hhop : s * n - m * s * (s - 1) =
        ceilDiv n (2 * k) * n - k * ceilDiv n (2 * k) * (ceilDiv n (2 * k) - 1) := by
      dsimp only [s]; rw [hm_eq]
    rw [hhop, ← hid] at hopt
    exact hopt
  · have hm_eq : m = t := min_eq_right htk.le
    have hn_le_2t : n ≤ 2 * t := le_mul_ceilDiv (by decide : 1 ≤ 2)
    have hn_le_2k : n ≤ 2 * k := by omega
    have hs_eq : s = 1 := by
      dsimp only [s]; rw [hm_eq]
      unfold ceilDiv
      have h1 : n + 2 * t - 1 < 2 * (2 * t) := by omega
      have h2 : 1 ≤ (n + 2 * t - 1) / (2 * t) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr (by omega)
      have h3 : (n + 2 * t - 1) / (2 * t) < 2 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * t)).mpr (by omega)
      omega
    have hsum_n : (∑ u ∈ Finset.Icc 1 n, ceilDiv u (2 * k)) = n := by
      have hcon : ∀ u ∈ Finset.Icc 1 n, ceilDiv u (2 * k) = 1 := by
        intro u hu
        rw [Finset.mem_Icc] at hu
        unfold ceilDiv
        have h1 : 1 ≤ (u + 2 * k - 1) / (2 * k) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)
        have h2 : (u + 2 * k - 1) / (2 * k) < 2 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * k)).mpr (by omega)
        omega
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul, mul_one]
      simp
    rw [hs_eq] at hopt
    simp only [Nat.sub_self, Nat.mul_zero, Nat.sub_zero, Nat.one_mul] at hopt
    rw [hsum_n]
    exact hopt

end BridgeTorch
