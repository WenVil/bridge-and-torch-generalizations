module

public import BridgeTorch

@[expose] public section

/-!
# Verification Solution Wrapper

Wires complete zero-`sorry` proofs for all seven advertised theorems of Ern & Sayson
(2026): capacities `c = 2` (`Theorem 1`, `Proposition 6`), capacities `c = 3`
(`Proposition 8`, `Theorem 20`, `Corollary 21`), and star graphs `S(k)` (`Theorem 26`).
-/

namespace BridgeTorch

open scoped BigOperators

theorem thm1_capacity_two_optimal (n : ℕ) (hn : 2 ≤ n) :
    ∃ opt : ℕ, IsOptimalTime n 2 opt ∧
      8 * opt + (if n % 2 = 0 then 40 else 42) = 2 * n ^ 2 + 24 * n ∧
      opt = (n ^ 2 + 12 * n - 20) / 4 :=
  thm1_proof n hn

theorem prop6_min_person1_trips (n : ℕ) (hn : 1 ≤ n) :
    ∀ opt : ℕ, IsOptimalTime n 2 opt →
      (∃ sched : List (Finset (Fin n)),
        ValidSchedule n 2 sched ∧ scheduleCost sched = opt ∧
          person1Trips sched = 2 * ceilDiv n 2 - 1) ∧
      (∀ sched : List (Finset (Fin n)),
        ValidSchedule n 2 sched → scheduleCost sched = opt →
          2 * ceilDiv n 2 - 1 ≤ person1Trips sched) :=
  prop6_proof n hn

theorem prop8_capacity_three_initial :
    IsOptimalTime 1 3 1 ∧ IsOptimalTime 2 3 2 ∧ IsOptimalTime 3 3 3 ∧
    IsOptimalTime 4 3 7 ∧ IsOptimalTime 5 3 9 ∧ IsOptimalTime 6 3 14 :=
  prop8_proof

theorem thm20_capacity_three_optimal (n : ℕ) (hn : 7 ≤ n) :
    ∃ opt : ℕ, IsOptimalTime n 3 opt ∧
      36 * opt + 168 + (if n % 2 = 0 then 0 else 18) + (if n % 3 = 0 then 12 else 0) =
        6 * n ^ 2 + 72 * n :=
  thm20_proof n hn

theorem cor21_capacity_three_recurrence (n : ℕ) (hn : 13 ≤ n) :
    ∀ optPrev optCurr : ℕ,
      IsOptimalTime (n - 6) 3 optPrev →
      IsOptimalTime n 3 optCurr →
      optCurr = optPrev + 2 * n + 6 :=
  cor21_proof n hn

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
      4 * m * (s * n - m * s * (s - 1)) = n ^ 2 + 2 * m * n + r * (2 * m - r) :=
  thm26_opt_proof n k t hn hk ht

theorem thm26_star_floor_sum (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    IsStarOptimalTime n k (ceilDiv n 2) (∑ j ∈ Finset.range (n + 2 * k), j / (2 * k)) :=
  thm26_floor_sum_proof n k hn hk

end BridgeTorch
