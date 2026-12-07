# BridgeTorch

[![CI](https://github.com/WenVil/bridge-and-torch-generalizations/actions/workflows/ci.yml/badge.svg)](https://github.com/WenVil/bridge-and-torch-generalizations/actions/workflows/ci.yml)

Lean 4 (`leanprover/lean4:v4.36.0`) formalization of Thang Pang Ern and Gerard Sayson, *"Some Generalizations of the Bridge and Torch Problem,"* *Journal of Integer Sequences*, Vol. 29 (2026), Article 26.5.6 ([preprint arXiv:2608.05190](https://arxiv.org/abs/2608.05190)), proving optimal crossing-time formulas for capacity $c = 2$ ([OEIS A078476](https://oeis.org/A078476)), minimum trips by the fastest person ([OEIS A109613](https://oeis.org/A109613)), closed-form and period-6 recurrence results for capacity $c = 3$ ([OEIS A392834](https://oeis.org/A392834)), and optimal parallel schedules on star graphs S(k).

Built following the [Palomar Registry](https://palomar-registry.org/) Challenge/Solution specification (`module` headers, `comparator.json`, and `formalization.yaml` v0.4).

## Mathematical Overview and Statement Alignment

Consider $n$ people $\lbrace 1, \dots, n \rbrace$ where person $i$ requires time $i$ to cross a bridge. On a single bridge of capacity $c$, all people start on the left bank with one torch and must reach the right bank via alternating forward and return crossings of size $1 \le |m| \le c$, where each crossing takes $\mathrm{max}_{i \in m} i$ time. On a star graph $S(k)$ with $k$ capacity-2 bridges meeting at a central hub and $t$ shared torches, disjoint groups of size $1$ or $2$ may traverse disjoint bridges simultaneously in one parallel step.

| Paper Result (JIS Vol. 29, `ern6.pdf`) | Comparator Target (`Challenge.lean` / `Solution.lean`) | Module | Summary |
| --- | --- | --- | --- |
| **Theorem 1** ([OEIS A078476](https://oeis.org/A078476)) | `BridgeTorch.thm1_capacity_two_optimal` | `BridgeTorch.CapacityTwo` | For $n \ge 2$, $8 T(n) + c_0(n) = 2n^2 + 24n$ where $c_0(n) = 40$ ($2 \mid n$) or $42$ ($2 \nmid n$), and $T(n) = \lfloor(n^2 + 12n - 20)/4\rfloor$. |
| **Proposition 6** ([OEIS A109613](https://oeis.org/A109613)) | `BridgeTorch.prop6_min_person1_trips` | `BridgeTorch.CapacityTwo` | For $n \ge 1$, the minimum trips by person $1$ among all optimal capacity-2 schedules is $2\lceil n / 2 \rceil - 1$. |
| **Proposition 8** | `BridgeTorch.prop8_capacity_three_initial` | `BridgeTorch.CapacityThreeInit` | Exact capacity-3 base values: $T_3(1) = 1$, $T_3(2) = 2$, $T_3(3) = 3$, $T_3(4) = 7$, $T_3(5) = 9$, $T_3(6) = 14$. |
| **Theorem 12 & Theorem 20** ([OEIS A392834](https://oeis.org/A392834)) | `BridgeTorch.thm20_capacity_three_optimal` | `BridgeTorch.CapacityThree` | For $n \ge 7$, $36 T_3(n) + 168 + c_2(n) + c_3(n) = 6n^2 + 72n$, where $c_2(n) = 0$ ($2 \mid n$) or $18$ ($2 \nmid n$) and $c_3(n) = 12$ ($3 \mid n$) or $0$ ($3 \nmid n$). |
| **Proposition 11 & Corollary 21** | `BridgeTorch.cor21_capacity_three_recurrence` | `BridgeTorch.CapacityThree` | Period-6 recurrence: for $n \ge 13$, $T_3(n) = T_3(n - 6) + 2n + 6$. |
| **Theorem 26 (Eqs. 16–17)** | `BridgeTorch.thm26_star_graph_optimal` | `BridgeTorch.StarGraph` | For $n \ge 2, k \ge 1, t \ge 1$ with $m = \mathrm{min}(k, t)$, $s = \lceil n/(2m) \rceil$, $r = n \bmod (2m)$: $sn - ms(s-1) \le T(n, k, t) \le T(n)$, equality holds when $t \ge \lceil n/2 \rceil$, and $4m(sn - ms(s-1)) = n^2 + 2mn + r(2m - r)$. |
| **Theorem 26 (Eq. 18)** | `BridgeTorch.thm26_star_floor_sum` | `BridgeTorch.StarGraph` | Abundant-torch floor sum: for $n \ge 1$ and $k \ge 2$, $T(n, k, \lceil n/2 \rceil) = \sum_{j=0}^{n + 2k - 1} \lfloor j / (2k) \rfloor$. |

### Division-Free & State-Machine Formulations

1. **Cleared denominators & integer LP duals over `ℕ` and `ℤ`**: Theorem 1 clears denominators by $8$, and Theorem 20 clears denominators by $36$ while replacing $-8\cos(2n\pi/3)$ with its exact period-3 integer value `if n % 3 = 0 then -8 else 4`. All proofs stay purely in `ℕ`/`ℤ` without rational (`ℚ`) or real (`ℝ`) types: for `c = 2`, the dual weights `price2` (`0` for $t \le 2$, `(3 * t - 4) / 2` for $t \ge 3$, multiplier $\lambda = 5$) and telescoping sum `sum_price2_exact` operate directly in unscaled `ℕ`; for `c = 3`, `prop17_exact_slack` scales the dual weights by $6$ (`Y6`, `fwdSlack6`, `retSlack6`) and `thm20_lower_bound` clears denominators by $36$.
2. **State machines (`Bank`, `BridgeState`, `StarState`)**:
   - Single bridge (`BridgeTorch.Defs`): people $\lbrace 0, \dots, n - 1 \rbrace$ on `Fin n` have crossing times $i.\mathrm{val} + 1$. `ValidStep` enforces non-empty subsets of cardinality $\le c$ residing entirely on the current torch bank; `ValidSchedule` terminates when the left bank is empty.
   - Star graph $S(k)$ (`BridgeTorch.Defs`): parallel steps `List (StarMove n k t)` enforce valid torch indices (`Fin t`), distinct star bridges (`(step.map StarMove.edge).Nodup`), distinct torches (`(step.map StarMove.torch).Nodup`), pairwise disjoint mover sets of cardinality $1$ or $2$ (`mv.movers.Nonempty ∧ mv.movers.card ≤ 2`), and parallel duration equal to the maximum move cost in the step.
3. **Guarded subtraction & ceiling division**: `ceilDiv a b := (a + b - 1) / b` for $b \ge 1$, and subtractions such as $m s (s - 1) \le s n$ in Theorem 26 are backed by explicit inequalities in the theorem statement.

## Proof Architecture

- [Challenge.lean](Challenge.lean): Self-contained 278-line auditable statement surface (imports finite Mathlib modules only; holds the 7 deliberate statement-surface `sorry`s required by Comparator).
- [BridgeTorch/Defs.lean](BridgeTorch/Defs.lean): Verbatim shared definitions (`ceilDiv`, `Bank`, `BridgeState`, `ValidStep`, `ValidSchedule`, `IsOptimalTime`, `person1Trips`, `StarMove`, `StarState`, `ValidStarStep`, `ValidStarSchedule`, `IsStarOptimalTime`).
- [BridgeTorch/Basic.lean](BridgeTorch/Basic.lean): Optimality uniqueness lemmas (`IsOptimalTime.unique`, `IsStarOptimalTime.unique`), `ceilDiv` arithmetic, `stepCost`/`scheduleCost` additivity, and schedule embedding helpers (`embedMovers`).
- [BridgeTorch/CapacityTwo.lean](BridgeTorch/CapacityTwo.lean): Recursive optimal `c = 2` schedules (`optSched2`), unscaled `ℕ` dual-price lower bound `thm1_lower_bound` (`price2` with $\lambda = 5$, `local_ineq_c2`, `return_ineq_c2`, and `sum_price2_exact`), Theorem 1 (`thm1_proof`), and Proposition 6 (`prop6_proof` via `optSched2_p1_trips` and `lem7_capacity_two`, combining the return-cost bound `ret_cost_bound` with forward crossing counts across cost thresholds from `fwd_layer2_bound` and `list_card_ge_cover` plus optimality to bound person-1 trips).
- [BridgeTorch/StarGraph.lean](BridgeTorch/StarGraph.lean): Single-bridge simulation upper bound `optStar_le_opt2` (`embedBridgeSched`), threshold-covering lower bound `star_lower_bound` (proving every person makes an outward move via `person_outward_step_exists`, capping outward movers per step at $2m$ via `outwardMovers_card_le`, bounding cost-threshold steps via `list_card_ge_cover_B`, and summing with `sum_ceilDiv_identity`), abundant-torch batch construction `batchSchedFrom` (`abundant_torch_optimal` for `ceilDiv n 2 ≤ t`), quadratic remainder identity `eq17_identity` (`thm26_opt_proof`), and Eq. (18) floor sum `thm26_floor_sum_proof` (shifting `∑ j, j / (2 * k)` into `∑ u, ceilDiv u (2 * k)` via `sum_floor_eq_sum_ceilDiv` and comparing against `abundant_torch_optimal` in cases `k ≤ t` and `k > t`).
- [BridgeTorch/CapacityThreeInit.lean](BridgeTorch/CapacityThreeInit.lean): Kernel-decidable schedule checker `valid_and_cost_of_checkSched`, scaled $D = 6$ dual weights `Y6` and slack identity `prop17_exact_slack`, and `prop8_proof` for $T_3(1)\dots T_3(6) = 1, 2, 3, 7, 9, 14$ using checked witnesses `s3_1_steps`..`s3_6_steps` paired with lower bounds: `last_person_lower_bound` ($n = 1\text{--}3$), standalone forward/return length and case analysis `lb_c3_n4` ($n = 4$), direct `prop17_exact_slack` evaluation `lb_c3_n5` ($n = 5$), and `prop17_exact_slack` plus `fwdSlack6_fin6_facts`, singleton-return constraints, and parity/count contradiction `lb_c3_n6` ($n = 6$).
- [BridgeTorch/CapacityThree.lean](BridgeTorch/CapacityThree.lean): Closed-form target `targetT3`, Proposition 11 six-step reduction `prop11Pfx` built on checked optimal bases `s3_7_steps`..`s3_12_steps` (`optSched3`), global $D = 6$ slack with $36$-cleared gap lower bound `thm20_lower_bound`, Theorem 20 (`thm20_proof`), and Corollary 21 (`cor21_proof` via `targetT3_step`).
- [BridgeTorch.lean](BridgeTorch.lean): Root library export module.
- [Solution.lean](Solution.lean): Complete implementation of the 7 theorems listed in [comparator.json](comparator.json).

## Local & CI Verification

Requirements: [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.36.0`, Python 3, and (for `lake comparator` sandboxing on Linux) `bubblewrap`.

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux: runs lake comparator with NanoDa & con-ron
```

All seven compared declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `sorryAx`, or `native_decide` outside [Challenge.lean](Challenge.lean). GitHub Actions (`.github/workflows/ci.yml`) validates metadata against `formalization.yaml` v0.4, verifies source hygiene, executes `lake build` and `#print axioms` checks, and runs `lake comparator` on `ubuntu-latest`.

## Provenance & Licence

- **Author & Maintainer**: `WenVil` (human-directed three-stage formalization: Phase 1 manual paper audit, Python DP sanity checks on small $n$, and statement freeze in `Challenge.lean`; Phase 2A/2B modular proof construction in `BridgeTorch/*` assisted by Antigravity running `gemini-4-hydrogen-xhigh` under a Lean 4.36.0 compiler feedback loop; Phase 3 audit, CI, and Comparator verification).
- **Licence**: [MIT License](LICENSE).
