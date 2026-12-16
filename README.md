# lean-envy-free-cake-cutting

A Lean 4 + Mathlib formalization of envy-free and proportional cake cutting, with quadratic lower bounds on the number of Robertson--Webb queries needed for an envy-free division.

**Paper:** [A Lean 4 Formalization of Quadratic Lower Bounds for Envy-Free Cake Cutting, with an Improved Constant](paper/main.pdf) (LaTeX sources in [`paper/`](paper/)). Author: Lorenzo Coacci. The Lean code and the paper were produced with substantial assistance from AI agents.

## What is proved

Model: the cake is `[0,1]`; a valuation is an atomless probability measure concentrated on the cake; an allocation is a partition of the cake into measurable pieces (pieces need not be connected).

| File | Theorem | Statement |
|---|---|---|
| `LeanCake/Basic.lean` | `exists_cut` | Cutting lemma: a knife can cut any prescribed value out of a measurable piece (intermediate value theorem). |
| `LeanCake/CutAndChoose.lean` | `cut_and_choose`, `exists_envyFree_two` | Two agents: an envy-free allocation exists. |
| `LeanCake/CutAndChoose.lean` | `EnvyFree.proportional` | For allocations of the whole cake, envy-free implies proportional. |
| `LeanCake/SelfridgeConway.lean` | `selfridge_conway` | Three agents: an envy-free allocation exists (Selfridge--Conway, with trimming and the leftover round). |
| `LeanCake/DubinsSpanier.lean` | `dubins_spanier` | Any `n >= 1` agents: a proportional allocation exists. |
| `LeanCake/RobertsonWebb.lean` | `cutAndChooseRW_correct`, `cutAndChooseRW_runs` | Robertson--Webb protocols as decision trees (`Protocol`, `Exec`); cut-and-choose is a correct 2-query protocol. |
| `LeanCake/LowerBound.lean` | `procaccia_lower_bound`, `procaccia_lower_bound'` | Procaccia's adversary bound (IJCAI 2009): a correct envy-free protocol uses `q` queries with `n(n-1) <= 2q` on the uniform profile. Procaccia's counting gives about `n^2/8`; the AM--HM step here gives `n(n-1)/2`. |
| `LeanCake/SharpBound.lean` | `each_agent_queried` | In a run of a correct envy-free protocol against uniform agents, every agent is asked at least `floor(n/2)` queries. |
| `LeanCake/SharpBound.lean` | **`sharp_lower_bound`** (main result) | Such a run uses at least `n * floor(n/2)` queries. |
| `LeanCake/SharpBound.lean` | `two_agents_exact` | Two agents: at least 2 queries are needed and cut-and-choose uses exactly 2, so the exact complexity is 2. |
| `LeanCake/ThreeAgents.lean` | `each_agent_twice`, `twice_lower_bound` | For `n >= 3`: every agent is asked at least 2 queries, so a run uses at least `2n` queries (`combined_lower_bound`: at least `n * max(floor(n/2), 2)`). |
| `LeanCake/ThreeAgents.lean` | **`three_agents_six`** (new) | Three agents: every correct envy-free protocol uses at least 6 queries (the general bounds give 3; Selfridge--Conway uses about 14). |

`CorrectEF P` means: every run of `P`, against every valuation profile and for every legal answer to a cut query, ends with an envy-free allocation of the whole cake.

## Honest positioning

This is a **formalization note**, not a new complexity result.

- On December 2, 2026, *Tight Deterministic Bounds for Exact Envy-Free Cake Cutting* (contributed by Aziz, Brânzei, Farhadi, Hajiaghayi, Mackenzie, Procaccia, Psomas, Ramakrishnan, Shah, Suzuki and Ye; <https://hexagonmath.org/2612.00180v2>) proved that the deterministic Robertson--Webb complexity of exact envy-free cake cutting is `Theta(n^3)`. That subsumes the asymptotic content of the quadratic bounds here. Its repository (<https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop>) reports Lean verifications of the cubic bounds.
- The `n * floor(n/2)` bound comes from the boundary form of Procaccia's perturbation, which is sketched in Section 1.2 of that paper; its Lemma 4.2 builds on Procaccia and credits Lemma A.1 of Cai, Malik, Mani and Ramakrishnan (Stanford CS 269I project manuscript, 2018). The contribution here is a machine-checked statement for all `n`. Numerically, `n * floor(n/2)` is larger than the explicit cubic lower bound `floor(n/10)^3 / 2` for `n < 1000`.
- The three-agent bound (`three_agents_six`, 6 queries) is, as far as we found, new, but small: an agent asked a single interval query only learns the value of that interval and its complement, so the adversary can move the value of the larger region (length at least 1/2) into another agent's piece without changing her answer, which makes her envious. It improves the general bounds only for `n = 3`, and the exact 3-agent complexity (between 6 and about 14) remains open.
- Related Lean work: [EconCSLib](https://github.com/gametheoryinlean/EconCSLib) (cut-and-choose, Dubins--Spanier) and [Mackenzie's formalization of the Aziz--Mackenzie protocol](https://github.com/SimonWMackenzie/aziz-mackenzie-bounded-lean).

## Build

Requires [elan](https://github.com/leanprover/elan). Lean `v4.37.0`, Mathlib `v4.37.0`.

```sh
lake exe cache get        # optional: download prebuilt Mathlib
lake build
lake env lean Axioms.lean # axiom audit
```

No `sorry`, no `admit`, no `native_decide`, no custom axioms. All 34 audited theorems depend only on `[propext, Classical.choice, Quot.sound]`; see [`axioms-output.txt`](axioms-output.txt).

## Paper

```sh
cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main
```

## License

MIT, see [LICENSE](LICENSE).
