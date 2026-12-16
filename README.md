# lean-envy-free-cake-cutting

A Lean 4 + Mathlib proof that **three agents need at least 6 Robertson--Webb queries** for an exact envy-free cake division (more generally, for n >= 3 every agent must be queried at least twice), together with a formalization of the classical existence results and of quadratic lower bounds.

## Main result

```lean
theorem three_agents_six (P : Protocol 3) (hP : CorrectEF P) {A} {q}
    (h : Exec (fun _ => uniform) P A q) : 6 <= q
```

Every deterministic Robertson--Webb protocol that always returns a complete envy-free allocation for three agents uses at least 6 queries (in `LeanCake/ThreeAgents.lean`). Previously the explicit lower bounds for three agents in the standard interval-query model gave 3 (one query per agent); Selfridge--Conway uses at most 14 queries (13 in one accounting), so the exact 3-agent complexity is between 6 and 13/14 and remains open.

Idea: against uniform valuations every piece has length 1/n <= 1/3. An agent asked only one interval query reveals only how her value splits between that interval and its complement; one of the two regions has length >= 1/2, and the adversary moves all of its value into part of another agent's piece without changing her answer, so she envies that agent.

**Paper:** [Three Agents Need Six Queries: A Machine-Checked Lower Bound for Envy-Free Cake Cutting](paper/main.pdf) (LaTeX sources in [`paper/`](paper/)). Author: Lorenzo Coacci. The Lean code, the literature search and the paper were produced with substantial assistance from AI agents.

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
| `LeanCake/SharpBound.lean` | `sharp_lower_bound` (boundary counting) | Such a run uses at least `n * floor(n/2)` queries. |
| `LeanCake/SharpBound.lean` | `two_agents_exact` | Two agents: at least 2 queries are needed and cut-and-choose uses exactly 2, so the exact complexity is 2. |
| `LeanCake/ThreeAgents.lean` | `each_agent_twice`, `twice_lower_bound` | For `n >= 3`: every agent is asked at least 2 queries, so a run uses at least `2n` queries (`combined_lower_bound`: at least `n * max(floor(n/2), 2)`). |
| `LeanCake/ThreeAgents.lean` | **`three_agents_six`** (main result) | Three agents: every correct envy-free protocol uses at least 6 queries (the general bounds give 3; Selfridge--Conway uses at most 14). |

`CorrectEF P` means: every run of `P`, against every valuation profile and for every legal answer to a cut query, ends with an envy-free allocation of the whole cake.

## Novelty and honest positioning

- **Novelty.** To the best of our knowledge, after the search described in Section 9 of the paper (Procaccia 2009 and his Handbook chapter, the Theta(n^3) paper and its Lean repository, Brânzei--Nisan, Stromquist, Hollender--Rubinstein, Aziz--Mackenzie, Amanatidis et al., Segal-Halevi et al., recent lecture notes, EconCSLib, MathOverflow / CS Theory Stack Exchange), the bound of 6 interval queries for three agents has not been stated before. The argument is elementary and may be known informally; pointers to an earlier statement are welcome (please open an issue).
- **Query model matters.** If queries are counted as prefix queries v([0,x]), as in the lower-bound part of the Theta(n^3) paper, 6 for three agents already follows from its Lemma 4.2 (each agent must be queried at each of the >= 2 boundaries, one point per prefix query). In the standard interval model, that boundary counting gives only 3; the new point is that 6 survives there.
- **Context.** On December 2, 2026, *Tight Deterministic Bounds for Exact Envy-Free Cake Cutting* (contributed by Aziz, Brânzei, Farhadi, Hajiaghayi, Mackenzie, Procaccia, Psomas, Ramakrishnan, Shah, Suzuki and Ye; <https://hexagonmath.org/2612.00180v2>) proved that the deterministic complexity is `Theta(n^3)`, which subsumes the asymptotic content of everything here. Its explicit lower bound is stated for n >= 10.
- The `n * floor(n/2)` bound is the boundary-counting argument sketched in Section 1.2 of that paper (its Lemma 4.2 builds on Procaccia and credits Lemma A.1 of Cai, Malik, Mani and Ramakrishnan, 2018). Here it is machine-checked for all n; numerically it exceeds the explicit cubic bound `floor(n/10)^3 / 2` for n < 1000.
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
