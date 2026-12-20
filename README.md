# Erdős Problem #921 (`JSP-000765`): Largest Odd Girth of `k`-Chromatic `n`-Vertex Graphs

Unconditional Lean `v4.36.0` formalization over stock Mathlib resolving **Erdős Problem #921** (`Erdos921.erdos_921` from Google DeepMind's `FormalConjectures/ErdosProblems/921.lean`), originally posed by Erdős (1969) following Gallai (1963) and proved for all $k \ge 4$ by Kierstead, Szemerédi, and Trotter (1984):

> For every $k \ge 4$, let $f_k(n)$ denote the largest $m$ such that there exists an $n$-vertex simple graph with chromatic number $k$ in which every odd cycle has length $> m$. Then $f_k(n) \asymp n^{1/(k-2)}$.

Both halves of the theorem are proved **100% combinatorially** over stock Mathlib (`0` `sorry`, `0` `native_decide`, `0` custom axioms, and zero algebraic-topology dependencies):

- **Upper Bound ($c_2 = 8(k - 2) + 1$):** Formalizes Lemma 2 and Theorem 1 ($c = 2$ case) of Kierstead, Szemerédi, and Trotter (*Combinatorica* 4 (1984), 183–185). In any graph with no odd cycle of length $\le 4(k-2)s + 1$, every walk-ball of radius $2(k-2)s$ is $2$-colorable by shortest-walk distance parity; an extremal-cardinality induction on $2$-colorable subsets forces any non-$(k-1)$-colorable vertex set to have more than $s^{k-2}$ vertices.
- **Lower Bound ($c_1 = \frac{1}{2(k - 2)}$):** Constructs isolated-vertex paddings of Schrijver's cyclically $2$-stable Kneser subgraphs $SG(2m + k - 2, m)$ on `Fin n`, establishing $|V(SG(2m + d, m))| \le 2(m + d)^d$ via gap-compression injections, $2m + d \le d \cdot l$ for every odd cycle length $l$ via incidence double counting, $\chi \le d + 2$ by an explicit minimum-element coloring, and $\chi \ge d + 2$ via F. Meunier's greedy alternating-subsequence reduction (*J. Combin. Theory Ser. A* 118 (2011), `arXiv:0912.4748` §4) to a self-contained combinatorial proof of the **Octahedral Tucker's Lemma** via Prescott–Su hemisphere flag-parity double counting.

---

## Repository Structure

| File | Role |
| :--- | :--- |
| `Challenge.lean` | Frozen target specification matching `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` (`SimpleGraph.cycleLengths`, `SimpleGraph.oddCycleLengths`) and `FormalConjectures/ErdosProblems/921.lean` (`Erdos921.erdos_921`) verbatim. |
| `Erdos921Proofs/TuckerLemma.lean` | Signed vectors `SignVec N`, face order `LeSign`, boolean-word alternating parity, hemisphere chain-incidence modulo-2 pairing, and `octahedral_tucker_lemma`. |
| `Erdos921Proofs/KSTUpperBound.lean` | Structural walk slicing (`walkVert`, `walkTake`, `walkDrop`), odd closed walk to simple odd cycle reduction, shortest-walk parity $2$-coloring of walk-balls, KST Lemma 2 (`kst_lemma_two`), finite-$n$ bound `kst_finite_odd_cycle_upper`, and asymptotic bound `kst_asymptotic_upper_bound`. |
| `Erdos921Proofs/SchrijverLowerBound.lean` | Cyclically $2$-stable sets `SchrijverVert`, `schrijverGraph`, gap-compression bound `card_schrijverVert_le`, odd closed walk bound `schrijver_odd_closed_walk_lower`, explicit $(d+2)$-coloring, Meunier reduction `schrijverGraph_not_colorable`, `padGraph`, and `schrijver_asymptotic_lower_bound`. |
| `Erdos921Proofs.lean` | Proof library aggregator importing `TuckerLemma`, `KSTUpperBound`, and `SchrijverLowerBound`. |
| `Solution.lean` | Preserves the exact `Challenge.lean` declaration prefix and proves `Erdos921.erdos_921` plus companion public theorems `Erdos921.kst_finite_odd_cycle_upper_bound`, `Erdos921.schrijver_chromatic_and_odd_girth`, and `Erdos921.octahedral_tucker`. |
| `Audit.lean` | Compile-time verification that all public theorems use only `[propext, Classical.choice, Quot.sound]` and that `Solution.lean` preserves the verbatim `Challenge.lean` declaration prefix. |
| `comparator.json` | Challenge/Solution theorem-comparison configuration for `Erdos921.erdos_921`. |
| `formalization.yaml` | `v0.4` formalization metadata manifest. |
| `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md` | Mathematical proof architecture and specification fidelity audit. |

---

## Verification Commands

```bash
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

---

## Author & License

- **Author:** Tyler Wildberger
- **License:** Apache-2.0 (see `LICENSE`)
