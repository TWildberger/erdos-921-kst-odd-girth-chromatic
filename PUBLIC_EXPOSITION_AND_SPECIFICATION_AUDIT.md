# Public Mathematical Exposition and Specification Audit — Erdős Problem #921 (`JSP-000765`)

## 1. Problem Statement and Specification Fidelity

In 1969, following Gallai's 1963 work on critical graphs without short odd cycles, Paul Erdős asked for the asymptotic order (as $n \to \infty$, for fixed $k \ge 4$) of the largest threshold $f_k(n)$ such that there exists an $n$-vertex $k$-chromatic simple graph whose odd cycles all have length strictly greater than $f_k(n)$. Kierstead, Szemerédi, and Trotter (1984) proved that

$$f_k(n) \asymp_k n^{1/(k-2)} \qquad (\forall k \ge 4).$$

### Exact Alignment with `FormalConjectures/ErdosProblems/921.lean`

`Challenge.lean` and `Solution.lean` share the exact byte-for-byte declaration block (enforced at compile time by `Audit.lean`):

1. `SimpleGraph.cycleLengths`:
   `{m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}`
2. `SimpleGraph.oddCycleLengths`:
   `{m ∈ G.cycleLengths | Odd m}`
3. `Erdos921.erdos_921`:
   ```lean
   theorem erdos_921 :
       ∀ (k : ℕ), 4 ≤ k →
         ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
           (∀ᶠ (n : ℕ) in atTop,
             (∃ (G : SimpleGraph (Fin n)),
               G.chromaticNumber = (k : ℕ∞) ∧
               ∀ l ∈ G.oddCycleLengths, c₁ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)) < (l : ℝ))) ∧
           (∀ᶠ (n : ℕ) in atTop,
             ∀ (G : SimpleGraph (Fin n)),
               G.chromaticNumber = (k : ℕ∞) →
               ∃ l ∈ G.oddCycleLengths, (l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)))
   ```

### Non-Vacuity & Edge-Case Audit

- **`ℕ∞`-valued `SimpleGraph.chromaticNumber`:** In Mathlib `v4.36.0`, `G.chromaticNumber` takes values in `ℕ∞` (`⊤` for non-colorable infinite graphs, coerced `(k : ℕ∞)` for finite `k`-chromatic graphs). On `Fin n`, `G.chromaticNumber = (k : ℕ∞)` is characterized by `SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable`: `G.Colorable k ∧ ¬ G.Colorable (k - 1)`. Neither conjunct of `erdos_921` can hold vacuously:
  - The lower-bound conjunct existentially constructs an explicit `G : SimpleGraph (Fin n)` with `G.chromaticNumber = (k : ℕ∞)` for every `n ≥ 2 * (2 * (k - 2) + 4) ^ (k - 2)`. Notice also that a `k`-chromatic graph with $k \ge 4 > 2$ cannot be bipartite, so `G.oddCycleLengths` is necessarily **nonempty** (in fact, our upper-bound conjunct simultaneously proves `∃ l ∈ G.oddCycleLengths, ...` for that very `G`!).
  - The upper-bound conjunct holds universally for every `n ≥ 1` and every `G : SimpleGraph (Fin n)` satisfying `G.chromaticNumber = (k : ℕ∞)`, producing an explicit odd simple cycle (`w.IsCycle ∧ Odd w.length`) of length $l \le (8(k - 2) + 1) n^{1/(k-2)}$.
- **Real division and `Real.rpow`:** Because $k \ge 4$, $(k : \mathbb{R}) - 2 \ge 2 > 0$, so the exponent $1 / ((k : \mathbb{R}) - 2)$ is strictly positive in `[0, 1/2]` and encounters zero division-by-zero or negative-base pathologies.

---

## 2. Upper Bound Architecture (`Erdos921Proofs/KSTUpperBound.lean`)

Let $t = k - 2 \ge 2$ and $s = \lceil n^{1/t} \rceil \ge 1$ (so $n \le s^t$). We prove that every $k$-chromatic graph $G$ on `Fin n` has an odd simple cycle of length $l \le 4ts + 1$:

1. **Odd Closed Walk $\implies$ Short Odd Simple Cycle (`odd_closed_walk_has_short_odd_cycle`):**
   By strong induction on `w.length`: if a closed walk `w : G.Walk u u` of odd length $L$ repeats a vertex `walkVert w i = walkVert w j` ($0 \le i < j \le L$, $(i, j) \ne (0, L)$), slicing `w` via structural `walkTake`/`walkDrop` decomposes $L = L_1 + L_2$ into two strictly shorter closed walks, at least one of which has odd length. When no interior vertex repeats, $L \ge 1$ (odd) and $L \ne 1$ (by `G.loopless`), so $L \ge 3$; hence `w.support.tail.Nodup` and `w.edges.Nodup` both follow (a backtrack at $L \ge 3$ would force a repeated interior vertex), making `w` a genuine `SimpleGraph.Walk.IsCycle`.
2. **Walk-Ball Parity $2$-Coloring (`isSetColorable_two_of_inBall`):**
   Define `InBall G x₀ R y := ∃ w : G.Walk x₀ y, w.length ≤ R` (avoiding `SimpleGraph.dist = 0` sentinel collisions across disconnected components). If $G$ has no odd cycle of length $\le 2R + 1$, coloring each $y$ in the walk-ball of radius $R$ by `(Nat.find (hS y hy)) % 2 : Fin 2` is a valid $2$-coloring: any monochromatic edge $y_1 \sim y_2$ between shortest-walk distances $d_1 \equiv d_2 \pmod 2$ ($d_1, d_2 \le R$) concatenates to a closed walk from $x_0$ of odd length $d_1 + 1 + d_2 \le 2R + 1$, yielding an odd simple cycle of length $\le 2R + 1$.
3. **Kierstead–Szemerédi–Trotter Lemma 2 (`kst_lemma_two`):**
   Assuming every walk-ball of radius $2ts$ in $G$ is $2$-colorable, we prove by induction on $l \le t$ that for every $W \subseteq V$ that is not $(l + 1)$-colorable and every independent set $I \subseteq W$, there exist $x_0 \in V$ and $Q \subseteq W \setminus I$ with $|Q| \ge s^l$ and $Q \subseteq B_G(x_0, 2ls)$:
   - *Base $l = 0$:* Non-$1$-colorability gives an edge $u \sim v$ in $W$; independence of $I$ implies $u \notin I$ or $v \notin I$, giving a singleton $Q$ of size $1 = s^0$ at radius $0$.
   - *Step $l = m + 1 \le t$:* Choose a $2$-colorable subset $H = J_0 \sqcup J_1 \subseteq W$ maximizing $|H|$. Because $J_0$ is independent and $W$ is not $(m + 2)$-colorable, $W' = W \setminus J_0$ is not $(m + 1)$-colorable. Applying the IH to $(W', J_1)$ yields $P_0 \subseteq W \setminus H$ (`Disjoint H P_0`) and $x_0$ with $|P_0| \ge s^m$ and $P_0 \subseteq B_G(x_0, 2ms)$. Stratifying $H$ by exact walk-distance shells $P_1, P_2, \dots$ from $P_0$, for each $1 \le j \le 2s - 1$, replacing $R_{\mathrm{del}} = (P_j \cup P_{j+1}) \setminus I$ in $H$ by $P_0$ produces a $2$-colorable subset $H' = H_0 \cup H_1 \subseteq W$ (with $H_0 \subseteq B_G(x_0, 2ts)$ $2$-colorable by local $2$-colorability, $H_1 \subseteq H$ $2$-colorable, and zero edges between $H_0$ and $H_1$ by distance-shell adjacency and independence of $I$). Maximality of $|H|$ forces $|(P_j \cup P_{j+1}) \setminus I| \ge |P_0| \ge s^m$. Taking the disjoint union across $j = 1, 3, \dots, 2s - 1$ yields $Q \subseteq H \setminus I \subseteq W \setminus I$ of size $\ge s \cdot s^m = s^{m+1}$ inside $B_G(x_0, 2(m+1)s)$.
4. **Conclusion (`kst_finite_odd_cycle_upper`, `kst_asymptotic_upper_bound`):**
   At $l = t = k - 2$, taking $W = \mathrm{univ}$ and $I = \{0\}$ (singleton is independent) gives $s^t \le |Q| \le n - 1 < n \le s^t$, a contradiction. With $s = \lceil n^{1/t} \rceil \le 2 n^{1/t}$ ($n \ge 1$), we obtain $l \le 4ts + 1 \le (8(k - 2) + 1) n^{1/(k-2)}$.

---

## 3. Lower Bound Architecture (`TuckerLemma.lean` & `SchrijverLowerBound.lean`)

Let $d = k - 2 \ge 2$. Given $n \ge 2(2d + 4)^d$, set $r = (n / 2)^{1/d}$, $q = \lfloor r \rfloor$, and $m = q - d \ge 2$, and consider Schrijver's stable-Kneser graph $SG(N, m)$ ($N = 2m + d$), whose vertices are cyclically $2$-stable $m$-subsets of `Fin N` ($2 \le y - x \le N - 2$ for all $x < y$ in $S$) and whose edges join disjoint subsets:

1. **Vertex Bound $|V(SG(2m + d, m))| \le 2(m + d)^d$ (`card_schrijverVert_le`):**
   Splitting vertices into `U_no` ($N - 1 \notin S$) and `U_yes` ($N - 1 \in S$), the gap-compression maps $a_r \mapsto a_r - r$ (into `Fin (m + d)`) and $a_r \mapsto a_r - 1 - r$ on $S \setminus \{N - 1\}$ (into `Fin (m - 1 + d)`) inject `U_no` and `U_yes` into $\binom{m+d}{m} = \binom{m+d}{d} \le (m + d)^d$ and $\binom{m-1+d}{m-1} = \binom{m-1+d}{d} \le (m + d)^d$, giving $|V| \le 2(m + d)^d = 2q^d \le 2r^d = n$.
2. **Odd Cycle Double-Counting Bound $2m + d \le d \cdot l$ (`schrijver_odd_closed_walk_lower`):**
   Along any closed walk $S_0, \dots, S_{l-1}$ of odd length $l = 2q' + 1$ in $SG(2m + d, m)$, disjointness of consecutive sets implies that each element $x \in \mathrm{Fin}\,N$ appears in at most $q' = (l - 1)/2$ sets around the odd cycle. Double counting $\sum_{i=0}^{l-1} |S_i| = lm \le N q'$ yields $2lm \le (2m + d)(l - 1)$, i.e., $2m + d \le dl$.
3. **Explicit $(d + 2)$-Coloring (`schrijverGraph_colorable`):**
   Coloring $S$ by $\min(\min S, d + 1) \in \mathrm{Fin}(d + 2)$ makes color classes $0, \dots, d$ intersecting at color $i$ and confines color class $d + 1$ to $m$-subsets of $\{d + 1, \dots, 2m + d - 1\}$ (size $2m - 1 < 2m$), which pairwise intersect by Pigeonhole.
4. **Combinatorial Octahedral Tucker's Lemma (`octahedral_tucker_lemma` in `TuckerLemma.lean`):**
   Proved completely from first principles via Prescott–Su hemisphere flag-parity double counting: on `Chain N m k` ($k$-chains of nonzero signed vectors supported on coordinates $< m$), assuming an antipodal labeling `lbl` has no complementary nested pair `LeSign A B` with `lbl A = - lbl B`, every $(m + 1)$-flag in the upper hemisphere $U_{m+1}^+$ has an even number of $+$-alternating $m$-faces unless the flag itself is $+$-alternating or $-$-alternating (`chain_posAlt_faces_mod_two`), while interior $m$-chains have exactly $2$ extensions in $U_{m+1}^+$ and equatorial $m$-flags have $1$ extension (`upperHemisphere_incidence_mod_two`). Pairing $-$-alternating flags in $U_{m+1}^+$ with $+$-alternating flags in $U_{m+1}^-$ by antipodality preserves `Odd (# of +-alternating m-flags)` inductively up to $m = N$, contradicting `|lbl X| ≤ N - 1`.
5. **Meunier's Reduction $\chi(SG(2m + d, m)) \ge d + 2$ (`schrijverGraph_not_colorable`):**
   Given a putative $(d + 1)$-coloring `col`, our right-to-left greedy alternating scan `altFrom X (nzList X)` produces a strictly increasing alternating-sign coordinate sequence of length `altLen X`, satisfying sublist monotonicity (`altFrom_sublist_bound`) with strict $+1$ jump whenever head signs differ. When `altLen X < 2m`, `lbl X = ± altLen X ∈ {±1, ..., ±(2m - 1)}`; when `altLen X ≥ 2m`, even and odd positions of the first $2m$ alternating indices form two disjoint cyclically $2$-stable $m$-subsets inside $X^+$ and $X^-$ (`exists_schrijver_pos_neg_of_alt_ge`), forcing the maximum colors `cPos` on $X^+$ and `cNeg` on $X^-$ to differ (`cPos ≠ cNeg`) and yielding a strictly antipodal label `lbl X ∈ {±2m, ..., ±(2m + d - 1)}` (`|lbl X| ≤ N - 1`) with no complementary nested pair — contradicting `octahedral_tucker_lemma`.
6. **Isolated-Vertex Padding (`padGraph`, `schrijver_asymptotic_lower_bound`):**
   Embedding `SchrijverVert (2m + d) m ↪ Fin n` and leaving the remaining $n - |V|$ vertices isolated preserves `chromaticNumber = (k : ℕ∞)` and lifts every odd cycle of `G` to an odd closed walk of the same length $l$ in $SG(2m + d, m)$, yielding $l \ge (2m + d)/d > \frac{1}{2(k - 2)} n^{1/(k-2)}$.

---

## 4. Axiom and Hygiene Summary

- **Permitted Axioms Only:** `Audit.lean` verifies `collectAxioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ across all four public theorems (`Erdos921.erdos_921`, `Erdos921.kst_finite_odd_cycle_upper_bound`, `Erdos921.schrijver_chromatic_and_odd_girth`, `Erdos921.octahedral_tucker`).
- **Zero `sorry` / `native_decide` / `Lean.ofReduceBool`:** Confirmed across all `.lean` files.
