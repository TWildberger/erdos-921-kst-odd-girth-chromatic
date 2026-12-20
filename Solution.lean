/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Erdos921Proofs

/-!
# Erdős Problem 921 (`JSP-000765`): Largest Odd Girth of `k`-Chromatic `n`-Vertex Graphs

Unconditional proof of `Erdos921.erdos_921` (`f_k(n) ≍ n^{1/(k-2)}` for all `k ≥ 4`), combining:
- **Lower bound (`c₁ = 1 / (2 * (k - 2))`):** Padded Schrijver stable-Kneser graphs `SG(2m + k - 2, m)`
  with F. Meunier's combinatorial reduction to the Octahedral Tucker's Lemma (`Erdos921Proofs.TuckerLemma`,
  `Erdos921Proofs.SchrijverLowerBound`).
- **Upper bound (`c₂ = 8 * (k - 2) + 1`):** Kierstead–Szemerédi–Trotter (1984) extremal-cardinality
  `2`-colorable subset induction (`Erdos921Proofs.KSTUpperBound`).

*References:*
- [erdosproblems.com/921](https://www.erdosproblems.com/921)
- [Er69b] Erdős, P., *Problems and results in chromatic graph theory*. Proof Techniques in Graph
  Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27–35.
- [Ga63] Gallai, T., *Kritische Graphen. I*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1963),
  165–192.
- [KST84] Kierstead, H. A., Szemerédi, E. and Trotter, W. T., *On coloring graphs with locally
  small chromatic number*. Combinatorica 4 (1984), 183–185.
- [Sch78] Schrijver, A., *Vertex-critical subgraphs of Kneser graphs*. Nieuw Arch. Wisk. (3) 26
  (1978), 454–461.
- [Meu11] Meunier, F., *The chromatic number of almost stable Kneser hypergraphs*. J. Combin.
  Theory Ser. A 118 (2011), 1820–1828 (`arXiv:0912.4748`, §4).
- [PS05] Prescott, T. and Su, F. E., *A constructive proof of Ky Fan's generalization of Tucker's
  lemma*. Amer. Math. Monthly 112 (2005), 151–154.
-/

@[expose] public section

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G` (matching
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` verbatim). -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- `G.oddCycleLengths` is the set of lengths of odd cycles in `G` (matching
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` verbatim). -/
def oddCycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m ∈ G.cycleLengths | Odd m}

end SimpleGraph

open Filter

namespace Erdos921

/--
Let $k \ge 4$ and let $f_k(n)$ be the largest $m$ such that there is a graph on $n$ vertices with
chromatic number $k$ in which every odd cycle has length $> m$. Then $f_k(n) \asymp n^{1/(k-2)}$.

Proved for all $k \ge 4$ by Kierstead, Szemerédi, and Trotter [KST84]. Matches
`FormalConjectures/ErdosProblems/921.lean` (`Erdos921.erdos_921`) verbatim.
-/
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
            ∃ l ∈ G.oddCycleLengths, (l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2))) := by
  intro k hk
  rcases Erdos921Proofs.schrijver_asymptotic_lower_bound k hk with ⟨c₁, hc₁, N₀, hlow⟩
  rcases Erdos921Proofs.kst_asymptotic_upper_bound k hk with ⟨c₂, hc₂, hupp⟩
  refine ⟨c₁, c₂, hc₁, hc₂, ?_, ?_⟩
  · rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    rcases hlow n hn with ⟨G, hchi, hodd⟩
    exact ⟨G, hchi, fun l hl => hodd l ⟨hl.1, hl.2⟩⟩
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn G hchi => ?_⟩
    rcases hupp n hn G hchi with ⟨l, hl, hle⟩
    exact ⟨l, ⟨hl.1, hl.2⟩, hle⟩

/-- Explicit finite-`n` Kierstead–Szemerédi–Trotter (1984) odd-cycle upper bound:
for every `k ≥ 4`, `n ≥ 1`, and `s ≥ 1` with `n ≤ s ^ (k - 2)`, every `k`-chromatic graph
`G : SimpleGraph (Fin n)` contains an odd simple cycle of length `l ≤ 4 * (k - 2) * s + 1`. -/
theorem kst_finite_odd_cycle_upper_bound {k n s : ℕ} (hk : 4 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hns : n ≤ s ^ (k - 2)) (G : SimpleGraph (Fin n)) (hchi : G.chromaticNumber = (k : ℕ∞)) :
    ∃ l ∈ G.oddCycleLengths, l ≤ 4 * (k - 2) * s + 1 := by
  rcases Erdos921Proofs.kst_finite_odd_cycle_upper hk hn hs hns G hchi with ⟨l, hl, hle⟩
  exact ⟨l, ⟨hl.1, hl.2⟩, hle⟩

/-- Explicit Schrijver stable-Kneser graph `SG(2m + d, m)` (`d ≥ 2`, `m ≥ 2`) witness theorem:
`SG(2m + d, m)` has at most `2 * (m + d) ^ d` vertices, exact chromatic number `d + 2`,
and every odd simple cycle in `SG(2m + d, m)` has length `l` satisfying `2 * m + d ≤ d * l`. -/
theorem schrijver_chromatic_and_odd_girth {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    Fintype.card (Erdos921Proofs.SchrijverVert (2 * m + d) m) ≤ 2 * (m + d) ^ d ∧
    (Erdos921Proofs.schrijverGraph (2 * m + d) m (Nat.one_le_of_lt hm)).chromaticNumber =
      ((d + 2 : ℕ) : ℕ∞) ∧
    ∀ l ∈ (Erdos921Proofs.schrijverGraph (2 * m + d) m (Nat.one_le_of_lt hm)).oddCycleLengths,
      2 * m + d ≤ d * l := by
  refine ⟨Erdos921Proofs.card_schrijverVert_le hd hm,
    Erdos921Proofs.schrijverGraph_chromaticNumber (Nat.one_le_of_lt hd) (Nat.one_le_of_lt hm), ?_⟩
  intro l ⟨⟨_, w, _, hlen⟩, hodd⟩
  exact Erdos921Proofs.schrijver_odd_closed_walk_lower (Nat.one_le_of_lt hm) w hlen hodd

/-- Combinatorial Octahedral Tucker's Lemma on `{-1, 0, +1}^N`:
any antipodal labeling `lbl : SignVec N → ℤ` (`N ≥ 1`) assigning nonzero labels of magnitude
`≤ N - 1` to all nonzero signed vectors admits a face-nested pair `LeSign A B` with
`lbl A = - lbl B`. -/
theorem octahedral_tucker {N : ℕ} (hN : 1 ≤ N)
    (lbl : Erdos921Proofs.SignVec N → ℤ)
    (hnz : ∀ X : Erdos921Proofs.SignVec N, Erdos921Proofs.suppVec X ≠ ∅ → lbl X ≠ 0)
    (hub : ∀ X : Erdos921Proofs.SignVec N, Erdos921Proofs.suppVec X ≠ ∅ → (lbl X).natAbs ≤ N - 1)
    (hantip : ∀ X : Erdos921Proofs.SignVec N, Erdos921Proofs.suppVec X ≠ ∅ →
      lbl (Erdos921Proofs.negVec X) = - lbl X) :
    ∃ A B : Erdos921Proofs.SignVec N,
      Erdos921Proofs.suppVec A ≠ ∅ ∧ Erdos921Proofs.suppVec B ≠ ∅ ∧
      Erdos921Proofs.LeSign A B ∧ lbl A = - lbl B :=
  Erdos921Proofs.octahedral_tucker_lemma hN lbl hnz hub hantip

end Erdos921
