/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Erdős Problem 921 (`JSP-000765`): Largest Odd Girth of `k`-Chromatic `n`-Vertex Graphs

*References:*
- [erdosproblems.com/921](https://www.erdosproblems.com/921)
- [Er69b] Erdős, P., *Problems and results in chromatic graph theory*. Proof Techniques in Graph
  Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27–35.
- [Ga63] Gallai, T., *Kritische Graphen. I*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1963),
  165–192.
- [KST84] Kierstead, H. A., Szemerédi, E. and Trotter, W. T., *On coloring graphs with locally
  small chromatic number*. Combinatorica 4 (1984), 183–185.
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
  sorry

end Erdos921
