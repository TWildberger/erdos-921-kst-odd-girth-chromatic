/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Kierstead–Szemerédi–Trotter (1984) Upper Bound on Odd Girth

Formalizes Lemma 2 and Theorem 1 (`c = 2` case) of H. A. Kierstead, E. Szemerédi, and
W. T. Trotter, *On coloring graphs with locally small chromatic number*, Combinatorica 4
(1984), 183–185:
1. Every closed walk of odd length `L` in a simple graph contains a simple odd cycle of
   length `l ≤ L`.
2. If `G` contains no odd cycle of length `≤ 4 * t * s + 1`, then every walk-ball of radius
   `2 * t * s` in `G` is `2`-colorable (by shortest-walk parity).
3. Extremal-cardinality `2`-colorable subset induction (KST Lemma 2): if every walk-ball of
   radius `2 * t * s` is `2`-colorable, `W` is not `(l + 1)`-colorable (`l ≤ t`), and `I ⊆ W`
   is independent, then `W \ I` contains a subset `Q` of size `≥ s ^ l` inside a walk-ball of
   radius `2 * l * s`.
4. Concludes the asymptotic upper bound of Erdős Problem #921 for all `k ≥ 4` with
   `c₂ = 8 * (k - 2) + 1`.
-/

@[expose] public section

namespace Erdos921Proofs

/-- Existence of an odd simple cycle of length `l` in `G` (definitionally matching membership
in `SimpleGraph.oddCycleLengths` in `Challenge.lean` and `Solution.lean`). -/
def HasOddCycleOfLength {α : Type*} (G : SimpleGraph α) (l : ℕ) : Prop :=
  (∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = l) ∧ Odd l

/-! ### Part 1: Closed Walk of Odd Length Contains a Simple Odd Cycle of Length `≤ L` -/

/-- `k`-th vertex along a walk `w : G.Walk u v` (defined structurally so every step reduces by `rfl`). -/
def walkVert {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α}, G.Walk u v → ℕ → α
  | u, _, .nil, _ => u
  | u, _, .cons _ _, 0 => u
  | _, _, .cons _ p, k + 1 => walkVert p k

@[simp] theorem walkVert_zero {α : Type*} {G : SimpleGraph α} {u v : α} (w : G.Walk u v) :
    walkVert w 0 = u := by
  cases w <;> rfl

theorem walkVert_length {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v), walkVert w w.length = v
  | _, _, .nil => rfl
  | _, _, .cons _ p => walkVert_length p

/-- Prefix of `k` steps of a walk `w`. -/
def walkTake {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) (k : ℕ), G.Walk u (walkVert w k)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h p, k + 1 => .cons h (walkTake p k)

/-- Suffix after dropping `k` steps of a walk `w`. -/
def walkDrop {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) (k : ℕ), G.Walk (walkVert w k) v
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, 0 => .cons h p
  | _, _, .cons _ p, k + 1 => walkDrop p k

theorem walkTake_length {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) {k : ℕ}, k ≤ w.length → (walkTake w k).length = k
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, k + 1, hk => by
    change (walkTake p k).length + 1 = k + 1
    rw [walkTake_length p (Nat.le_of_succ_le_succ hk)]

theorem walkDrop_length {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) {k : ℕ}, k ≤ w.length → (walkDrop w k).length = w.length - k
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => Nat.sub_zero _
  | _, _, .cons _ p, k + 1, hk => by
    change (walkDrop p k).length = (p.length + 1) - (k + 1)
    rw [walkDrop_length p (Nat.le_of_succ_le_succ hk)]
    omega

theorem walkDrop_walkVert {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) (i d : ℕ), walkVert (walkDrop w i) d = walkVert w (i + d)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h p, 0, d => by
    change walkVert (.cons h p) d = walkVert (.cons h p) (0 + d)
    rw [Nat.zero_add]
  | _, _, .cons h p, i + 1, d => by
    change walkVert (walkDrop p i) d = walkVert (.cons h p) ((i + 1) + d)
    rw [Nat.succ_add]
    exact walkDrop_walkVert p i d

theorem support_tail_eq_map_walkVert {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v),
      w.support.tail = (List.range w.length).map (fun k => walkVert w (k + 1))
  | _, _, .nil => rfl
  | _, _, .cons h p => by
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    change p.support = walkVert p 0 :: (List.range p.length).map (fun k => walkVert p (k + 1))
    rw [← support_tail_eq_map_walkVert p]
    cases p <;> rfl

theorem edges_eq_map_walkVert {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v),
      w.edges = (List.range w.length).map (fun k => s(walkVert w k, walkVert w (k + 1)))
  | _, _, .nil => rfl
  | u, _, .cons h p => by
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    change s(u, _) :: p.edges =
      s(u, walkVert p 0) :: (List.range p.length).map (fun k => s(walkVert p k, walkVert p (k + 1)))
    rw [walkVert_zero, ← edges_eq_map_walkVert p]

/-- Every closed walk of odd length `L` in a simple graph contains a simple odd cycle
of length `l ≤ L`. -/
theorem odd_closed_walk_has_short_odd_cycle {α : Type*} (G : SimpleGraph α) :
    ∀ {u : α} (w : G.Walk u u), Odd w.length →
      ∃ l : ℕ, HasOddCycleOfLength G l ∧ l ≤ w.length := by
  suffices hmain : ∀ L : ℕ, ∀ (u : α) (w : G.Walk u u), w.length = L → Odd L →
      ∃ l : ℕ, HasOddCycleOfLength G l ∧ l ≤ L by
    intro u w hodd
    exact hmain w.length u w rfl hodd
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u w hwL hodd
    by_cases hrep : ∃ i j : ℕ, i < j ∧ j ≤ L ∧ ¬ (i = 0 ∧ j = L) ∧ walkVert w i = walkVert w j
    · rcases hrep with ⟨i, j, hij, hjL, hnot_full, hveq⟩
      let L₁ := j - i
      let L₂ := i + (L - j)
      have hL1_lt : L₁ < L := by omega
      have hL2_lt : L₂ < L := by omega
      have hsum : L₁ + L₂ = L := by omega
      have h_drop_len : j - i ≤ (walkDrop w i).length := by
        rw [walkDrop_length w (by omega : i ≤ w.length)]
        omega
      have h_end1 : walkVert (walkDrop w i) (j - i) = walkVert w i := by
        rw [walkDrop_walkVert, show i + (j - i) = j by omega]
        exact hveq.symm
      let w₁ : G.Walk (walkVert w i) (walkVert w i) :=
        (walkTake (walkDrop w i) (j - i)).copy rfl h_end1
      have hw₁_len : w₁.length = L₁ := by
        simp only [w₁, SimpleGraph.Walk.length_copy]
        exact walkTake_length (walkDrop w i) h_drop_len
      let w₂ : G.Walk u u :=
        (walkTake w i).append ((walkDrop w j).copy hveq.symm rfl)
      have hw₂_len : w₂.length = L₂ := by
        simp only [w₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy]
        rw [walkTake_length w (by omega), walkDrop_length w (by omega), hwL]
      have hodd_or : Odd L₁ ∨ Odd L₂ := by
        by_contra hneither
        rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hneither
        have hev : Even L := hsum ▸ hneither.1.add hneither.2
        exact (Nat.not_even_iff_odd.mpr hodd) hev
      rcases hodd_or with hodd1 | hodd2
      · rcases ih L₁ hL1_lt (walkVert w i) w₁ hw₁_len hodd1 with ⟨l, hl, hle⟩
        exact ⟨l, hl, by omega⟩
      · rcases ih L₂ hL2_lt u w₂ hw₂_len hodd2 with ⟨l, hl, hle⟩
        exact ⟨l, hl, by omega⟩
    · -- No repeated interior vertex: `w` itself is a simple odd cycle!
      have hrep' : ∀ i j : ℕ, i < j → j ≤ L → ¬ (i = 0 ∧ j = L) → walkVert w i ≠ walkVert w j :=
        fun i j h1 h2 h3 h4 => hrep ⟨i, j, h1, h2, h3, h4⟩
      have hL_ge1 : 1 ≤ L := by
        rcases hodd with ⟨m, rfl⟩
        omega
      have hL_ne1 : L ≠ 1 := by
        intro h1
        subst h1
        cases w with
        | nil => simp at hwL
        | cons hadj p =>
          cases p with
          | nil => exact G.ne_of_adj hadj rfl
          | cons _ _ => simp at hwL
      have hL_ge3 : 3 ≤ L := by
        rcases hodd with ⟨m, hm⟩
        omega
      have hw_ne_nil : w ≠ .nil := by
        intro hnil
        rw [hnil] at hwL
        simp at hwL
        omega
      have h_tail_nodup : w.support.tail.Nodup := by
        rw [support_tail_eq_map_walkVert, hwL, List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hab
        rw [List.mem_range] at ha hb
        by_contra hne
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact hrep' (a + 1) (b + 1) (by omega) (by omega) (by omega) hab
        · exact hne rfl
        · exact hrep' (b + 1) (a + 1) (by omega) (by omega) (by omega) hab.symm
      have h_edges_lt : ∀ a b : ℕ, a < L → b < L → a < b →
          s(walkVert w a, walkVert w (a + 1)) ≠ s(walkVert w b, walkVert w (b + 1)) := by
        intro a b ha hb hlt hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hrep' a b hlt (by omega) (by omega) h1
        · by_cases hab1 : a + 1 < b
          · exact hrep' (a + 1) b hab1 (by omega) (by omega) h2
          · have heq : b = a + 1 := by omega
            subst heq
            by_cases ha2 : a + 2 = L ∧ a = 0
            · omega
            · exact hrep' a (a + 2) (by omega) (by omega) (by omega) h1
      have h_edges_nodup : w.edges.Nodup := by
        rw [edges_eq_map_walkVert, hwL, List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hab
        rw [List.mem_range] at ha hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd hab (h_edges_lt a b ha hb hlt)
        · rfl
        · exact absurd hab.symm (h_edges_lt b a hb ha hgt)
      have hcycle : w.IsCycle :=
        { edges_nodup := h_edges_nodup
          ne_nil := hw_ne_nil
          support_nodup := h_tail_nodup }
      exact ⟨L, ⟨⟨u, w, hcycle, hwL⟩, hodd⟩, le_refl L⟩

/-! ### Part 2: Walk-Balls and Local `2`-Colorability from Odd Girth -/

/-- `InBall G x₀ R y` holds iff there is a walk of length `≤ R` from `x₀` to `y` in `G`. -/
def InBall {V : Type*} (G : SimpleGraph V) (x₀ : V) (R : ℕ) (y : V) : Prop :=
  ∃ w : G.Walk x₀ y, w.length ≤ R

theorem inBall_mono {V : Type*} {G : SimpleGraph V} {x₀ y : V} {R₁ R₂ : ℕ}
    (h : InBall G x₀ R₁ y) (hle : R₁ ≤ R₂) : InBall G x₀ R₂ y := by
  rcases h with ⟨w, hw⟩
  exact ⟨w, le_trans hw hle⟩

theorem inBall_trans {V : Type*} {G : SimpleGraph V} {x y z : V} {R₁ R₂ : ℕ}
    (h₁ : InBall G x R₁ y) (h₂ : InBall G y R₂ z) : InBall G x (R₁ + R₂) z := by
  rcases h₁ with ⟨w₁, hw₁⟩
  rcases h₂ with ⟨w₂, hw₂⟩
  exact ⟨w₁.append w₂, by rw [SimpleGraph.Walk.length_append]; omega⟩

/-- Subset `S : Finset V` is properly `k`-colorable as an induced subgraph of `G`. -/
def IsSetColorable {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

theorem isSetColorable_empty {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    IsSetColorable G ∅ k :=
  ⟨fun _ => ⟨0, hk⟩, by simp⟩

theorem isSetColorable_mono {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Finset V} {k : ℕ}
    (hsub : S₁ ⊆ S₂) (hc : IsSetColorable G S₂ k) : IsSetColorable G S₁ k := by
  rcases hc with ⟨f, hf⟩
  exact ⟨f, fun u hu v hv => hf u (hsub hu) v (hsub hv)⟩

/-- If `G` contains no odd cycle of length `≤ 2 * R + 1`, then any `S : Finset V` whose vertices
all satisfy `InBall G x₀ R` is `2`-colorable (by shortest-walk length parity from `x₀`). -/
theorem isSetColorable_two_of_inBall {V : Type*} (G : SimpleGraph V) (x₀ : V) (R : ℕ)
    (h_no_odd : ∀ l : ℕ, HasOddCycleOfLength G l → 2 * R + 1 < l)
    (S : Finset V) (hS : ∀ y ∈ S, InBall G x₀ R y) :
    IsSetColorable G S 2 := by
  classical
  let distFrom (y : V) : ℕ :=
    if h : ∃ d : ℕ, InBall G x₀ d y then Nat.find h else 0
  refine ⟨fun y => ⟨distFrom y % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  intro u hu v hv hadj heq
  have hmod : distFrom u % 2 = distFrom v % 2 := Fin.mk.inj heq
  have hu_ex : ∃ d : ℕ, InBall G x₀ d u := ⟨R, hS u hu⟩
  have hv_ex : ∃ d : ℕ, InBall G x₀ d v := ⟨R, hS v hv⟩
  have hu_le : distFrom u ≤ R := by
    simp only [distFrom, hu_ex, ↓reduceDIte]
    exact Nat.find_min' hu_ex (hS u hu)
  have hv_le : distFrom v ≤ R := by
    simp only [distFrom, hv_ex, ↓reduceDIte]
    exact Nat.find_min' hv_ex (hS v hv)
  have hu_ball : InBall G x₀ (distFrom u) u := by
    simp only [distFrom, hu_ex, ↓reduceDIte]
    exact Nat.find_spec hu_ex
  have hv_ball : InBall G x₀ (distFrom v) v := by
    simp only [distFrom, hv_ex, ↓reduceDIte]
    exact Nat.find_spec hv_ex
  rcases hu_ball with ⟨wu, hwu⟩
  rcases hv_ball with ⟨wv, hwv⟩
  have hwu_eq : wu.length = distFrom u := by
    apply le_antisymm hwu
    simp only [distFrom, hu_ex, ↓reduceDIte]
    exact Nat.find_min' hu_ex ⟨wu, le_refl _⟩
  have hwv_eq : wv.length = distFrom v := by
    apply le_antisymm hwv
    simp only [distFrom, hv_ex, ↓reduceDIte]
    exact Nat.find_min' hv_ex ⟨wv, le_refl _⟩
  let wClosed : G.Walk x₀ x₀ := wu.append ((SimpleGraph.Walk.cons hadj .nil).append wv.reverse)
  have hwClosed_len : wClosed.length = distFrom u + 1 + distFrom v := by
    simp only [wClosed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_reverse, hwu_eq, hwv_eq]
    omega
  have hodd_len : Odd wClosed.length := by
    rw [hwClosed_len, Nat.odd_iff]
    omega
  rcases odd_closed_walk_has_short_odd_cycle G wClosed hodd_len with ⟨l, hl_odd, hl_le⟩
  have hgt := h_no_odd l hl_odd
  omega

/-! ### Part 3: Kierstead–Szemerédi–Trotter (1984), Lemma 2 (p. 184) -/

/-- Predicate that `I : Finset V` is an independent set in `G`. -/
def IsIndepFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Reachability within `d` walk-steps in `G` from a finset `P₀`. -/
def ReachSet {V : Type*} (G : SimpleGraph V) (P₀ : Finset V) (d : ℕ) (x : V) : Prop :=
  ∃ z ∈ P₀, InBall G z d x

theorem reachSet_zero_iff {V : Type*} (G : SimpleGraph V) (P₀ : Finset V) (x : V) :
    ReachSet G P₀ 0 x ↔ x ∈ P₀ := by
  constructor
  · rintro ⟨z, hz, w, hw⟩
    have h0 : w.length = 0 := by omega
    cases w with
    | nil => exact hz
    | cons _ _ => simp at h0
  · intro hx
    exact ⟨x, hx, .nil, le_refl 0⟩

theorem reachSet_mono {V : Type*} {G : SimpleGraph V} {P₀ : Finset V} {d₁ d₂ : ℕ} {x : V}
    (h : ReachSet G P₀ d₁ x) (hle : d₁ ≤ d₂) : ReachSet G P₀ d₂ x := by
  rcases h with ⟨z, hz, hball⟩
  exact ⟨z, hz, inBall_mono hball hle⟩

theorem reachSet_step {V : Type*} {G : SimpleGraph V} {P₀ : Finset V} {d : ℕ} {u v : V}
    (hu : ReachSet G P₀ d u) (hadj : G.Adj u v) : ReachSet G P₀ (d + 1) v := by
  rcases hu with ⟨z, hz, w, hw⟩
  exact ⟨z, hz, w.append (.cons hadj .nil), by simp; omega⟩

/-- **Kierstead–Szemerédi–Trotter (1984), Lemma 2 (`c = 2`):**
Assume every subset contained in a walk-ball of radius `2 * t * s` in `G` is `2`-colorable (`s ≥ 1`).
Then for every `l ≤ t`, every `W : Finset V` that is NOT `(l + 1)`-colorable, and every independent
set `I ⊆ W`, there exist `Q : Finset V` and `x₀ : V` such that `Q ⊆ W \ I`, `s ^ l ≤ Q.card`, and
every vertex in `Q` lies within walk-distance `2 * l * s` of `x₀`. -/
theorem kst_lemma_two {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {t s : ℕ} (hs : 1 ≤ s)
    (h_local : ∀ (x₀ : V) (S : Finset V), (∀ y ∈ S, InBall G x₀ (2 * t * s) y) →
      IsSetColorable G S 2) :
    ∀ (l : ℕ), l ≤ t →
      ∀ (W I : Finset V), I ⊆ W → IsIndepFinset G I → ¬ IsSetColorable G W (l + 1) →
        ∃ (Q : Finset V) (x₀ : V),
          Q ⊆ W \ I ∧ s ^ l ≤ Q.card ∧ ∀ y ∈ Q, InBall G x₀ (2 * l * s) y := by
  classical
  intro l
  induction l with
  | zero =>
    intro _ W I _ hInd hNot1
    -- `W` is not `1`-colorable, so there exist `u, v ∈ W` with `G.Adj u v`!
    have hex_edge : ∃ u ∈ W, ∃ v ∈ W, G.Adj u v := by
      by_contra hno
      apply hNot1
      refine ⟨fun _ => ⟨0, by omega⟩, fun u hu v hv hadj => ?_⟩
      exact absurd hadj (fun h => hno ⟨u, hu, v, hv, h⟩)
    rcases hex_edge with ⟨u, huW, v, hvW, hadj⟩
    by_cases huI : u ∈ I
    · have hvI : v ∉ I := fun h => hInd u huI v h hadj
      refine ⟨{v}, v, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx; subst hx
        exact Finset.mem_sdiff.mpr ⟨hvW, hvI⟩
      · simp
      · intro y hy
        rw [Finset.mem_singleton] at hy; subst hy
        exact ⟨.nil, by simp⟩
    · refine ⟨{u}, u, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx; subst hx
        exact Finset.mem_sdiff.mpr ⟨huW, huI⟩
      · simp
      · intro y hy
        rw [Finset.mem_singleton] at hy; subst hy
        exact ⟨.nil, by simp⟩
  | succ m ih =>
    intro hmt W I hIW hInd hNotCol
    -- Step 1: Pick `H ⊆ W` `2`-colorable of MAXIMUM cardinality!
    let Fam : Finset (Finset V) := W.powerset.filter (fun S => IsSetColorable G S 2)
    have hFam_ne : Fam.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset W, isSetColorable_empty G 2 (by omega)⟩⟩
    rcases Finset.exists_max_image Fam Finset.card hFam_ne with ⟨H, hH_mem, hH_max⟩
    have hHW : H ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hH_mem).1
    have hH_col2 : IsSetColorable G H 2 := (Finset.mem_filter.mp hH_mem).2
    -- Step 2: Partition `H = J₀ ∪ J₁` into two disjoint independent sets
    rcases hH_col2 with ⟨fH, hfH⟩
    let J₀ : Finset V := H.filter (fun x => fH x = 0)
    let J₁ : Finset V := H.filter (fun x => fH x = 1)
    have hJ₀_ind : IsIndepFinset G J₀ := by
      intro u hu v hv hadj
      simp only [J₀, Finset.mem_filter] at hu hv
      exact hfH u hu.1 v hv.1 hadj (hu.2.trans hv.2.symm)
    have hJ₁_ind : IsIndepFinset G J₁ := by
      intro u hu v hv hadj
      simp only [J₁, Finset.mem_filter] at hu hv
      exact hfH u hu.1 v hv.1 hadj (hu.2.trans hv.2.symm)
    have hH_union : J₀ ∪ J₁ = H := by
      ext x
      simp only [J₀, J₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have := (fH x).isLt
        rcases fH x with ⟨val, hlt⟩
        interval_cases val
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
    have hJ₀J₁_disj : Disjoint J₀ J₁ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [J₀, J₁, Finset.mem_filter] at hx0 hx1
      have := hx0.2.symm.trans hx1.2
      simp at this
    -- Step 3: `W' := W \ J₀` contains `J₁`, satisfies `W' \ J₁ = W \ H`, and is NOT `(m + 1)`-colorable!
    let W' : Finset V := W \ J₀
    have hJ₁_sub_W' : J₁ ⊆ W' := by
      intro x hx1
      refine Finset.mem_sdiff.mpr ⟨hHW (Finset.mem_of_mem_filter x hx1), ?_⟩
      exact Finset.disjoint_right.mp hJ₀J₁_disj hx1
    have hW'_sdiff : W' \ J₁ = W \ H := by
      ext x
      simp only [W', ← hH_union, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hW'_notCol : ¬ IsSetColorable G W' (m + 1) := by
      intro ⟨g, hg⟩
      apply hNotCol
      -- Combine `g` on `W'` (`0 .. m`) with new color `m + 1` on `J₀`!
      refine ⟨fun x => if x ∈ J₀ then ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ else (g x).castSucc, ?_⟩
      intro u hu v hv hadj
      by_cases hu0 : u ∈ J₀
      · by_cases hv0 : v ∈ J₀
        · exact absurd hadj (hJ₀_ind u hu0 v hv0)
        · simp only [hu0, hv0, ↓reduceIte, ne_eq, Fin.ext_iff, Fin.val_castSucc]
          have := (g v).isLt
          omega
      · by_cases hv0 : v ∈ J₀
        · simp only [hu0, hv0, ↓reduceIte, ne_eq, Fin.ext_iff, Fin.val_castSucc]
          have := (g u).isLt
          omega
        · simp only [hu0, hv0, ↓reduceIte, ne_eq, Fin.castSucc_inj]
          exact hg u (Finset.mem_sdiff.mpr ⟨hu, hu0⟩) v (Finset.mem_sdiff.mpr ⟨hv, hv0⟩) hadj
    -- Step 4: Apply IH at `m` to `(W', J₁)`!
    rcases ih (by omega) W' J₁ hJ₁_sub_W' hJ₁_ind hW'_notCol with ⟨P₀, x₀, hP₀_sub, hP₀_card, hP₀_ball⟩
    rw [hW'_sdiff] at hP₀_sub
    have hP₀_W : P₀ ⊆ W := fun x hx => (Finset.mem_sdiff.mp (hP₀_sub hx)).1
    have hDisj_HP₀ : Disjoint H P₀ := by
      rw [Finset.disjoint_right]
      intro x hxP
      exact (Finset.mem_sdiff.mp (hP₀_sub hxP)).2
    -- Step 5: Distance shells `P j ⊆ H` from `P₀` (`j ≥ 1`)
    let P (j : ℕ) : Finset V :=
      H.filter (fun x => ReachSet G P₀ j x ∧ ¬ ReachSet G P₀ (j - 1) x)
    have hH_not_reach0 : ∀ x ∈ H, ¬ ReachSet G P₀ 0 x := by
      intro x hxH hr0
      rw [reachSet_zero_iff] at hr0
      exact Finset.disjoint_left.mp hDisj_HP₀ hxH hr0
    have hP_disj : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → Disjoint (P j₁) (P j₂) := by
      intro j₁ j₂ _ hlt
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [P, Finset.mem_filter] at hx1 hx2
      exact hx2.2.2 (reachSet_mono hx1.2.1 (by omega))
    -- Step 6: Claim: for every `1 ≤ j ≤ 2 * s - 1`, `s ^ m ≤ ((P j ∪ P (j + 1)) \ I).card`!
    have hClaim : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * s - 1 →
        s ^ m ≤ ((P j ∪ P (j + 1)) \ I).card := by
      intro j hj1 hjs
      let R_del : Finset V := (P j ∪ P (j + 1)) \ I
      have hR_sub_H : R_del ⊆ H := by
        intro x hx
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      let H' : Finset V := (H \ R_del) ∪ P₀
      have hH'_sub_W : H' ⊆ W := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact hHW (Finset.mem_sdiff.mp h1).1
        · exact hP₀_W h2
      -- Prove `IsSetColorable G H' 2` by splitting `H' ⊆ H₀ ∪ H₁` with ZERO edges between `H₀` and `H₁`!
      let H₀ : Finset V := P₀ ∪ (P j ∩ I) ∪ H.filter (fun x => ReachSet G P₀ (j - 1) x)
      let H₁ : Finset V := (P (j + 1) ∩ I) ∪ H.filter (fun x => ¬ ReachSet G P₀ (j + 1) x)
      have hH₀_reach : ∀ y ∈ H₀, ReachSet G P₀ j y := by
        intro y hy
        simp only [H₀, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hy
        rcases hy with (hyP₀ | ⟨hyPj, _⟩) | ⟨_, hyr⟩
        · exact reachSet_mono ((reachSet_zero_iff G P₀ y).mpr hyP₀) (by omega)
        · exact (Finset.mem_filter.mp hyPj).2.1
        · exact reachSet_mono hyr (by omega)
      have hH₀_ball : ∀ y ∈ H₀, InBall G x₀ (2 * t * s) y := by
        intro y hy
        rcases hH₀_reach y hy with ⟨z, hzP₀, hzy⟩
        have h1 := inBall_trans (hP₀_ball z hzP₀) hzy
        apply inBall_mono h1
        have hle1 : 2 * m * s + j ≤ 2 * (m + 1) * s := by
          have : 2 * (m + 1) * s = 2 * m * s + 2 * s := by ring
          omega
        have hle2 : 2 * (m + 1) * s ≤ 2 * t * s :=
          Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hmt)
        omega
      have hH₀_col2 : IsSetColorable G H₀ 2 := h_local x₀ H₀ hH₀_ball
      have hH₁_sub_H : H₁ ⊆ H := by
        intro y hy
        simp only [H₁, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hy
        rcases hy with ⟨hyP, _⟩ | ⟨hyH, _⟩
        · exact (Finset.mem_filter.mp hyP).1
        · exact hyH
      have hH₁_col2 : IsSetColorable G H₁ 2 :=
        isSetColorable_mono hH₁_sub_H (Finset.mem_filter.mp hH_mem).2
      have hH'_cover : H' ⊆ H₀ ∪ H₁ := by
        intro x hx
        simp only [H', Finset.mem_union, Finset.mem_sdiff] at hx
        rcases hx with ⟨hxH, hx_notR⟩ | hxP₀
        · by_cases hr_jm1 : ReachSet G P₀ (j - 1) x
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hxH, hr_jm1⟩))
          · by_cases hr_j : ReachSet G P₀ j x
            · have hxPj : x ∈ P j := Finset.mem_filter.mpr ⟨hxH, hr_j, hr_jm1⟩
              have hxI : x ∈ I := by
                by_contra hnotI
                exact hx_notR (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxPj, hnotI⟩)
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxPj, hxI⟩)))
            · by_cases hr_jp1 : ReachSet G P₀ (j + 1) x
              · have hxPjp1 : x ∈ P (j + 1) := Finset.mem_filter.mpr ⟨hxH, hr_jp1, hr_j⟩
                have hxI : x ∈ I := by
                  by_contra hnotI
                  exact hx_notR (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxPjp1, hnotI⟩)
                exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨hxPjp1, hxI⟩))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hxH, hr_jp1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hxP₀))
      have hNoEdge_01 : ∀ u ∈ H₀, ∀ v ∈ H₁, ¬ G.Adj u v := by
        intro u hu v hv hadj
        have hv_rjp1 : ReachSet G P₀ (j + 1) v := reachSet_step (hH₀_reach u hu) hadj
        simp only [H₁, P, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hv
        rcases hv with ⟨⟨_, _, hv_not_j⟩, hvI⟩ | ⟨_, hv_not_jp1⟩
        · simp only [H₀, P, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hu
          rcases hu with (huP₀ | ⟨_, huI⟩) | ⟨_, hu_jm1⟩
          · have hu_jm1 : ReachSet G P₀ (j - 1) u :=
              reachSet_mono ((reachSet_zero_iff G P₀ u).mpr huP₀) (by omega)
            have hv_j : ReachSet G P₀ j v := by
              have hstep := reachSet_step hu_jm1 hadj
              rwa [show j - 1 + 1 = j by omega] at hstep
            exact hv_not_j hv_j
          · exact hInd u huI v hvI hadj
          · have hv_j : ReachSet G P₀ j v := by
              have hstep := reachSet_step hu_jm1 hadj
              rwa [show j - 1 + 1 = j by omega] at hstep
            exact hv_not_j hv_j
        · exact hv_not_jp1 hv_rjp1
      have hH'_col2 : IsSetColorable G H' 2 := by
        rcases hH₀_col2 with ⟨f₀, hf₀⟩
        rcases hH₁_col2 with ⟨f₁, hf₁⟩
        refine ⟨fun x => if x ∈ H₀ then f₀ x else f₁ x, ?_⟩
        intro u hu v hv hadj
        have hu01 := hH'_cover hu
        have hv01 := hH'_cover hv
        by_cases hu0 : u ∈ H₀
        · by_cases hv0 : v ∈ H₀
          · simp only [hu0, hv0, ↓reduceIte]
            exact hf₀ u hu0 v hv0 hadj
          · have hv1 : v ∈ H₁ := by
              rcases Finset.mem_union.mp hv01 with h | h
              · exact absurd h hv0
              · exact h
            exact absurd hadj (hNoEdge_01 u hu0 v hv1)
        · have hu1 : u ∈ H₁ := by
            rcases Finset.mem_union.mp hu01 with h | h
            · exact absurd h hu0
            · exact h
          by_cases hv0 : v ∈ H₀
          · exact absurd hadj.symm (hNoEdge_01 v hv0 u hu1)
          · have hv1 : v ∈ H₁ := by
              rcases Finset.mem_union.mp hv01 with h | h
              · exact absurd h hv0
              · exact h
            simp only [hu0, hv0, ↓reduceIte]
            exact hf₁ u hu1 v hv1 hadj
      -- Compare `H'.card ≤ H.card` by maximality of `H` in `Fam`!
      have hH'_mem : H' ∈ Fam :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH'_sub_W, hH'_col2⟩
      have hcard_le : H'.card ≤ H.card := hH_max H' hH'_mem
      have hDisj_sdiff_P₀ : Disjoint (H \ R_del) P₀ :=
        Disjoint.mono_left Finset.sdiff_subset hDisj_HP₀
      have hH'_card_eq : H'.card = H.card - R_del.card + P₀.card := by
        rw [Finset.card_union_of_disjoint hDisj_sdiff_P₀, Finset.card_sdiff_of_subset hR_sub_H]
      have hR_le_H : R_del.card ≤ H.card := Finset.card_le_card hR_sub_H
      change s ^ m ≤ R_del.card
      omega
    -- Step 7: Union the `s` disjoint slabs `(P (2r + 1) ∪ P (2r + 2)) \ I` for `r = 0, ..., s - 1`!
    let slab (r : ℕ) : Finset V := (P (2 * r + 1) ∪ P (2 * r + 2)) \ I
    have hslab_disj_lt : ∀ r₁ r₂ : ℕ, r₁ < r₂ → Disjoint (slab r₁) (slab r₂) := by
      intro r₁ r₂ hlt
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hu1 := (Finset.mem_sdiff.mp hx1).1
      have hu2 := (Finset.mem_sdiff.mp hx2).1
      rcases Finset.mem_union.mp hu1 with ha | ha <;>
        rcases Finset.mem_union.mp hu2 with hb | hb
      · exact Finset.disjoint_left.mp (hP_disj _ _ (by omega) (by omega)) ha hb
      · exact Finset.disjoint_left.mp (hP_disj _ _ (by omega) (by omega)) ha hb
      · exact Finset.disjoint_left.mp (hP_disj _ _ (by omega) (by omega)) ha hb
      · exact Finset.disjoint_left.mp (hP_disj _ _ (by omega) (by omega)) ha hb
    let Q : Finset V := (Finset.range s).biUnion slab
    refine ⟨Q, x₀, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨r, _, hyr⟩
      have hy_sdiff := Finset.mem_sdiff.mp hyr
      have hyH : y ∈ H := by
        rcases Finset.mem_union.mp hy_sdiff.1 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      exact Finset.mem_sdiff.mpr ⟨hHW hyH, hy_sdiff.2⟩
    · have hQ_card : Q.card = ∑ r ∈ Finset.range s, (slab r).card := by
        apply Finset.card_biUnion
        intro r₁ _ r₂ _ hne
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · exact hslab_disj_lt r₁ r₂ hlt
        · exact absurd rfl hne
        · exact (hslab_disj_lt r₂ r₁ hgt).symm
      rw [hQ_card]
      have hsum_ge : ∑ r ∈ Finset.range s, s ^ m ≤ ∑ r ∈ Finset.range s, (slab r).card := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_range] at hr
        exact hClaim (2 * r + 1) (by omega) (by omega)
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_ge
      have hpow : s ^ (m + 1) = s * s ^ m := by ring
      omega
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨r, hr, hyr⟩
      rw [Finset.mem_range] at hr
      have hy_reach : ReachSet G P₀ (2 * s) y := by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hyr).1 with h1 | h2
        · exact reachSet_mono (Finset.mem_filter.mp h1).2.1 (by omega)
        · exact reachSet_mono (Finset.mem_filter.mp h2).2.1 (by omega)
      rcases hy_reach with ⟨z, hzP₀, hzy⟩
      have h1 := inBall_trans (hP₀_ball z hzP₀) hzy
      apply inBall_mono h1
      have : 2 * m * s + 2 * s = 2 * (m + 1) * s := by ring
      omega

/-! ### Part 4: Corollary — Explicit Finite-`n` and Asymptotic Upper Bound for Erdős #921 -/

theorem chromaticNumber_eq_implies_not_setColorable_univ {n k : ℕ}
    (G : SimpleGraph (Fin n)) (hchi : G.chromaticNumber = (k : ℕ∞)) (hk : 1 ≤ k) :
    ¬ IsSetColorable G Finset.univ (k - 1) := by
  intro ⟨f, hf⟩
  have hcol : G.Colorable (k - 1) :=
    ⟨SimpleGraph.Coloring.mk f (fun {u v} hadj => hf u (Finset.mem_univ u) v (Finset.mem_univ v) hadj)⟩
  have hle : G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
  rw [hchi, Nat.cast_le] at hle
  omega

/-- Finite-`n` KST odd-cycle upper bound: for any `k ≥ 4`, `n ≥ 1`, `s ≥ 1` with `n ≤ s ^ (k - 2)`,
every `k`-chromatic graph on `Fin n` contains an odd simple cycle of length
`l ≤ 4 * (k - 2) * s + 1`. -/
theorem kst_finite_odd_cycle_upper {k n s : ℕ} (hk : 4 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hns : n ≤ s ^ (k - 2)) (G : SimpleGraph (Fin n)) (hchi : G.chromaticNumber = (k : ℕ∞)) :
    ∃ l : ℕ, HasOddCycleOfLength G l ∧ l ≤ 4 * (k - 2) * s + 1 := by
  by_contra hno
  have hno' : ∀ l : ℕ, HasOddCycleOfLength G l → 4 * (k - 2) * s + 1 < l :=
    fun l hl => not_le.mp fun hle => hno ⟨l, hl, hle⟩
  let t := k - 2
  have ht : 2 ≤ t := by omega
  have h_local : ∀ (x₀ : Fin n) (S : Finset (Fin n)),
      (∀ y ∈ S, InBall G x₀ (2 * t * s) y) → IsSetColorable G S 2 := by
    intro x₀ S hS
    apply isSetColorable_two_of_inBall G x₀ (2 * t * s) _ S hS
    intro l hl
    have := hno' l hl
    have heq : 2 * (2 * t * s) + 1 = 4 * (k - 2) * s + 1 := by dsimp [t]; ring
    omega
  let v₀ : Fin n := ⟨0, hn⟩
  have hInd₀ : IsIndepFinset G {v₀} := by
    intro u hu v hv hadj
    rw [Finset.mem_singleton] at hu hv
    subst hu; subst hv
    exact G.ne_of_adj hadj rfl
  have hNotCol : ¬ IsSetColorable G Finset.univ (t + 1) := by
    have hteq : t + 1 = k - 1 := by omega
    rw [hteq]
    exact chromaticNumber_eq_implies_not_setColorable_univ G hchi (by omega)
  rcases kst_lemma_two G hs h_local t (le_refl t) Finset.univ {v₀} (Finset.subset_univ _)
      hInd₀ hNotCol with ⟨Q, _, hQ_sub, hQ_card, _⟩
  have hcard_sdiff : (Finset.univ \ {v₀} : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, Finset.card_singleton]
  have hQ_le : Q.card ≤ n - 1 := by
    rw [← hcard_sdiff]
    exact Finset.card_le_card hQ_sub
  dsimp [t] at hQ_card
  omega

/-- Asymptotic KST upper bound half of `Erdos921.erdos_921`: for every `k ≥ 4`, choosing
`c₂ = 8 * ((k : ℝ) - 2) + 1 > 0`, for all `n ≥ 1` and every `G : SimpleGraph (Fin n)` with
`G.chromaticNumber = k`, there exists an odd cycle length `l` with
`(l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2))`. -/
theorem kst_asymptotic_upper_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        ∀ G : SimpleGraph (Fin n), G.chromaticNumber = (k : ℕ∞) →
          ∃ l : ℕ, HasOddCycleOfLength G l ∧
            (l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)) := by
  let t : ℕ := k - 2
  have ht_ge : 2 ≤ t := by omega
  have ht_pos_real : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hkt_eq : (k : ℝ) - 2 = (t : ℝ) := by
    have : k = t + 2 := by omega
    rw [this]; push_cast; ring
  refine ⟨8 * (t : ℝ) + 1, by positivity, ?_⟩
  intro n hn G hchi
  let r : ℝ := (n : ℝ) ^ (1 / (t : ℝ))
  have hn_ge1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow hn_ge1_real (by positivity)
  let s : ℕ := Nat.ceil r
  have hs_ge1 : 1 ≤ s := Nat.ceil_pos.mpr (by linarith)
  have hrs : r ≤ (s : ℝ) := Nat.le_ceil r
  have hs_lt : (s : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs_le_2r : (s : ℝ) ≤ 2 * r := by linarith
  -- Show `n ≤ s ^ t` via `(n : ℝ) = r ^ t ≤ (s : ℝ) ^ t`!
  have hr_pow : r ^ t = (n : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hmul : (1 / (t : ℝ)) * (t : ℝ) = 1 := one_div_mul_cancel (ne_of_gt ht_pos_real)
    rw [hmul, Real.rpow_one]
  have hns_real : (n : ℝ) ≤ ((s ^ t : ℕ) : ℝ) := by
    push_cast
    rw [← hr_pow]
    exact pow_le_pow_left₀ (by linarith) hrs t
  have hns : n ≤ s ^ t := by exact_mod_cast hns_real
  rcases kst_finite_odd_cycle_upper hk hn hs_ge1 hns G hchi with ⟨l, hl_odd, hl_le⟩
  refine ⟨l, hl_odd, ?_⟩
  rw [hkt_eq]
  have hl_real : (l : ℝ) ≤ 4 * (t : ℝ) * (s : ℝ) + 1 := by
    have : (l : ℝ) ≤ ((4 * t * s + 1 : ℕ) : ℝ) := by exact_mod_cast hl_le
    simpa [mul_assoc] using this
  calc (l : ℝ)
      ≤ 4 * (t : ℝ) * (s : ℝ) + 1 := hl_real
    _ ≤ 4 * (t : ℝ) * (2 * r) + 1 * r := by
        have h1 : 4 * (t : ℝ) * (s : ℝ) ≤ 4 * (t : ℝ) * (2 * r) :=
          mul_le_mul_of_nonneg_left hs_le_2r (by positivity)
        linarith
    _ = (8 * (t : ℝ) + 1) * r := by ring

end Erdos921Proofs
