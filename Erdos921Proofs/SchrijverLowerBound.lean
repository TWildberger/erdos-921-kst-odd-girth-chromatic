/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Erdos921Proofs.TuckerLemma
public import Erdos921Proofs.KSTUpperBound

/-!
# Schrijver Stable-Kneser Lower Bound on Odd Girth of `k`-Chromatic Graphs

Constructs `k`-chromatic graphs on `Fin n` (`k ≥ 4`, `d = k - 2 ≥ 2`) with all odd cycle lengths
exceeding `c₁ * n ^ (1 / (k - 2))` (`c₁ = 1 / (2 * (k - 2))`), proving the lower-bound half of
Erdős Problem #921 via padded Schrijver stable-Kneser graphs `SG(2m + d, m)`:
1. Vertex count bound `|V(SG(2m + d, m))| ≤ 2 * (m + d) ^ d` via gap-compression injections on
   cyclically `2`-stable `m`-subsets.
2. Odd closed walk double-counting lower bound `2 * m + d ≤ d * l` for every odd cycle length `l`.
3. Explicit `(d + 2)`-coloring of `SG(2m + d, m)` (`χ ≤ k`).
4. Combinatorial proof that `SG(2m + d, m)` is not `(d + 1)`-colorable (`χ ≥ k`), following
   F. Meunier's reduction to the combinatorial Octahedral Tucker's Lemma (`TuckerLemma.lean`).
5. Isolated-vertex padding from `SG(2m + d, m)` to `Fin n` preserving `chromaticNumber = k` and
   all cycle lengths.
-/

@[expose] public section

namespace Erdos921Proofs

/-! ### Part 1: Binomial Upper Bound `Nat.choose A B ≤ A ^ B` and `StrictMono` Helpers -/

theorem mul_succ_choose_eq :
    ∀ (A B : ℕ), (B + 1) * Nat.choose (A + 1) (B + 1) = (A + 1) * Nat.choose A B
  | 0, 0 => by simp
  | 0, _ + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]
    simp
  | A + 1, 0 => by simp
  | A + 1, B + 1 => by
    have ih1 := mul_succ_choose_eq A B
    have ih2 := mul_succ_choose_eq A (B + 1)
    rw [Nat.choose_succ_succ (A + 1) (B + 1), Nat.mul_add, ih2]
    have hpas : Nat.choose (A + 1) (B + 1) = Nat.choose A B + Nat.choose A (B + 1) :=
      Nat.choose_succ_succ A B
    calc (B + 2) * Nat.choose (A + 1) (B + 1) + (A + 1) * Nat.choose A (B + 1)
        = (B + 1) * Nat.choose (A + 1) (B + 1) + Nat.choose (A + 1) (B + 1) +
            (A + 1) * Nat.choose A (B + 1) := by ring
      _ = (A + 1) * Nat.choose A B + (Nat.choose A B + Nat.choose A (B + 1)) +
            (A + 1) * Nat.choose A (B + 1) := by rw [ih1, hpas]
      _ = (A + 2) * (Nat.choose A B + Nat.choose A (B + 1)) := by ring
      _ = (A + 2) * Nat.choose (A + 1) (B + 1) := by rw [← hpas]

theorem choose_le_pow : ∀ (A B : ℕ), Nat.choose A B ≤ A ^ B
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | A + 1, 0 => by simp
  | A + 1, B + 1 => by
    have ih := choose_le_pow A B
    have h1 : 1 * Nat.choose (A + 1) (B + 1) ≤ (B + 1) * Nat.choose (A + 1) (B + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul, mul_succ_choose_eq A B] at h1
    have h2 : (A + 1) * Nat.choose A B ≤ (A + 1) * (A ^ B) :=
      Nat.mul_le_mul_left _ ih
    have h3 : (A + 1) * (A ^ B) ≤ (A + 1) * ((A + 1) ^ B) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ A) B)
    have h4 : (A + 1) * ((A + 1) ^ B) = (A + 1) ^ (B + 1) := by ring
    omega

theorem choose_add_symm :
    ∀ (s : ℕ) {a b : ℕ}, a + b = s → Nat.choose s a = Nat.choose s b
  | 0, a, b, hab => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | s + 1, 0, b, hab => by
    have hb : b = s + 1 := by omega
    subst hb; simp
  | s + 1, a + 1, 0, hab => by
    have ha : a + 1 = s + 1 := by omega
    rw [ha]; simp
  | s + 1, a + 1, b + 1, hab => by
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
    have h1 := choose_add_symm s (show a + (b + 1) = s by omega)
    have h2 := choose_add_symm s (show (a + 1) + b = s by omega)
    change s.choose a + s.choose (a + 1) = s.choose b + s.choose (b + 1)
    rw [h1, h2, Nat.add_comm]

theorem fin_strictMono_of_lt_succ {p : ℕ} {f : Fin p → ℕ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < p) → f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) :
    StrictMono f := by
  have hadd : ∀ (a d : ℕ) (had : a + (d + 1) < p),
      f ⟨a, by omega⟩ < f ⟨a + (d + 1), had⟩ := by
    intro a d
    induction d with
    | zero =>
      intro had
      exact hstep a had
    | succ d' ih =>
      intro had
      have had' : a + (d' + 1) < p := by omega
      exact lt_trans (ih had') (hstep (a + (d' + 1)) had)
  intro i j hij
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  let d := j.val - i.val - 1
  have hjeq : i.val + (d + 1) = j.val := by omega
  have had : i.val + (d + 1) < p := by rw [hjeq]; exact j.isLt
  have hlt := hadd i.val d had
  have hi_eq : (⟨i.val, by omega⟩ : Fin p) = i := Fin.ext rfl
  have hj_eq : (⟨i.val + (d + 1), had⟩ : Fin p) = j := Fin.ext hjeq
  rwa [hi_eq, hj_eq] at hlt

theorem strictMono_add_le {K : ℕ} {f : Fin K → ℕ} (hf : StrictMono f)
    {i j : Fin K} (hij : i ≤ j) : f i + (j.val - i.val) ≤ f j := by
  have hstep : ∀ d : ℕ, (hd : i.val + d < K) → f i + d ≤ f ⟨i.val + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd
      have hd' : i.val + d' < K := by omega
      have h1 := ih hd'
      have h2 : f ⟨i.val + d', hd'⟩ < f ⟨i.val + (d' + 1), hd⟩ :=
        hf (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hle_val : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
  have hj_lt : i.val + (j.val - i.val) < K := by
    have := j.isLt; omega
  have h1 := hstep (j.val - i.val) hj_lt
  have heq : (⟨i.val + (j.val - i.val), hj_lt⟩ : Fin K) = j := by
    ext; simp; omega
  rwa [heq] at h1

theorem strictMono_eq_of_image_eq {p M : ℕ} {f₁ f₂ : Fin p → Fin M}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (him : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  have hrank : ∀ (f : Fin p → Fin M), StrictMono f → ∀ r : Fin p,
      ((Finset.univ.image f).filter (fun y => y < f r)).card = r.val := by
    intro f hf r
    have hset : (Finset.univ.image f).filter (fun y => y < f r) =
        (Finset.univ.filter (fun i : Fin p => i < r)).image f := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hlt⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        exact not_le_of_gt hlt (hf.monotone (not_lt.mp hge))
      · rintro ⟨i, hlt, rfl⟩
        exact ⟨⟨i, rfl⟩, hf hlt⟩
    rw [hset, Finset.card_image_of_injective _ hf.injective, card_fin_lt]
  funext r
  have hmem : f₁ r ∈ Finset.univ.image f₂ := by
    rw [← him]
    exact Finset.mem_image_of_mem f₁ (Finset.mem_univ r)
  rcases Finset.mem_image.mp hmem with ⟨s, _, hfs⟩
  have hr1 := hrank f₁ hf₁ r
  have hr2 := hrank f₂ hf₂ s
  rw [him, ← hfs] at hr1
  have hrs : r = s := Fin.ext (hr1.symm.trans hr2)
  exact hfs.symm.trans (congrArg f₂ hrs.symm)

theorem image_orderEmbOfFin_eq {α : Type*} [LinearOrder α] (S : Finset α) {k : ℕ}
    (hk : S.card = k) :
    Finset.univ.image (S.orderEmbOfFin hk) = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact Finset.orderEmbOfFin_mem S hk r
  · rw [hk, Finset.card_image_of_injective _ (S.orderEmbOfFin hk).injective, Finset.card_fin]

/-! ### Part 2: Schrijver Graph `SG(N, m)` and Vertex Cardinality Bound `≤ 2 * (m + d) ^ d` -/

/-- Cyclically `2`-stable `m`-element subset of `Fin N` (`N ≥ 4`): cardinality `m`, and any two
elements `x < y` in `S` have gap `2 ≤ y - x ≤ N - 2` (forbidding consecutive elements and `{0, N-1}`). -/
def IsSchrijverSet (N m : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card = m ∧
  ∀ x ∈ S, ∀ y ∈ S, x.val < y.val → 2 ≤ y.val - x.val ∧ y.val - x.val ≤ N - 2

instance instDecidableIsSchrijverSet (N m : ℕ) (S : Finset (Fin N)) :
    Decidable (IsSchrijverSet N m S) := by
  unfold IsSchrijverSet
  infer_instance

/-- Vertex type of the Schrijver stable-Kneser graph `SG(N, m)`. -/
abbrev SchrijverVert (N m : ℕ) : Type := {S : Finset (Fin N) // IsSchrijverSet N m S}

/-- The Schrijver graph `SG(N, m)` (`m ≥ 1`): two cyclically `2`-stable `m`-subsets are adjacent
iff they are disjoint. -/
def schrijverGraph (N m : ℕ) (hm : 1 ≤ m) : SimpleGraph (SchrijverVert N m) where
  Adj S T := Disjoint S.val T.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun S h => by
    have hdisj : S.val = ∅ := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_self] at h
      exact h
    have hc := S.property.1
    rw [hdisj, Finset.card_empty] at hc
    omega⟩

/-- Explicit witness showing `SchrijverVert (2 * m + d) m` is nonempty for `m ≥ 1`, `d ≥ 2`:
`{0, 2, 4, ..., 2 * (m - 1)}`. -/
theorem schrijverVert_nonempty {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    Nonempty (SchrijverVert (2 * m + d) m) := by
  let N := 2 * m + d
  let emb : Fin m ↪ Fin N :=
    ⟨fun r => ⟨2 * r.val, by have := r.isLt; omega⟩,
     fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let S₀ : Finset (Fin N) := Finset.univ.map emb
  refine ⟨⟨S₀, ?_, ?_⟩⟩
  · simp [S₀]
  · intro x hx y hy hxy
    simp only [S₀, Finset.mem_map, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨r₁, rfl⟩
    rcases hy with ⟨r₂, rfl⟩
    change 2 * r₁.val < 2 * r₂.val at hxy
    change 2 ≤ 2 * r₂.val - 2 * r₁.val ∧ 2 * r₂.val - 2 * r₁.val ≤ 2 * m + d - 2
    have := r₁.isLt
    have := r₂.isLt
    omega

/-- Upper bound on the number of vertices of `SG(2m + d, m)`:
`|V(SG(2m + d, m))| ≤ 2 * (m + d) ^ d` for all `d ≥ 2`, `m ≥ 2`. -/
theorem card_schrijverVert_le {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    Fintype.card (SchrijverVert (2 * m + d) m) ≤ 2 * (m + d) ^ d := by
  let N := 2 * m + d
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let U_no : Finset (SchrijverVert N m) := Finset.univ.filter (fun S => lastIdx ∉ S.val)
  let U_yes : Finset (SchrijverVert N m) := Finset.univ.filter (fun S => lastIdx ∈ S.val)
  have hunion : (Finset.univ : Finset (SchrijverVert N m)) = U_no ∪ U_yes := by
    ext S
    simp only [U_no, U_yes, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact (Classical.em (lastIdx ∈ S.val)).symm
  have hdisj : Disjoint U_no U_yes := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [U_no, U_yes, Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  have hcard_split : Fintype.card (SchrijverVert N m) = U_no.card + U_yes.card := by
    change (Finset.univ : Finset (SchrijverVert N m)).card = U_no.card + U_yes.card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Case A: `lastIdx ∉ S.val` (`U_no.card ≤ (m + d) ^ d`)
  have hUno_le : U_no.card ≤ (m + d) ^ d := by
    have he_gap : ∀ (S : SchrijverVert N m),
        ∀ k : ℕ, (hk : k + 1 < m) →
          (S.val.orderEmbOfFin S.property.1 ⟨k, by omega⟩).val + 2 ≤
            (S.val.orderEmbOfFin S.property.1 ⟨k + 1, hk⟩).val := by
      intro S k hk
      let e := S.val.orderEmbOfFin S.property.1
      have hlt : (e ⟨k, by omega⟩).val < (e ⟨k + 1, hk⟩).val :=
        Fin.lt_def.mp (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
      have h1 := (S.property.2 _ (Finset.orderEmbOfFin_mem S.val S.property.1 _)
        _ (Finset.orderEmbOfFin_mem S.val S.property.1 _) hlt).1
      omega
    have he_ge : ∀ (S : SchrijverVert N m) (r : Fin m),
        2 * r.val ≤ (S.val.orderEmbOfFin S.property.1 r).val := by
      intro S ⟨rv, hrv⟩
      induction rv with
      | zero => simp
      | succ k ih =>
        have hk : k < m := by omega
        have h1 := ih hk
        have h2 := he_gap S k hrv
        simp only at h1 h2 ⊢
        omega
    have he_mono_nat : ∀ (S : SchrijverVert N m),
        StrictMono (fun r : Fin m => (S.val.orderEmbOfFin S.property.1 r).val - r.val) := by
      intro S
      apply fin_strictMono_of_lt_succ
      intro k hk
      have h1 := he_ge S ⟨k, by omega⟩
      have h2 := he_gap S k hk
      simp only at h1 ⊢
      omega
    have he_ub : ∀ S ∈ U_no, ∀ r : Fin m,
        (S.val.orderEmbOfFin S.property.1 r).val - r.val < m + d := by
      intro S hS r
      simp only [U_no, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let e := S.val.orderEmbOfFin S.property.1
      let rtop : Fin m := ⟨m - 1, by omega⟩
      have hr_le : r ≤ rtop := by
        rw [Fin.le_iff_val_le_val]
        simp only [rtop]
        have := r.isLt
        omega
      have hmono_le : (e r).val - r.val ≤ (e rtop).val - rtop.val :=
        (he_mono_nat S).monotone hr_le
      have hmem_top : e rtop ∈ S.val := Finset.orderEmbOfFin_mem S.val S.property.1 rtop
      have hne_last : e rtop ≠ lastIdx := fun heq => hS (heq ▸ hmem_top)
      have hlt_N : (e rtop).val < N := (e rtop).isLt
      have hne_val : (e rtop).val ≠ N - 1 := fun h => hne_last (Fin.ext h)
      simp only [rtop, N, e] at hmono_le hlt_N hne_val ⊢
      omega
    let mapA : ∀ S ∈ U_no, Finset (Fin (m + d)) := fun S hS =>
      Finset.univ.image (fun r : Fin m =>
        (⟨(S.val.orderEmbOfFin S.property.1 r).val - r.val, he_ub S hS r⟩ : Fin (m + d)))
    let mapAFun : SchrijverVert N m → Finset (Fin (m + d)) :=
      fun S => if hS : S ∈ U_no then mapA S hS else ∅
    have hA_le_powerset : U_no.card ≤
        (Finset.powersetCard m (Finset.univ : Finset (Fin (m + d)))).card := by
      have hbij : U_no.card = (U_no.image mapAFun).card := by
        apply Finset.card_bij (fun S _ => mapAFun S)
        · intro S hS; exact Finset.mem_image_of_mem mapAFun hS
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [mapAFun, hS₁, hS₂, ↓reduceDIte] at heq
          let f₁ : Fin m → Fin (m + d) := fun r =>
            ⟨(S₁.val.orderEmbOfFin S₁.property.1 r).val - r.val, he_ub S₁ hS₁ r⟩
          let f₂ : Fin m → Fin (m + d) := fun r =>
            ⟨(S₂.val.orderEmbOfFin S₂.property.1 r).val - r.val, he_ub S₂ hS₂ r⟩
          have hsm₁ : StrictMono f₁ := fun r₁ r₂ hr => Fin.lt_def.mpr (he_mono_nat S₁ hr)
          have hsm₂ : StrictMono f₂ := fun r₁ r₂ hr => Fin.lt_def.mpr (he_mono_nat S₂ hr)
          have hfeq : f₁ = f₂ := strictMono_eq_of_image_eq hsm₁ hsm₂ heq
          have he_eq : ∀ r : Fin m,
              S₁.val.orderEmbOfFin S₁.property.1 r = S₂.val.orderEmbOfFin S₂.property.1 r := by
            intro r
            have hv := congrArg Fin.val (congrFun hfeq r)
            dsimp only [f₁, f₂] at hv
            have hg1 := he_ge S₁ r
            have hg2 := he_ge S₂ r
            exact Fin.ext (by omega)
          apply Subtype.ext
          rw [← image_orderEmbOfFin_eq S₁.val S₁.property.1,
              ← image_orderEmbOfFin_eq S₂.val S₂.property.1]
          congr 1; funext r; exact he_eq r
        · intro T hT
          rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          exact ⟨S, hS, rfl⟩
      rw [hbij]
      apply Finset.card_le_card
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      simp only [mapAFun, hS, ↓reduceDIte, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hsm : StrictMono (fun r : Fin m =>
          (⟨(S.val.orderEmbOfFin S.property.1 r).val - r.val, he_ub S hS r⟩ : Fin (m + d))) :=
        fun r₁ r₂ hr => Fin.lt_def.mpr (he_mono_nat S hr)
      rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
    rw [Finset.card_powersetCard, Finset.card_fin,
        choose_add_symm (m + d) (rfl : m + d = m + d)] at hA_le_powerset
    exact le_trans hA_le_powerset (choose_le_pow (m + d) d)
  -- Case B: `lastIdx ∈ S.val` (`U_yes.card ≤ (m + d) ^ d`)
  have hUyes_le : U_yes.card ≤ (m + d) ^ d := by
    let p := m - 1
    have hp_pos : 1 ≤ p := by omega
    have hS'_card : ∀ S ∈ U_yes, (S.val.erase lastIdx).card = p := by
      intro S hS
      simp only [U_yes, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.card_erase_of_mem hS, S.property.1]
    have hS'_bounds : ∀ S ∈ U_yes, ∀ x ∈ S.val.erase lastIdx,
        1 ≤ x.val ∧ x.val ≤ N - 3 := by
      intro S hS x hx
      simp only [U_yes, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hx_ne : x ≠ lastIdx := (Finset.mem_erase.mp hx).1
      have hx_mem : x ∈ S.val := (Finset.mem_erase.mp hx).2
      have hx_lt_N : x.val < N := x.isLt
      have hx_ne_val : x.val ≠ N - 1 := fun h => hx_ne (Fin.ext h)
      have hx_lt_last : x.val < lastIdx.val := by
        dsimp only [lastIdx]; omega
      have hgap := S.property.2 x hx_mem lastIdx hS hx_lt_last
      dsimp only [lastIdx] at hgap
      omega
    have he'_gap : ∀ (S : SchrijverVert N m) (hS : S ∈ U_yes),
        ∀ k : ℕ, (hk : k + 1 < p) →
          ((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) ⟨k, by omega⟩).val + 2 ≤
            ((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) ⟨k + 1, hk⟩).val := by
      intro S hS k hk
      let S' := S.val.erase lastIdx
      let e' := S'.orderEmbOfFin (hS'_card S hS)
      have hlt : (e' ⟨k, by omega⟩).val < (e' ⟨k + 1, hk⟩).val :=
        Fin.lt_def.mp (e'.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
      have hm1 : e' ⟨k, by omega⟩ ∈ S.val :=
        Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem S' (hS'_card S hS) _)
      have hm2 : e' ⟨k + 1, hk⟩ ∈ S.val :=
        Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem S' (hS'_card S hS) _)
      have h1 := (S.property.2 _ hm1 _ hm2 hlt).1
      dsimp only [S', e'] at hlt h1
      omega
    have he'_ge : ∀ (S : SchrijverVert N m) (hS : S ∈ U_yes) (r : Fin p),
        1 + 2 * r.val ≤ ((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) r).val := by
      intro S hS ⟨rv, hrv⟩
      induction rv with
      | zero =>
        have hmem := Finset.orderEmbOfFin_mem (S.val.erase lastIdx) (hS'_card S hS) ⟨0, hrv⟩
        have hb := (hS'_bounds S hS _ hmem).1
        omega
      | succ k ih =>
        have hk : k < p := by omega
        have h1 := ih hk
        have h2 := he'_gap S hS k hrv
        simp only at h1 h2 ⊢
        omega
    have he'_mono_nat : ∀ (S : SchrijverVert N m) (hS : S ∈ U_yes),
        StrictMono (fun r : Fin p =>
          ((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) r).val - 1 - r.val) := by
      intro S hS
      apply fin_strictMono_of_lt_succ
      intro k hk
      have h1 := he'_ge S hS ⟨k, by omega⟩
      have h2 := he'_gap S hS k hk
      simp only at h1 ⊢
      omega
    have he'_ub : ∀ (S : SchrijverVert N m) (hS : S ∈ U_yes) (r : Fin p),
        ((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) r).val - 1 - r.val < p + d := by
      intro S hS r
      let S' := S.val.erase lastIdx
      let e' := S'.orderEmbOfFin (hS'_card S hS)
      let rtop : Fin p := ⟨p - 1, by omega⟩
      have hr_le : r ≤ rtop := by
        rw [Fin.le_iff_val_le_val]; simp only [rtop]; have := r.isLt; omega
      have hmono_le : (e' r).val - 1 - r.val ≤ (e' rtop).val - 1 - rtop.val :=
        (he'_mono_nat S hS).monotone hr_le
      have hmem_top := Finset.orderEmbOfFin_mem S' (hS'_card S hS) rtop
      have hub_top := (hS'_bounds S hS _ hmem_top).2
      simp only [S', e', rtop, p, N] at hmono_le hub_top ⊢
      omega
    let mapB : ∀ S ∈ U_yes, Finset (Fin (p + d)) := fun S hS =>
      Finset.univ.image (fun r : Fin p =>
        (⟨((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) r).val - 1 - r.val,
          he'_ub S hS r⟩ : Fin (p + d)))
    let mapBFun : SchrijverVert N m → Finset (Fin (p + d)) :=
      fun S => if hS : S ∈ U_yes then mapB S hS else ∅
    have hB_le_powerset : U_yes.card ≤
        (Finset.powersetCard p (Finset.univ : Finset (Fin (p + d)))).card := by
      have hbij : U_yes.card = (U_yes.image mapBFun).card := by
        apply Finset.card_bij (fun S _ => mapBFun S)
        · intro S hS; exact Finset.mem_image_of_mem mapBFun hS
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [mapBFun, hS₁, hS₂, ↓reduceDIte] at heq
          let f₁ : Fin p → Fin (p + d) := fun r =>
            ⟨((S₁.val.erase lastIdx).orderEmbOfFin (hS'_card S₁ hS₁) r).val - 1 - r.val,
              he'_ub S₁ hS₁ r⟩
          let f₂ : Fin p → Fin (p + d) := fun r =>
            ⟨((S₂.val.erase lastIdx).orderEmbOfFin (hS'_card S₂ hS₂) r).val - 1 - r.val,
              he'_ub S₂ hS₂ r⟩
          have hsm₁ : StrictMono f₁ := fun r₁ r₂ hr => Fin.lt_def.mpr (he'_mono_nat S₁ hS₁ hr)
          have hsm₂ : StrictMono f₂ := fun r₁ r₂ hr => Fin.lt_def.mpr (he'_mono_nat S₂ hS₂ hr)
          have hfeq : f₁ = f₂ := strictMono_eq_of_image_eq hsm₁ hsm₂ heq
          have he_eq : ∀ r : Fin p,
              (S₁.val.erase lastIdx).orderEmbOfFin (hS'_card S₁ hS₁) r =
                (S₂.val.erase lastIdx).orderEmbOfFin (hS'_card S₂ hS₂) r := by
            intro r
            have hv := congrArg Fin.val (congrFun hfeq r)
            dsimp only [f₁, f₂] at hv
            have hg1 := he'_ge S₁ hS₁ r
            have hg2 := he'_ge S₂ hS₂ r
            exact Fin.ext (by omega)
          have herase_eq : S₁.val.erase lastIdx = S₂.val.erase lastIdx := by
            rw [← image_orderEmbOfFin_eq (S₁.val.erase lastIdx) (hS'_card S₁ hS₁),
                ← image_orderEmbOfFin_eq (S₂.val.erase lastIdx) (hS'_card S₂ hS₂)]
            congr 1; funext r; exact he_eq r
          have hmem1 : lastIdx ∈ S₁.val := (Finset.mem_filter.mp hS₁).2
          have hmem2 : lastIdx ∈ S₂.val := (Finset.mem_filter.mp hS₂).2
          apply Subtype.ext
          rw [← Finset.insert_erase hmem1, ← Finset.insert_erase hmem2, herase_eq]
        · intro T hT
          rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          exact ⟨S, hS, rfl⟩
      rw [hbij]
      apply Finset.card_le_card
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      simp only [mapBFun, hS, ↓reduceDIte, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hsm : StrictMono (fun r : Fin p =>
          (⟨((S.val.erase lastIdx).orderEmbOfFin (hS'_card S hS) r).val - 1 - r.val,
            he'_ub S hS r⟩ : Fin (p + d))) :=
        fun r₁ r₂ hr => Fin.lt_def.mpr (he'_mono_nat S hS hr)
      rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
    rw [Finset.card_powersetCard, Finset.card_fin,
        choose_add_symm (p + d) (rfl : p + d = p + d)] at hB_le_powerset
    have hpow_le : (p + d) ^ d ≤ (m + d) ^ d :=
      Nat.pow_le_pow_left (by dsimp [p]; omega) d
    exact le_trans hB_le_powerset (le_trans (choose_le_pow (p + d) d) hpow_le)
  rw [hcard_split]
  omega

/-! ### Part 3: Odd Closed Walk Double-Counting Bound `2 * m + d ≤ d * l` in `SG(2m + d, m)` -/

theorem walk_adj_walkVert {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) {k : ℕ}, k < w.length → G.Adj (walkVert w k) (walkVert w (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons hadj p, 0, _ => by
    dsimp only [walkVert]
    rw [walkVert_zero p]
    exact hadj
  | _, _, .cons _ p, k + 1, hk => by
    simp only [SimpleGraph.Walk.length_cons] at hk
    exact walk_adj_walkVert p (by omega)

/-- Every closed walk of odd length `l` in `SG(2m + d, m)` satisfies `2 * m + d ≤ d * l`. -/
theorem schrijver_odd_closed_walk_lower {d m l : ℕ} (hm : 1 ≤ m)
    {a : SchrijverVert (2 * m + d) m}
    (w : (schrijverGraph (2 * m + d) m hm).Walk a a)
    (hlen : w.length = l) (hodd : Odd l) :
    2 * m + d ≤ d * l := by
  let N := 2 * m + d
  rcases hodd with ⟨q, hq⟩
  have hl_pos : 1 ≤ l := by omega
  let nextIdx (i : Fin l) : Fin l := ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩
  let prevIdx (j : Fin l) : Fin l := ⟨(j.val + l - 1) % l, Nat.mod_lt _ (by omega)⟩
  have hnext_inj : Function.Injective nextIdx := by
    intro i₁ i₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [nextIdx] at hv
    have h1 := i₁.isLt
    have h2 := i₂.isLt
    by_cases hi1 : i₁.val + 1 < l
    · rw [Nat.mod_eq_of_lt hi1] at hv
      by_cases hi2 : i₂.val + 1 < l
      · rw [Nat.mod_eq_of_lt hi2] at hv
        exact Fin.ext (by omega)
      · have hi2_eq : i₂.val + 1 = l := by omega
        rw [hi2_eq, Nat.mod_self] at hv
        omega
    · have hi1_eq : i₁.val + 1 = l := by omega
      rw [hi1_eq, Nat.mod_self] at hv
      by_cases hi2 : i₂.val + 1 < l
      · rw [Nat.mod_eq_of_lt hi2] at hv
        omega
      · exact Fin.ext (by omega)
  have hnext_prev : ∀ j : Fin l, nextIdx (prevIdx j) = j := by
    intro j
    have hj := j.isLt
    apply Fin.ext
    dsimp only [nextIdx, prevIdx]
    by_cases hj0 : j.val = 0
    · rw [hj0]
      have h1 : (0 + l - 1) % l = l - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show l - 1 + 1 = l by omega, Nat.mod_self]
    · have h1 : (j.val + l - 1) = (j.val - 1) + l := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < l),
          show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
  have hwalk_next : ∀ i : Fin l, walkVert w (nextIdx i).val = walkVert w (i.val + 1) := by
    intro i
    have hi := i.isLt
    by_cases hlt : i.val + 1 < l
    · dsimp only [nextIdx]
      rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = l := by omega
      dsimp only [nextIdx]
      rw [heq, Nat.mod_self, walkVert_zero w, ← hlen, walkVert_length w]
  have hdisj_step : ∀ i : Fin l,
      Disjoint (walkVert w i.val).val (walkVert w (nextIdx i).val).val := by
    intro i
    rw [hwalk_next i]
    exact walk_adj_walkVert w (by rw [hlen]; exact i.isLt)
  -- For each `x : Fin N`, `J x := {i : Fin l | x ∈ (walkVert w i).val}` has `2 * (J x).card ≤ 2 * q`!
  let J (x : Fin N) : Finset (Fin l) :=
    Finset.univ.filter (fun i : Fin l => x ∈ (walkVert w i.val).val)
  have hJ_bound : ∀ x : Fin N, 2 * (J x).card ≤ 2 * q := by
    intro x
    have hpair_le : ∀ i : Fin l,
        (if i ∈ J x then (1 : ℕ) else 0) + (if nextIdx i ∈ J x then 1 else 0) ≤ 1 := by
      intro i
      by_cases h1 : i ∈ J x
      · have h2 : nextIdx i ∉ J x := by
          intro hmem
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hmem
          exact Finset.disjoint_left.mp (hdisj_step i) h1 hmem
        simp [h1, h2]
      · by_cases h2 : nextIdx i ∈ J x <;> simp [h1, h2]
    have hsum_le :
        (∑ i : Fin l, ((if i ∈ J x then (1 : ℕ) else 0) + (if nextIdx i ∈ J x then 1 else 0))) ≤
          ∑ _i : Fin l, 1 :=
      Finset.sum_le_sum (fun i _ => hpair_le i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_one] at hsum_le
    have hs1 : (∑ i : Fin l, if i ∈ J x then (1 : ℕ) else 0) = (J x).card := by
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hs2 : (∑ i : Fin l, if nextIdx i ∈ J x then (1 : ℕ) else 0) = (J x).card := by
      have hbij : (∑ i : Fin l, if nextIdx i ∈ J x then (1 : ℕ) else 0) =
          ∑ j : Fin l, if j ∈ J x then (1 : ℕ) else 0 := by
        apply Finset.sum_bij (fun i _ => nextIdx i)
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact hnext_inj h
        · intro j _; exact ⟨prevIdx j, Finset.mem_univ _, hnext_prev j⟩
        · intro i _; rfl
      rw [hbij, hs1]
    rw [hs1, hs2] at hsum_le
    omega
  -- Double-count `(i : Fin l, x : Fin N)` with `x ∈ (walkVert w i).val`!
  have hdouble : l * m = ∑ x : Fin N, (J x).card := by
    have hL : l * m = ∑ i : Fin l, ((walkVert w i.val).val).card := by
      have hcongr : (∑ i : Fin l, ((walkVert w i.val).val).card) = ∑ _i : Fin l, m := by
        apply Finset.sum_congr rfl
        intro i _
        exact (walkVert w i.val).property.1
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hL]
    have hcard_as_sum : ∀ S : Finset (Fin N),
        S.card = ∑ x : Fin N, (if x ∈ S then (1 : ℕ) else 0) := by
      intro S
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    trans (∑ i : Fin l, ∑ x : Fin N, (if x ∈ (walkVert w i.val).val then (1 : ℕ) else 0))
    · apply Finset.sum_congr rfl
      intro i _
      exact hcard_as_sum _
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_filter]
  have hmul2 : 2 * (l * m) ≤ N * (2 * q) := by
    calc 2 * (l * m)
        = (∑ x : Fin N, (J x).card) + (∑ x : Fin N, (J x).card) := by rw [hdouble, Nat.two_mul]
      _ = ∑ x : Fin N, 2 * (J x).card := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          rw [Nat.two_mul]
      _ ≤ ∑ _x : Fin N, (2 * q) := Finset.sum_le_sum (fun x _ => hJ_bound x)
      _ = N * (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Since `l = 2 * q + 1` and `N = 2 * m + d`:
  -- `2 * (2 * q + 1) * m ≤ (2 * m + d) * (2 * q) ⟹ 2 * m ≤ 2 * q * d ⟹ 2 * m + d ≤ d * (2 * q + 1)`!
  dsimp only [N] at hmul2
  rw [hq] at hmul2 ⊢
  nlinarith

/-! ### Part 4: Explicit `(d + 2)`-Coloring of `SG(2m + d, m)` (`χ ≤ d + 2`) -/

theorem schrijverGraph_colorable {d m : ℕ} (hm : 1 ≤ m) :
    (schrijverGraph (2 * m + d) m hm).Colorable (d + 2) := by
  let N := 2 * m + d
  have hSne : ∀ S : SchrijverVert N m, S.val.Nonempty := by
    intro S
    apply Finset.card_pos.mp
    rw [S.property.1]
    omega
  let colFun (S : SchrijverVert N m) : Fin (d + 2) :=
    let μ := (S.val.min' (hSne S)).val
    if h : μ ≤ d then ⟨μ, by omega⟩ else ⟨d + 1, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk colFun ?_⟩
  intro S T hadj heq
  dsimp only [schrijverGraph] at hadj
  let xS := S.val.min' (hSne S)
  let xT := T.val.min' (hSne T)
  have hxS_mem : xS ∈ S.val := Finset.min'_mem S.val (hSne S)
  have hxT_mem : xT ∈ T.val := Finset.min'_mem T.val (hSne T)
  dsimp only [colFun] at heq
  by_cases hS : xS.val ≤ d
  · by_cases hT : xT.val ≤ d
    · dsimp only [xS, xT] at hS hT
      simp only [hS, hT, ↓reduceDIte, Fin.mk.injEq] at heq
      have hx_eq : xS = xT := Fin.ext heq
      rw [hx_eq] at hxS_mem
      exact Finset.disjoint_left.mp hadj hxS_mem hxT_mem
    · dsimp only [xS, xT] at hS hT
      simp only [hS, hT, ↓reduceDIte, Fin.mk.injEq] at heq
      omega
  · by_cases hT : xT.val ≤ d
    · dsimp only [xS, xT] at hS hT
      simp only [hS, hT, ↓reduceDIte, Fin.mk.injEq] at heq
      omega
    · -- Both `S.val` and `T.val` lie in `{i : Fin N | d + 1 ≤ i.val}`, which has card `2 * m - 1`!
      let U_hi : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => d + 1 ≤ i.val)
      have hsub_S : S.val ⊆ U_hi := by
        intro y hy
        simp only [U_hi, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmin_le : xS.val ≤ y.val := Fin.le_iff_val_le_val.mp (Finset.min'_le S.val y hy)
        omega
      have hsub_T : T.val ⊆ U_hi := by
        intro y hy
        simp only [U_hi, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmin_le : xT.val ≤ y.val := Fin.le_iff_val_le_val.mp (Finset.min'_le T.val y hy)
        omega
      have hU_hi_card : U_hi.card = 2 * m - 1 := by
        let U_lo : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < d + 1)
        have hun : (Finset.univ : Finset (Fin N)) = U_lo ∪ U_hi := by
          ext i
          simp only [U_lo, U_hi, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff]
          omega
        have hdj : Disjoint U_lo U_hi := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [U_lo, U_hi, Finset.mem_filter] at h1 h2
          omega
        have htot : (Finset.univ : Finset (Fin N)).card = U_lo.card + U_hi.card := by
          rw [hun, Finset.card_union_of_disjoint hdj]
        rw [Finset.card_fin, card_filter_lt (by dsimp [N]; omega : d + 1 ≤ N)] at htot
        dsimp only [N] at htot
        omega
      have hunion_sub : S.val ∪ T.val ⊆ U_hi := Finset.union_subset hsub_S hsub_T
      have hcard_le := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hadj, S.property.1, T.property.1, hU_hi_card] at hcard_le
      omega

/-! ### Part 5: Greedy Alternating Subsequence Scan `altFrom` and Meunier's Reduction (`χ ≥ d + 2`) -/

theorem list_get_mem {α : Type*} : ∀ (L : List α) (i : Fin L.length), L.get i ∈ L
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => List.mem_cons_self
  | a :: rest, ⟨k + 1, hk⟩ =>
    List.mem_cons_of_mem a (list_get_mem rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

theorem pairwise_get_of_lt {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α), List.Pairwise R L →
      ∀ (i j : Fin L.length), i.val < j.val → R (L.get i) (L.get j)
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, _, ⟨0, _⟩, hij => by simp at hij
  | _ :: rest, hpw, ⟨0, _⟩, ⟨k + 1, hk⟩, _ => by
    rw [List.pairwise_cons] at hpw
    exact hpw.1 _ (list_get_mem rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
  | _ :: rest, hpw, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij => by
    rw [List.pairwise_cons] at hpw
    exact pairwise_get_of_lt rest hpw.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (by simp at hij; omega)

theorem mem_of_mem_filter_list {α : Type*} (p : α → Bool) :
    ∀ {L : List α} {x : α}, x ∈ L.filter p → x ∈ L
  | [], _, hx => hx
  | a :: rest, x, hx => by
    dsimp only [List.filter] at hx
    cases hp : p a
    · rw [hp] at hx
      dsimp only at hx
      exact List.mem_cons_of_mem a (mem_of_mem_filter_list p hx)
    · rw [hp] at hx
      dsimp only at hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (mem_of_mem_filter_list p hrest)

theorem pairwise_filter_list {α : Type*} {R : α → α → Prop} (p : α → Bool) :
    ∀ {L : List α}, List.Pairwise R L → List.Pairwise R (L.filter p)
  | [], _ => List.Pairwise.nil
  | a :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    dsimp only [List.filter]
    cases p a
    · exact pairwise_filter_list p hpw.2
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => hpw.1 x (mem_of_mem_filter_list p hx), pairwise_filter_list p hpw.2⟩

theorem pairwise_lt_map_succ :
    ∀ {n : ℕ} {L : List (Fin n)},
      List.Pairwise (· < ·) L → List.Pairwise (· < ·) (L.map Fin.succ)
  | _, [], _ => List.Pairwise.nil
  | _, a :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    dsimp only [List.map]
    rw [List.pairwise_cons]
    refine ⟨?_, pairwise_lt_map_succ hpw.2⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp (hpw.1 b hb)))

/-- Canonical strictly increasing list of all elements of `Fin N`. -/
def sortedFinList : ∀ (N : ℕ), List (Fin N)
  | 0 => []
  | n + 1 => (0 : Fin (n + 1)) :: (sortedFinList n).map Fin.succ

theorem mem_sortedFinList : ∀ {N : ℕ} (i : Fin N), i ∈ sortedFinList N
  | 0, i => Fin.elim0 i
  | _ + 1, i => by
    cases i using Fin.cases with
    | zero => exact List.mem_cons_self
    | succ j =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_sortedFinList j, rfl⟩)

theorem pairwise_lt_sortedFinList : ∀ (N : ℕ), List.Pairwise (· < ·) (sortedFinList N)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    dsimp only [sortedFinList]
    rw [List.pairwise_cons]
    refine ⟨?_, pairwise_lt_map_succ (pairwise_lt_sortedFinList n)⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact Fin.lt_def.mpr (Nat.succ_pos j.val)

theorem sublist_filter_of_imp {α : Type*} :
    ∀ (L : List α) (p q : α → Bool),
      (∀ x ∈ L, p x = true → q x = true) → List.Sublist (L.filter p) (L.filter q)
  | [], _, _, _ => List.Sublist.slnil
  | a :: rest, p, q, hpq => by
    have hrest : List.Sublist (rest.filter p) (rest.filter q) :=
      sublist_filter_of_imp rest p q (fun x hx => hpq x (List.mem_cons_of_mem a hx))
    dsimp only [List.filter]
    cases hp : p a
    · cases hq : q a
      · exact hrest
      · exact List.Sublist.cons a hrest
    · have hq : q a = true := hpq a List.mem_cons_self hp
      rw [hq]
      exact List.Sublist.cons_cons a hrest

/-- Sorted list of nonzero coordinates of `X : SignVec N`. -/
def nzList {N : ℕ} (X : SignVec N) : List (Fin N) :=
  (sortedFinList N).filter (fun i => decide (X i ≠ .zero))

theorem mem_nzList {N : ℕ} (X : SignVec N) (i : Fin N) :
    i ∈ nzList X ↔ X i ≠ .zero := by
  simp [nzList, mem_sortedFinList i]

theorem nzList_ne_nil_of_suppVec_ne_empty {N : ℕ} {X : SignVec N} (h : suppVec X ≠ ∅) :
    nzList X ≠ [] := by
  rcases Finset.nonempty_iff_ne_empty.mpr h with ⟨i, hi⟩
  intro hnil
  have hmem : i ∈ nzList X := (mem_nzList X i).mpr ((mem_suppVec X i).mp hi)
  rw [hnil] at hmem
  cases hmem

theorem nzList_negVec {N : ℕ} (X : SignVec N) :
    nzList (negVec X) = nzList X := by
  dsimp only [nzList]
  congr 1
  funext i
  simp [negVec]

theorem pairwise_lt_nzList {N : ℕ} (X : SignVec N) :
    List.Pairwise (· < ·) (nzList X) :=
  pairwise_filter_list _ (pairwise_lt_sortedFinList N)

theorem nzList_sublist_of_leSign {N : ℕ} {A B : SignVec N} (hAB : LeSign A B) :
    List.Sublist (nzList A) (nzList B) := by
  apply sublist_filter_of_imp
  intro i _ hi
  rw [decide_eq_true_iff] at hi ⊢
  rw [← hAB i hi]
  exact hi

/-- Right-to-left greedy alternating subsequence scan keeping the head element invariant. -/
def altFrom {N : ℕ} (X : SignVec N) : List (Fin N) → List (Fin N)
  | [] => []
  | i :: rest =>
    match altFrom X rest with
    | [] => [i]
    | j :: tail => if X i = X j then i :: tail else i :: j :: tail

theorem altFrom_cons_exists {N : ℕ} (X : SignVec N) (i : Fin N) (rest : List (Fin N)) :
    ∃ tail : List (Fin N), altFrom X (i :: rest) = i :: tail := by
  dsimp only [altFrom]
  cases altFrom X rest with
  | nil => exact ⟨[], rfl⟩
  | cons j tail =>
    by_cases h : X i = X j
    · simp only [h, ↓reduceIte]; exact ⟨tail, rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨j :: tail, rfl⟩

theorem altFrom_subset {N : ℕ} (X : SignVec N) :
    ∀ (L : List (Fin N)) {x : Fin N}, x ∈ altFrom X L → x ∈ L
  | [], _, hx => hx
  | i :: rest, x, hx => by
    dsimp only [altFrom] at hx
    cases hres : altFrom X rest with
    | nil =>
      rw [hres] at hx
      rcases List.mem_singleton.mp hx with rfl
      exact List.mem_cons_self
    | cons j tail =>
      rw [hres] at hx
      by_cases h : X i = X j
      · simp only [h, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem i (altFrom_subset X rest (by rw [hres]; exact List.mem_cons_of_mem j hxt))
      · simp only [h, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxjt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem i (altFrom_subset X rest (by rw [hres]; exact List.mem_cons.mpr hxjt))

theorem altFrom_pairwise_lt {N : ℕ} (X : SignVec N) :
    ∀ {L : List (Fin N)}, List.Pairwise (· < ·) L → List.Pairwise (· < ·) (altFrom X L)
  | [], _ => List.Pairwise.nil
  | i :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hi_lt, hpw_rest⟩
    have ih := altFrom_pairwise_lt X hpw_rest
    dsimp only [altFrom]
    cases hres : altFrom X rest with
    | nil => simp
    | cons j tail =>
      rw [hres] at ih
      have hpw_tail : List.Pairwise (· < ·) tail := (List.pairwise_cons.mp ih).2
      by_cases h : X i = X j
      · simp only [h, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨fun z hz => hi_lt z (altFrom_subset X rest (by rw [hres]; exact List.mem_cons_of_mem j hz)),
          hpw_tail⟩
      · simp only [h, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨fun z hz => hi_lt z (altFrom_subset X rest (by rw [hres]; exact hz)), ih⟩

/-- Predicate that consecutive elements of `M : List (Fin N)` have strictly alternating signs in `X`. -/
def IsAltList {N : ℕ} (X : SignVec N) : List (Fin N) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => X b = (X a).negSign ∧ IsAltList X (b :: t)

theorem negSign_of_ne_of_ne_zero {s₁ s₂ : Sign} (h₁ : s₁ ≠ .zero) (h₂ : s₂ ≠ .zero)
    (hne : s₁ ≠ s₂) : s₂ = s₁.negSign := by
  cases s₁ <;> cases s₂ <;> simp_all [Sign.negSign]

theorem isAltList_altFrom {N : ℕ} (X : SignVec N) :
    ∀ (L : List (Fin N)), (∀ x ∈ L, X x ≠ .zero) → IsAltList X (altFrom X L)
  | [], _ => trivial
  | i :: rest, hnz => by
    have ih := isAltList_altFrom X rest (fun x hx => hnz x (List.mem_cons_of_mem i hx))
    dsimp only [altFrom]
    cases hres : altFrom X rest with
    | nil => trivial
    | cons j tail =>
      rw [hres] at ih
      by_cases h : X i = X j
      · simp only [h, ↓reduceIte]
        cases tail with
        | nil => trivial
        | cons k t' =>
          dsimp only [IsAltList] at ih ⊢
          rw [h]
          exact ih
      · simp only [h, ↓reduceIte]
        dsimp only [IsAltList]
        have hi0 : X i ≠ .zero := hnz i List.mem_cons_self
        have hj0 : X j ≠ .zero :=
          hnz j (List.mem_cons_of_mem i (altFrom_subset X rest (by rw [hres]; exact List.mem_cons_self)))
        exact ⟨negSign_of_ne_of_ne_zero hi0 hj0 h, ih⟩

theorem isAltList_step_get {N : ℕ} (X : SignVec N) :
    ∀ (M : List (Fin N)), IsAltList X M →
      ∀ (k : ℕ) (hk : k + 1 < M.length),
        X (M.get ⟨k + 1, hk⟩) = (X (M.get ⟨k, by omega⟩)).negSign
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | a :: b :: t, halt, 0, _ => halt.1
  | a :: b :: t, halt, k + 1, hk => by
    simp only [List.length_cons] at hk
    exact isAltList_step_get X (b :: t) halt.2 k (by simp; omega)

theorem altFrom_eq_of_eq_on {N : ℕ} {A B : SignVec N} :
    ∀ (L : List (Fin N)), (∀ x ∈ L, A x = B x) → altFrom A L = altFrom B L
  | [], _ => rfl
  | i :: rest, heq => by
    have ih := altFrom_eq_of_eq_on rest (fun x hx => heq x (List.mem_cons_of_mem i hx))
    dsimp only [altFrom]
    rw [ih]
    cases hres : altFrom B rest with
    | nil => rfl
    | cons j tail =>
      have hi : A i = B i := heq i List.mem_cons_self
      have hj : A j = B j :=
        heq j (List.mem_cons_of_mem i (altFrom_subset B rest (by rw [hres]; exact List.mem_cons_self)))
      dsimp only
      rw [hi, hj]

theorem altFrom_negVec {N : ℕ} (X : SignVec N) :
    ∀ (L : List (Fin N)), altFrom (negVec X) L = altFrom X L
  | [] => rfl
  | i :: rest => by
    dsimp only [altFrom]
    rw [altFrom_negVec X rest]
    cases altFrom X rest with
    | nil => rfl
    | cons j tail =>
      have hiff : (negVec X i = negVec X j) ↔ (X i = X j) := by
        dsimp only [negVec]
        cases X i <;> cases X j <;> simp [Sign.negSign]
      by_cases h : X i = X j
      · have h' : negVec X i = negVec X j := hiff.mpr h
        simp [h, h']
      · have h' : negVec X i ≠ negVec X j := fun hc => h (hiff.mp hc)
        simp [h, h']

/-- Sublist monotonicity of `altFrom`: if `L₁` is a sublist of `L₂`, `(altFrom B L₁).length ≤ (altFrom B L₂).length`,
with strict inequality `+ 1 ≤` whenever the heads of `L₁` and `L₂` have different signs under `B`! -/
theorem altFrom_sublist_bound {N : ℕ} (B : SignVec N) {L₁ L₂ : List (Fin N)}
    (hsub : List.Sublist L₁ L₂) :
    (altFrom B L₁).length ≤ (altFrom B L₂).length ∧
    (∀ (a : Fin N) (t₁ : List (Fin N)) (b : Fin N) (t₂ : List (Fin N)),
      L₁ = a :: t₁ → L₂ = b :: t₂ → B a ≠ B b →
        (altFrom B L₁).length + 1 ≤ (altFrom B L₂).length) := by
  induction hsub with
  | slnil =>
    exact ⟨le_refl 0, fun _ _ _ _ h1 => by cases h1⟩
  | @cons l₁ l₂ x h ih =>
    rcases ih with ⟨hle, hstrict⟩
    cases l₁ with
    | nil =>
      refine ⟨Nat.zero_le _, fun _ _ _ _ h1 => by cases h1⟩
    | cons a t₁ =>
      cases l₂ with
      | nil => cases h
      | cons c t₂ =>
        rcases altFrom_cons_exists B c t₂ with ⟨u₂, hu₂⟩
        have hlen2 : (altFrom B (c :: t₂)).length = u₂.length + 1 := by simp [hu₂]
        by_cases hxc : B x = B c
        · have hx_eq : altFrom B (x :: c :: t₂) = x :: u₂ := by
            change (match altFrom B (c :: t₂) with
              | [] => [x]
              | j :: tail => if B x = B j then x :: tail else x :: j :: tail) = x :: u₂
            rw [hu₂]; simp [hxc]
          have hlen_x : (altFrom B (x :: c :: t₂)).length = (altFrom B (c :: t₂)).length := by
            simp [hx_eq, hlen2]
          refine ⟨by omega, fun a' t₁' b' t₂' h1 h2 hne => ?_⟩
          cases h1; cases h2
          have hac : B a ≠ B c := by rw [← hxc]; exact hne
          have hs := hstrict a t₁ c t₂ rfl rfl hac
          omega
        · have hx_eq : altFrom B (x :: c :: t₂) = x :: c :: u₂ := by
            change (match altFrom B (c :: t₂) with
              | [] => [x]
              | j :: tail => if B x = B j then x :: tail else x :: j :: tail) = x :: c :: u₂
            rw [hu₂]; simp [hxc]
          have hlen_x : (altFrom B (x :: c :: t₂)).length = (altFrom B (c :: t₂)).length + 1 := by
            simp [hx_eq, hlen2]
          refine ⟨by omega, fun a' t₁' b' t₂' h1 h2 _ => ?_⟩
          cases h1; cases h2
          omega
  | @cons_cons l₁ l₂ x h ih =>
    rcases ih with ⟨hle, hstrict⟩
    refine ⟨?_, fun a' t₁' b' t₂' h1 h2 hne => by
      cases h1; cases h2; exact absurd rfl hne⟩
    cases l₁ with
    | nil =>
      rcases altFrom_cons_exists B x l₂ with ⟨u₂, hu₂⟩
      have h1 : (altFrom B [x]).length = 1 := rfl
      rw [h1, hu₂]; simp
    | cons a t₁ =>
      cases l₂ with
      | nil => cases h
      | cons c t₂ =>
        rcases altFrom_cons_exists B a t₁ with ⟨u₁, hu₁⟩
        rcases altFrom_cons_exists B c t₂ with ⟨u₂, hu₂⟩
        have hl1 : (altFrom B (a :: t₁)).length = u₁.length + 1 := by simp [hu₁]
        have hl2 : (altFrom B (c :: t₂)).length = u₂.length + 1 := by simp [hu₂]
        have hstep1 : (altFrom B (x :: a :: t₁)).length =
            if B x = B a then u₁.length + 1 else u₁.length + 2 := by
          change (match altFrom B (a :: t₁) with
            | [] => [x]
            | j :: tail => if B x = B j then x :: tail else x :: j :: tail).length = _
          rw [hu₁]
          by_cases hxa : B x = B a <;> simp [hxa]
        have hstep2 : (altFrom B (x :: c :: t₂)).length =
            if B x = B c then u₂.length + 1 else u₂.length + 2 := by
          change (match altFrom B (c :: t₂) with
            | [] => [x]
            | j :: tail => if B x = B j then x :: tail else x :: j :: tail).length = _
          rw [hu₂]
          by_cases hxc : B x = B c <;> simp [hxc]
        rw [hl1, hl2] at hle
        rw [hstep1, hstep2]
        by_cases hac : B a = B c
        · rw [hac]
          by_cases hxc : B x = B c <;> simp [hxc] <;> omega
        · have hs := hstrict a t₁ c t₂ rfl rfl hac
          rw [hl1, hl2] at hs
          by_cases hxa : B x = B a
          · have hxc : B x ≠ B c := fun h => hac (hxa.symm.trans h)
            rw [if_pos hxa, if_neg hxc]; omega
          · by_cases hxc : B x = B c
            · rw [if_neg hxa, if_pos hxc]; omega
            · rw [if_neg hxa, if_neg hxc]; omega

/-- Extracting two cyclically `2`-stable `m`-subsets (one in `posSet X`, one in `negSet X`)
whenever `(altFrom X (nzList X)).length ≥ 2 * m` (`N = 2 * m + d`, `m ≥ 1`). -/
theorem exists_schrijver_pos_neg_of_alt_ge {d m : ℕ} (hm : 1 ≤ m)
    (X : SignVec (2 * m + d))
    (hlen : 2 * m ≤ (altFrom X (nzList X)).length) :
    (∃ S : SchrijverVert (2 * m + d) m, ∀ i ∈ S.val, X i = .pos) ∧
    (∃ T : SchrijverVert (2 * m + d) m, ∀ i ∈ T.val, X i = .neg) := by
  let N := 2 * m + d
  let M := altFrom X (nzList X)
  have hM_len : 2 * m ≤ M.length := hlen
  have hpw : List.Pairwise (· < ·) M := altFrom_pairwise_lt X (pairwise_lt_nzList X)
  have halt : IsAltList X M :=
    isAltList_altFrom X (nzList X) (fun x hx => (mem_nzList X x).mp hx)
  have hnz_M : ∀ x ∈ M, X x ≠ .zero :=
    fun x hx => (mem_nzList X x).mp (altFrom_subset X (nzList X) hx)
  let g : Fin (2 * m) → Fin N := fun a => M.get ⟨a.val, by have := a.isLt; omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    have hab_val : a.val < b.val := Fin.lt_def.mp hab
    exact pairwise_get_of_lt M hpw ⟨a.val, by have := a.isLt; omega⟩
      ⟨b.val, by have := b.isLt; omega⟩ hab_val
  have hg_nat_mono : StrictMono (fun a : Fin (2 * m) => (g a).val) :=
    fun a b hab => Fin.lt_def.mp (hg_mono hab)
  -- Bounds on `(g a).val`: `a.val ≤ (g a).val` and `(g a).val + (2 * m - 1 - a.val) ≤ N - 1`!
  have hg_lo : ∀ a : Fin (2 * m), a.val ≤ (g a).val := by
    intro a
    have h0le : (⟨0, by omega⟩ : Fin (2 * m)) ≤ a := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    have h := strictMono_add_le hg_nat_mono h0le
    dsimp only at h
    omega
  have hg_hi : ∀ a : Fin (2 * m), (g a).val + (2 * m - 1 - a.val) ≤ N - 1 := by
    intro a
    let atop : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hale : a ≤ atop := Fin.le_iff_val_le_val.mpr (by dsimp [atop]; have := a.isLt; omega)
    have h1 := strictMono_add_le hg_nat_mono hale
    have h2 : (g atop).val < N := (g atop).isLt
    dsimp only [atop] at h1 h2
    omega
  -- Construct `S_even` and `S_odd` in `SchrijverVert N m`!
  let fEven : Fin m → Fin N := fun r => g ⟨2 * r.val, by have := r.isLt; omega⟩
  let fOdd : Fin m → Fin N := fun r => g ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  have hfEven_mono : StrictMono fEven :=
    fun r₁ r₂ hr => hg_mono (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hr; omega))
  have hfOdd_mono : StrictMono fOdd :=
    fun r₁ r₂ hr => hg_mono (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hr; omega))
  let S_even : Finset (Fin N) := Finset.univ.image fEven
  let S_odd : Finset (Fin N) := Finset.univ.image fOdd
  have hEven_sch : IsSchrijverSet N m S_even := by
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfEven_mono.injective, Finset.card_fin]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
      have hr12 : r₁ < r₂ := by
        by_contra hge
        have hle := hfEven_mono.monotone (not_lt.mp hge)
        exact not_le_of_gt hxy (Fin.le_iff_val_le_val.mp hle)
      have hr12_val : r₁.val < r₂.val := Fin.lt_def.mp hr12
      let a₁ : Fin (2 * m) := ⟨2 * r₁.val, by have := r₁.isLt; omega⟩
      let a₂ : Fin (2 * m) := ⟨2 * r₂.val, by have := r₂.isLt; omega⟩
      have ha_le : a₁ ≤ a₂ := Fin.le_iff_val_le_val.mpr (by dsimp [a₁, a₂]; omega)
      have hgap_lo := strictMono_add_le hg_nat_mono ha_le
      have hhi2 := hg_hi a₂
      have := r₂.isLt
      dsimp only [fEven, a₁, a₂] at hgap_lo hhi2 ⊢
      omega
  have hOdd_sch : IsSchrijverSet N m S_odd := by
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfOdd_mono.injective, Finset.card_fin]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
      have hr12 : r₁ < r₂ := by
        by_contra hge
        have hle := hfOdd_mono.monotone (not_lt.mp hge)
        exact not_le_of_gt hxy (Fin.le_iff_val_le_val.mp hle)
      have hr12_val : r₁.val < r₂.val := Fin.lt_def.mp hr12
      let a₁ : Fin (2 * m) := ⟨2 * r₁.val + 1, by have := r₁.isLt; omega⟩
      let a₂ : Fin (2 * m) := ⟨2 * r₂.val + 1, by have := r₂.isLt; omega⟩
      have ha_le : a₁ ≤ a₂ := Fin.le_iff_val_le_val.mpr (by dsimp [a₁, a₂]; omega)
      have hgap_lo := strictMono_add_le hg_nat_mono ha_le
      have hlo1 := hg_lo a₁
      have hhi2 : (g a₂).val < N := (g a₂).isLt
      dsimp only [fOdd, a₁, a₂] at hgap_lo hlo1 hhi2 ⊢
      omega
  -- Check signs of `fEven r` and `fOdd r` relative to `s₀ := X (g 0)`!
  let a0 : Fin (2 * m) := ⟨0, by omega⟩
  have hs0_nz : X (g a0) ≠ .zero := hnz_M (g a0) (list_get_mem M ⟨0, by omega⟩)
  have hsign_pair : ∀ k : ℕ, (hk : 2 * k + 1 < 2 * m) →
      X (g ⟨2 * k, by omega⟩) = X (g a0) ∧
      X (g ⟨2 * k + 1, hk⟩) = (X (g a0)).negSign := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨rfl, ?_⟩
      dsimp only [g, a0]
      exact isAltList_step_get X M halt 0 (by omega)
    | succ k' ih =>
      intro hk
      rcases ih (by omega) with ⟨he, ho⟩
      have hs1 : X (g ⟨2 * k' + 2, by omega⟩) = (X (g ⟨2 * k' + 1, by omega⟩)).negSign := by
        dsimp only [g]
        exact isAltList_step_get X M halt (2 * k' + 1) (by omega)
      have hs2 : X (g ⟨2 * (k' + 1) + 1, hk⟩) = (X (g ⟨2 * k' + 2, by omega⟩)).negSign := by
        dsimp only [g]
        exact isAltList_step_get X M halt (2 * k' + 2) (by omega)
      rw [ho, Sign.negSign_negSign] at hs1
      have h2eq : (⟨2 * (k' + 1), by omega⟩ : Fin (2 * m)) = ⟨2 * k' + 2, by omega⟩ := by
        ext; simp; ring
      rw [hs1] at hs2
      exact ⟨by rw [h2eq, hs1], hs2⟩
  cases hs0 : X (g a0) with
  | zero => exact absurd hs0 hs0_nz
  | pos =>
    refine ⟨⟨⟨S_even, hEven_sch⟩, ?_⟩, ⟨⟨S_odd, hOdd_sch⟩, ?_⟩⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      have hp := (hsign_pair r.val (by have := r.isLt; omega)).1
      rw [hs0] at hp; exact hp
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      have hp := (hsign_pair r.val (by have := r.isLt; omega)).2
      rw [hs0] at hp; exact hp
  | neg =>
    refine ⟨⟨⟨S_odd, hOdd_sch⟩, ?_⟩, ⟨⟨S_even, hEven_sch⟩, ?_⟩⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      have hp := (hsign_pair r.val (by have := r.isLt; omega)).2
      rw [hs0] at hp; exact hp
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      have hp := (hsign_pair r.val (by have := r.isLt; omega)).1
      rw [hs0] at hp; exact hp

theorem finset_max'_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h : s₁ = s₂) (h₂ : s₂.Nonempty) (h₁ : s₁.Nonempty) :
    s₁.max' h₁ = s₂.max' h₂ := by
  subst h
  rfl

/-- **Meunier's Combinatorial Proof of Schrijver's Theorem (`¬ Colorable (d + 1)`):**
For `d ≥ 1` and `m ≥ 1`, `SG(2m + d, m)` is NOT `(d + 1)`-colorable! -/
theorem schrijverGraph_not_colorable {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ¬ (schrijverGraph (2 * m + d) m hm).Colorable (d + 1) := by
  classical
  intro ⟨col⟩
  let N := 2 * m + d
  have hN1 : 1 ≤ N := by omega
  -- Helper families of Schrijver sets inside `posSet X` and `negSet X`
  let Fpos (X : SignVec N) : Finset (SchrijverVert N m) :=
    Finset.univ.filter (fun S => ∀ i ∈ S.val, X i = .pos)
  let Fneg (X : SignVec N) : Finset (SchrijverVert N m) :=
    Finset.univ.filter (fun S => ∀ i ∈ S.val, X i = .neg)
  have hF_disj : ∀ (X : SignVec N),
      ∀ S ∈ Fpos X, ∀ T ∈ Fneg X, (schrijverGraph N m hm).Adj S T := by
    intro X S hS T hT
    simp only [Fpos, Fneg, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    dsimp only [schrijverGraph]
    rw [Finset.disjoint_left]
    intro i hiS hiT
    have h1 := hS i hiS
    have h2 := hT i hiT
    rw [h1] at h2
    cases h2
  have hFpos_negVec : ∀ X : SignVec N, Fpos (negVec X) = Fneg X := by
    intro X; ext S
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine forall₂_congr fun i _ => ?_
    dsimp only [negVec]
    cases X i <;> simp [Sign.negSign]
  have hFneg_negVec : ∀ X : SignVec N, Fneg (negVec X) = Fpos X := by
    intro X; ext S
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine forall₂_congr fun i _ => ?_
    dsimp only [negVec]
    cases X i <;> simp [Sign.negSign]
  -- Define Meunier's Tucker labeling `lbl : SignVec N → ℤ`
  let headSign (X : SignVec N) : Sign :=
    match nzList X with
    | [] => .zero
    | i :: _ => X i
  let altLen (X : SignVec N) : ℕ := (altFrom X (nzList X)).length
  let lbl (X : SignVec N) : ℤ :=
    if h0 : suppVec X = ∅ then 0
    else if hlt : altLen X < 2 * m then
      (if headSign X = .pos then 1 else -1) * (altLen X : ℤ)
    else
      have hge : 2 * m ≤ altLen X := not_lt.mp hlt
      have hne_pos : (Fpos X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).1 with ⟨S, hS⟩
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
      have hne_neg : (Fneg X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).2 with ⟨T, hT⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
      let cPos : ℕ := ((Fpos X).image (fun S => (col S).val)).max' (hne_pos.image _)
      let cNeg : ℕ := ((Fneg X).image (fun T => (col T).val)).max' (hne_neg.image _)
      if cNeg < cPos then ((2 * m - 1 + cPos : ℕ) : ℤ)
      else -((2 * m - 1 + cNeg : ℕ) : ℤ)
  -- Verify key helper facts for Case 1 and Case 2
  have haltLen_pos : ∀ X : SignVec N, suppVec X ≠ ∅ → 1 ≤ altLen X := by
    intro X hX
    have hnn := nzList_ne_nil_of_suppVec_ne_empty hX
    cases hL : nzList X with
    | nil => exact absurd hL hnn
    | cons i rest =>
      dsimp only [altLen]
      rw [hL]
      rcases altFrom_cons_exists X i rest with ⟨tail, htail⟩
      rw [htail]; simp
  have haltLen_negVec : ∀ X : SignVec N, altLen (negVec X) = altLen X := by
    intro X
    dsimp only [altLen]
    rw [nzList_negVec, altFrom_negVec]
  have hheadSign_nz : ∀ X : SignVec N, suppVec X ≠ ∅ → headSign X ≠ .zero := by
    intro X hX
    have hnn := nzList_ne_nil_of_suppVec_ne_empty hX
    dsimp only [headSign]
    cases hL : nzList X with
    | nil => exact absurd hL hnn
    | cons i rest =>
      have hmem : i ∈ nzList X := by rw [hL]; exact List.mem_cons_self
      exact (mem_nzList X i).mp hmem
  have hheadSign_negVec : ∀ X : SignVec N, headSign (negVec X) = (headSign X).negSign := by
    intro X
    dsimp only [headSign]
    rw [nzList_negVec]
    cases nzList X with
    | nil => rfl
    | cons i _ => rfl
  -- Helper characterizing `cPos ≠ cNeg` and `≤ d` when `2 * m ≤ altLen X`
  have hcPos_ne_cNeg : ∀ (X : SignVec N) (hne_p : (Fpos X).Nonempty) (hne_n : (Fneg X).Nonempty),
      ((Fpos X).image (fun S => (col S).val)).max' (hne_p.image _) ≠
        ((Fneg X).image (fun T => (col T).val)).max' (hne_n.image _) := by
    intro X hne_p hne_n heq
    have hm_p := Finset.max'_mem ((Fpos X).image (fun S => (col S).val)) (hne_p.image _)
    have hm_n := Finset.max'_mem ((Fneg X).image (fun T => (col T).val)) (hne_n.image _)
    rw [heq] at hm_p
    rcases Finset.mem_image.mp hm_p with ⟨S, hS, hcolS⟩
    rcases Finset.mem_image.mp hm_n with ⟨T, hT, hcolT⟩
    have hcol_eq : col S = col T := Fin.ext (hcolS.trans hcolT.symm)
    exact col.valid (hF_disj X S hS T hT) hcol_eq
  have hc_le_d : ∀ (F : Finset (SchrijverVert N m)) (hne : F.Nonempty),
      (F.image (fun S => (col S).val)).max' (hne.image _) ≤ d := by
    intro F hne
    have hm_F := Finset.max'_mem (F.image (fun S => (col S).val)) (hne.image _)
    rcases Finset.mem_image.mp hm_F with ⟨S, _, hcolS⟩
    rw [← hcolS]
    have := (col S).isLt
    omega
  -- Check the 3 hypotheses of `octahedral_tucker_lemma`!
  have hnz_lbl : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl X ≠ 0 := by
    intro X hX
    have h1 := haltLen_pos X hX
    dsimp only [lbl]
    simp only [hX, ↓reduceDIte]
    by_cases hlt : altLen X < 2 * m
    · simp only [hlt, ↓reduceDIte]
      by_cases hp : headSign X = .pos <;> simp [hp] <;> omega
    · simp only [hlt, ↓reduceDIte]
      have hge : 2 * m ≤ altLen X := not_lt.mp hlt
      have hne_p : (Fpos X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).1 with ⟨S, hS⟩
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
      have hne_n : (Fneg X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).2 with ⟨T, hT⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
      let cP := ((Fpos X).image (fun S => (col S).val)).max' (hne_p.image _)
      let cN := ((Fneg X).image (fun T => (col T).val)).max' (hne_n.image _)
      change (if cN < cP then ((2 * m - 1 + cP : ℕ) : ℤ) else -((2 * m - 1 + cN : ℕ) : ℤ)) ≠ 0
      by_cases hlt_c : cN < cP <;> simp [hlt_c] <;> omega
  have hub_lbl : ∀ X : SignVec N, suppVec X ≠ ∅ → (lbl X).natAbs ≤ N - 1 := by
    intro X hX
    dsimp only [lbl]
    simp only [hX, ↓reduceDIte]
    by_cases hlt : altLen X < 2 * m
    · simp only [hlt, ↓reduceDIte]
      by_cases hp : headSign X = .pos
      · simp only [hp, ↓reduceIte, one_mul, Int.natAbs_natCast]
        dsimp only [N]; omega
      · simp only [hp, ↓reduceIte, neg_mul, one_mul, Int.natAbs_neg, Int.natAbs_natCast]
        dsimp only [N]; omega
    · simp only [hlt, ↓reduceDIte]
      have hge : 2 * m ≤ altLen X := not_lt.mp hlt
      have hne_p : (Fpos X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).1 with ⟨S, hS⟩
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
      have hne_n : (Fneg X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).2 with ⟨T, hT⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
      have hle_p := hc_le_d (Fpos X) hne_p
      have hle_n := hc_le_d (Fneg X) hne_n
      let cP := ((Fpos X).image (fun S => (col S).val)).max' (hne_p.image _)
      let cN := ((Fneg X).image (fun T => (col T).val)).max' (hne_n.image _)
      change cP ≤ d at hle_p
      change cN ≤ d at hle_n
      change (if cN < cP then ((2 * m - 1 + cP : ℕ) : ℤ)
        else -((2 * m - 1 + cN : ℕ) : ℤ)).natAbs ≤ N - 1
      by_cases hlt_c : cN < cP
      · simp only [hlt_c, ↓reduceIte, Int.natAbs_natCast]; dsimp only [N]; omega
      · simp only [hlt_c, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; dsimp only [N]; omega
  have hantip_lbl : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl (negVec X) = - lbl X := by
    intro X hX
    have hX_neg : suppVec (negVec X) ≠ ∅ := by rwa [suppVec_negVec]
    dsimp only [lbl]
    simp only [hX, hX_neg, ↓reduceDIte, haltLen_negVec]
    by_cases hlt : altLen X < 2 * m
    · simp only [hlt, ↓reduceDIte, hheadSign_negVec]
      have hhs_nz := hheadSign_nz X hX
      cases hhs : headSign X with
      | zero => exact absurd hhs hhs_nz
      | pos => simp [Sign.negSign]
      | neg => simp [Sign.negSign]
    · simp only [hlt, ↓reduceDIte]
      have hge : 2 * m ≤ altLen X := not_lt.mp hlt
      have hne_p : (Fpos X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).1 with ⟨S, hS⟩
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
      have hne_n : (Fneg X).Nonempty := by
        rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).2 with ⟨T, hT⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
      have hne_c := hcPos_ne_cNeg X hne_p hne_n
      -- Notice `Fpos (negVec X) = Fneg X` and `Fneg (negVec X) = Fpos X`!
      rw [finset_max'_congr (congrArg (Finset.image (fun S => (col S).val)) (hFpos_negVec X))
            (hne_n.image _),
          finset_max'_congr (congrArg (Finset.image (fun T => (col T).val)) (hFneg_negVec X))
            (hne_p.image _)]
      let cP := ((Fpos X).image (fun S => (col S).val)).max' (hne_p.image _)
      let cN := ((Fneg X).image (fun T => (col T).val)).max' (hne_n.image _)
      change (if cP < cN then ((2 * m - 1 + cN : ℕ) : ℤ) else -((2 * m - 1 + cP : ℕ) : ℤ)) =
        -(if cN < cP then ((2 * m - 1 + cP : ℕ) : ℤ) else -((2 * m - 1 + cN : ℕ) : ℤ))
      change cP ≠ cN at hne_c
      rcases lt_trichotomy cN cP with hlt_c | heq_c | hgt_c
      · have hnot : ¬ (cP < cN) := not_lt.mpr (le_of_lt hlt_c)
        simp [hlt_c, hnot]
      · exact absurd heq_c.symm hne_c
      · have hnot : ¬ (cN < cP) := not_lt.mpr (le_of_lt hgt_c)
        simp [hgt_c, hnot]
  -- Apply `octahedral_tucker_lemma` and derive contradiction!
  rcases octahedral_tucker_lemma hN1 lbl hnz_lbl hub_lbl hantip_lbl with
    ⟨A, B, hA, hB, hAB, hcomp⟩
  -- Compare magnitudes `(lbl A).natAbs = (lbl B).natAbs`:
  have habs_eq : (lbl A).natAbs = (lbl B).natAbs := by
    rw [hcomp, Int.natAbs_neg]
  -- Whenever `altLen X ≥ 2 * m`, `(lbl X).natAbs ≥ 2 * m` (because `max cPos cNeg ≥ 1` as `cPos ≠ cNeg`)!
  have habs_case2 : ∀ X : SignVec N, suppVec X ≠ ∅ → ¬ (altLen X < 2 * m) →
      2 * m ≤ (lbl X).natAbs := by
    intro X hX hnot_lt
    have hge : 2 * m ≤ altLen X := not_lt.mp hnot_lt
    have hne_p : (Fpos X).Nonempty := by
      rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).1 with ⟨S, hS⟩
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    have hne_n : (Fneg X).Nonempty := by
      rcases (exists_schrijver_pos_neg_of_alt_ge hm X hge).2 with ⟨T, hT⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
    have hne_c := hcPos_ne_cNeg X hne_p hne_n
    let cP := ((Fpos X).image (fun S => (col S).val)).max' (hne_p.image _)
    let cN := ((Fneg X).image (fun T => (col T).val)).max' (hne_n.image _)
    change cP ≠ cN at hne_c
    dsimp only [lbl]
    simp only [hX, hnot_lt, ↓reduceDIte]
    change (if cN < cP then ((2 * m - 1 + cP : ℕ) : ℤ) else -((2 * m - 1 + cN : ℕ) : ℤ)).natAbs ≥ 2 * m
    by_cases hlt_c : cN < cP
    · simp only [hlt_c, ↓reduceIte, Int.natAbs_natCast]; omega
    · simp only [hlt_c, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega
  have habs_case1 : ∀ X : SignVec N, suppVec X ≠ ∅ → altLen X < 2 * m →
      (lbl X).natAbs = altLen X := by
    intro X hX hlt
    dsimp only [lbl]
    simp only [hX, hlt, ↓reduceDIte]
    by_cases hp : headSign X = .pos
    · simp [hp]
    · simp [hp]
  by_cases hltA : altLen A < 2 * m
  · have hltB : altLen B < 2 * m := by
      by_contra hgeB
      have h1 := habs_case1 A hA hltA
      have h2 := habs_case2 B hB hgeB
      omega
    have hlen_eq : altLen A = altLen B := by
      rw [← habs_case1 A hA hltA, ← habs_case1 B hB hltB, habs_eq]
    -- Since `lbl A = -lbl B ≠ 0`, `headSign A ≠ headSign B`!
    have hsign_ne : headSign A ≠ headSign B := by
      intro hseq
      have hlA : lbl A = (if headSign A = .pos then 1 else -1) * (altLen A : ℤ) := by
        dsimp only [lbl]; simp [hA, hltA]
      have hlB : lbl B = (if headSign B = .pos then 1 else -1) * (altLen B : ℤ) := by
        dsimp only [lbl]; simp [hB, hltB]
      rw [hseq, hlen_eq] at hlA
      rw [← hlB] at hlA
      have hnzB := hnz_lbl B hB
      omega
    -- Apply `altFrom_sublist_bound` to `nzList_sublist_of_leSign hAB`!
    have hsub := nzList_sublist_of_leSign hAB
    have heq_on : ∀ x ∈ nzList A, A x = B x :=
      fun x hx => hAB x ((mem_nzList A x).mp hx)
    have haltA_eq : altFrom A (nzList A) = altFrom B (nzList A) :=
      altFrom_eq_of_eq_on (nzList A) heq_on
    have hnnA := nzList_ne_nil_of_suppVec_ne_empty hA
    have hnnB := nzList_ne_nil_of_suppVec_ne_empty hB
    cases hLA : nzList A with
    | nil => exact absurd hLA hnnA
    | cons a tA =>
      cases hLB : nzList B with
      | nil => exact absurd hLB hnnB
      | cons b tB =>
        have haB : A a = B a := hAB a ((mem_nzList A a).mp (by rw [hLA]; exact List.mem_cons_self))
        have hBa_ne_Bb : B a ≠ B b := by
          dsimp only [headSign] at hsign_ne
          rw [hLA, hLB] at hsign_ne
          dsimp only at hsign_ne
          rwa [haB] at hsign_ne
        have hstrict := (altFrom_sublist_bound B hsub).2 a tA b tB hLA hLB hBa_ne_Bb
        dsimp only [altLen] at hlen_eq
        rw [haltA_eq] at hlen_eq
        omega
  · have hnot_ltB : ¬ (altLen B < 2 * m) := by
      intro hltB
      have h1 := habs_case2 A hA hltA
      have h2 := habs_case1 B hB hltB
      omega
    -- Both `A` and `B` are in Case 2 (`≥ 2 * m`)!
    -- Note `Fpos A ⊆ Fpos B` and `Fneg A ⊆ Fneg B` since `LeSign A B`!
    have hFpos_sub : Fpos A ⊆ Fpos B := by
      intro S hS
      simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro i hi
      have hAi := hS i hi
      have hnz_i : A i ≠ .zero := by rw [hAi]; intro hc; cases hc
      rw [← hAB i hnz_i, hAi]
    have hFneg_sub : Fneg A ⊆ Fneg B := by
      intro S hS
      simp only [Fneg, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro i hi
      have hAi := hS i hi
      have hnz_i : A i ≠ .zero := by rw [hAi]; intro hc; cases hc
      rw [← hAB i hnz_i, hAi]
    have hgeA : 2 * m ≤ altLen A := not_lt.mp hltA
    have hgeB : 2 * m ≤ altLen B := not_lt.mp hnot_ltB
    have hne_pA : (Fpos A).Nonempty := by
      rcases (exists_schrijver_pos_neg_of_alt_ge hm A hgeA).1 with ⟨S, hS⟩
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    have hne_nA : (Fneg A).Nonempty := by
      rcases (exists_schrijver_pos_neg_of_alt_ge hm A hgeA).2 with ⟨T, hT⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
    have hne_pB : (Fpos B).Nonempty := hne_pA.mono hFpos_sub
    have hne_nB : (Fneg B).Nonempty := hne_nA.mono hFneg_sub
    let cPA := ((Fpos A).image (fun S => (col S).val)).max' (hne_pA.image _)
    let cNA := ((Fneg A).image (fun T => (col T).val)).max' (hne_nA.image _)
    let cPB := ((Fpos B).image (fun S => (col S).val)).max' (hne_pB.image _)
    let cNB := ((Fneg B).image (fun T => (col T).val)).max' (hne_nB.image _)
    have hlA : lbl A = if cNA < cPA then ((2 * m - 1 + cPA : ℕ) : ℤ)
        else -((2 * m - 1 + cNA : ℕ) : ℤ) := by
      dsimp only [lbl]; simp only [hA, hltA, ↓reduceDIte]; rfl
    have hlB : lbl B = if cNB < cPB then ((2 * m - 1 + cPB : ℕ) : ℤ)
        else -((2 * m - 1 + cNB : ℕ) : ℤ) := by
      dsimp only [lbl]; simp only [hB, hnot_ltB, ↓reduceDIte]; rfl
    rw [hlA, hlB] at hcomp
    by_cases hA_pos : cNA < cPA
    · by_cases hB_pos : cNB < cPB
      · simp only [hA_pos, hB_pos, ↓reduceIte] at hcomp
        omega
      · simp only [hA_pos, hB_pos, ↓reduceIte, neg_neg] at hcomp
        have hc_eq : cPA = cNB := by omega
        -- Pick `S ∈ Fpos A ⊆ Fpos B` achieving `cPA` and `T ∈ Fneg B` achieving `cNB`!
        have hmA := Finset.max'_mem ((Fpos A).image (fun S => (col S).val)) (hne_pA.image _)
        have hmB := Finset.max'_mem ((Fneg B).image (fun T => (col T).val)) (hne_nB.image _)
        rcases Finset.mem_image.mp hmA with ⟨S, hSA, hcolS⟩
        rcases Finset.mem_image.mp hmB with ⟨T, hTB, hcolT⟩
        have hcol_eq : col S = col T := Fin.ext (by omega)
        exact col.valid (hF_disj B S (hFpos_sub hSA) T hTB) hcol_eq
    · by_cases hB_pos : cNB < cPB
      · simp only [hA_pos, hB_pos, ↓reduceIte] at hcomp
        have hc_eq : cNA = cPB := by omega
        have hmA := Finset.max'_mem ((Fneg A).image (fun T => (col T).val)) (hne_nA.image _)
        have hmB := Finset.max'_mem ((Fpos B).image (fun S => (col S).val)) (hne_pB.image _)
        rcases Finset.mem_image.mp hmA with ⟨S, hSA, hcolS⟩
        rcases Finset.mem_image.mp hmB with ⟨T, hTB, hcolT⟩
        have hcol_eq : col T = col S := Fin.ext (by omega)
        exact col.valid (hF_disj B T hTB S (hFneg_sub hSA)) hcol_eq
      · simp only [hA_pos, hB_pos, ↓reduceIte, neg_neg] at hcomp
        omega

/-- Exact chromatic number of `SG(2m + d, m)`: for `d ≥ 1` and `m ≥ 1`,
`(schrijverGraph (2 * m + d) m hm).chromaticNumber = ((d + 2 : ℕ) : ℕ∞)`. -/
theorem schrijverGraph_chromaticNumber {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (schrijverGraph (2 * m + d) m hm).chromaticNumber = ((d + 2 : ℕ) : ℕ∞) := by
  have hcast : ((d + 2 : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨schrijverGraph_colorable hm, schrijverGraph_not_colorable hd hm⟩

/-! ### Part 6: Isolated-Vertex Padding to `Fin n` and Asymptotic Lower Bound -/

/-- Pad a graph `G₀ : SimpleGraph V₀` to `Fin n` along an embedding `emb : V₀ ↪ Fin n` by adding
isolated vertices outside `Set.range emb`. -/
def padGraph {V₀ : Type*} {n : ℕ} (G₀ : SimpleGraph V₀) (emb : V₀ ↪ Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ a b : V₀, emb a = u ∧ emb b = v ∧ G₀.Adj a b
  symm := ⟨fun _ _ => by
    rintro ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun u => by
    rintro ⟨a, b, ha, hb, h⟩
    have hab : a = b := emb.injective (ha.trans hb.symm)
    subst hab
    exact G₀.ne_of_adj h rfl⟩

theorem padGraph_colorable {V₀ : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (G₀ : SimpleGraph V₀) (emb : V₀ ↪ Fin n) (hcol : G₀.Colorable k) :
    (padGraph G₀ emb).Colorable k := by
  classical
  rcases hcol with ⟨c₀⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun u => if h : ∃ a : V₀, emb a = u then c₀ (Classical.choose h) else ⟨0, hk⟩) ?_⟩
  intro u v hadj
  change ∃ a b : V₀, emb a = u ∧ emb b = v ∧ G₀.Adj a b at hadj
  rcases hadj with ⟨a, b, rfl, rfl, hadj₀⟩
  have ha : ∃ a' : V₀, emb a' = emb a := ⟨a, rfl⟩
  have hb : ∃ b' : V₀, emb b' = emb b := ⟨b, rfl⟩
  simp only [ha, hb, ↓reduceDIte]
  have ha_eq : Classical.choose ha = a := emb.injective (Classical.choose_spec ha)
  have hb_eq : Classical.choose hb = b := emb.injective (Classical.choose_spec hb)
  rw [ha_eq, hb_eq]
  exact c₀.valid hadj₀

theorem padGraph_not_colorable {V₀ : Type*} {n k : ℕ}
    (G₀ : SimpleGraph V₀) (emb : V₀ ↪ Fin n) (hnot : ¬ G₀.Colorable k) :
    ¬ (padGraph G₀ emb).Colorable k := by
  intro ⟨c⟩
  apply hnot
  refine ⟨SimpleGraph.Coloring.mk (fun a => c (emb a)) ?_⟩
  intro a b hadj₀
  have hadj : (padGraph G₀ emb).Adj (emb a) (emb b) := ⟨a, b, rfl, rfl, hadj₀⟩
  exact c.valid hadj

theorem padGraph_chromaticNumber {V₀ : Type*} {n d : ℕ}
    (G₀ : SimpleGraph V₀) (emb : V₀ ↪ Fin n)
    (hcol : G₀.Colorable (d + 2)) (hnot : ¬ G₀.Colorable (d + 1)) :
    (padGraph G₀ emb).chromaticNumber = ((d + 2 : ℕ) : ℕ∞) := by
  have hcast : ((d + 2 : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨padGraph_colorable (by omega) G₀ emb hcol, padGraph_not_colorable G₀ emb hnot⟩

/-- Every walk in `padGraph G₀ emb` between embedded vertices lifts to a walk of equal length in `G₀`. -/
theorem padGraph_lift_walk {V₀ : Type*} {n : ℕ} (G₀ : SimpleGraph V₀) (emb : V₀ ↪ Fin n) :
    ∀ {u v : Fin n} (w : (padGraph G₀ emb).Walk u v) (a b : V₀),
      emb a = u → emb b = v → ∃ w₀ : G₀.Walk a b, w₀.length = w.length
  | _, _, .nil, a, b, ha, hb => by
    have hab : a = b := emb.injective (ha.trans hb.symm)
    subst hab
    exact ⟨.nil, rfl⟩
  | _, _, .cons hadj p, a, b, ha, hb => by
    change ∃ a' c : V₀, emb a' = _ ∧ emb c = _ ∧ G₀.Adj a' c at hadj
    rcases hadj with ⟨a', c, ha', hc, hadj₀⟩
    have ha_eq : a' = a := emb.injective (ha'.trans ha.symm)
    subst ha_eq
    rcases padGraph_lift_walk G₀ emb p c b hc hb with ⟨p₀, hp₀⟩
    exact ⟨.cons hadj₀ p₀, congrArg (· + 1) hp₀⟩

/-- Asymptotic Schrijver lower bound half of `Erdos921.erdos_921`: for every `k ≥ 4`, choosing
`c₁ = 1 / (2 * ((k : ℝ) - 2)) > 0`, for all `n ≥ 2 * (2 * (k - 2) + 4) ^ (k - 2)`, there exists
`G : SimpleGraph (Fin n)` with `G.chromaticNumber = k` such that every odd cycle length `l` of `G`
satisfies `c₁ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)) < (l : ℝ)`. -/
theorem schrijver_asymptotic_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ G : SimpleGraph (Fin n),
          G.chromaticNumber = (k : ℕ∞) ∧
          ∀ l : ℕ, HasOddCycleOfLength G l →
            c₁ * (n : ℝ) ^ (1 / ((k : ℝ) - 2)) < (l : ℝ) := by
  let d : ℕ := k - 2
  have hd_ge2 : 2 ≤ d := by omega
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hkd_eq : (k : ℝ) - 2 = (d : ℝ) := by
    have : k = d + 2 := by omega
    rw [this]; push_cast; ring
  let c₁ : ℝ := 1 / (2 * (d : ℝ))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁, hc₁_pos, 2 * (2 * d + 4) ^ d, ?_⟩
  intro n hn
  let r : ℝ := ((n : ℝ) / 2) ^ (1 / (d : ℝ))
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  -- Prove `r ^ d = (n : ℝ) / 2`
  have hr_pow : r ^ d = (n : ℝ) / 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hd_pos_real)
    rw [hmul, Real.rpow_one]
  have hmul_d : (d : ℝ) * (1 / (d : ℝ)) = 1 := by
    rw [mul_comm]
    exact one_div_mul_cancel (ne_of_gt hd_pos_real)
  -- Prove `2 * (d : ℝ) + 4 ≤ r` from `2 * (2 * d + 4) ^ d ≤ n`
  have hr_ge_base : 2 * (d : ℝ) + 4 ≤ r := by
    have hn_real : ((2 * (2 * d + 4) ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at hn_real
    have hdiv : (2 * (d : ℝ) + 4) ^ d ≤ (n : ℝ) / 2 := by linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have hlhs : ((2 * (d : ℝ) + 4) ^ d) ^ (1 / (d : ℝ)) = 2 * (d : ℝ) + 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hmul_d, Real.rpow_one]
    rw [hlhs] at hrpow
    exact hrpow
  let q : ℕ := Nat.floor r
  have hq_ge : 2 * d + 4 ≤ q := by
    apply Nat.le_floor
    push_cast
    exact hr_ge_base
  let m : ℕ := q - d
  have hm_ge2 : 2 ≤ m := by omega
  have hm_add_d : m + d = q := by omega
  -- Check `2 * (m + d) ^ d ≤ n` so `SchrijverVert (2 * m + d) m` embeds into `Fin n`!
  have hcard_le_n : Fintype.card (SchrijverVert (2 * m + d) m) ≤ n := by
    have hq_le_r : (q : ℝ) ≤ r := Nat.floor_le hr_nonneg
    have hpow_le_real : ((2 * (m + d) ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [hm_add_d]
      push_cast
      have hp : (q : ℝ) ^ d ≤ r ^ d := pow_le_pow_left₀ (by positivity) hq_le_r d
      rw [hr_pow] at hp
      linarith
    have hpow_le_nat : 2 * (m + d) ^ d ≤ n := by exact_mod_cast hpow_le_real
    exact le_trans (card_schrijverVert_le hd_ge2 hm_ge2) hpow_le_nat
  let emb : SchrijverVert (2 * m + d) m ↪ Fin n :=
    (Fintype.equivFin (SchrijverVert (2 * m + d) m)).toEmbedding.trans (Fin.castLEEmb hcard_le_n)
  let G₀ := schrijverGraph (2 * m + d) m (by omega)
  let G : SimpleGraph (Fin n) := padGraph G₀ emb
  refine ⟨G, ?_, ?_⟩
  · have hk_eq : (k : ℕ∞) = ((d + 2 : ℕ) : ℕ∞) := by
      congr 1; omega
    rw [hk_eq]
    exact padGraph_chromaticNumber G₀ emb
      (schrijverGraph_colorable (by omega))
      (schrijverGraph_not_colorable (by omega) (by omega))
  · intro l ⟨⟨u, w, hcycle, hlen⟩, hodd⟩
    -- Lift `w` to an odd closed walk `w₀` of length `l` in `G₀`!
    have hl_ge1 : 1 ≤ w.length := by
      rw [hlen]; rcases hodd with ⟨q', rfl⟩; omega
    have hu_range : ∃ a : SchrijverVert (2 * m + d) m, emb a = u := by
      cases w with
      | nil => simp at hl_ge1
      | cons hadj _ =>
        change ∃ a c : SchrijverVert (2 * m + d) m, emb a = u ∧ emb c = _ ∧ G₀.Adj a c at hadj
        rcases hadj with ⟨a, _, ha, _, _⟩
        exact ⟨a, ha⟩
    rcases hu_range with ⟨a, ha⟩
    rcases padGraph_lift_walk G₀ emb w a a ha ha with ⟨w₀, hw₀_len⟩
    have hdl : 2 * m + d ≤ d * l :=
      schrijver_odd_closed_walk_lower (by omega) w₀ (hw₀_len.trans hlen) hodd
    -- Real-number chain:
    -- `c₁ * n^{1/d} = (1 / (2 * d)) * n^{1/d} ≤ r / d < (2 * m) / d < (2 * m + d) / d ≤ l`!
    have hn_le_2r_pow : (n : ℝ) ≤ (2 * r) ^ d := by
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        have hnat : 2 ≤ 2 ^ d := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hnat
      rw [mul_pow, hr_pow]
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      nlinarith
    have hnrpow_le_2r : (n : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * r := by
      have hrp := Real.rpow_le_rpow (by positivity) hn_le_2r_pow
        (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      have hrhs : ((2 * r) ^ d) ^ (1 / (d : ℝ)) = 2 * r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hmul_d, Real.rpow_one]
      rwa [hrhs] at hrp
    have hr_lt_2m : r < 2 * (m : ℝ) := by
      have hlt_q1 : r < (q : ℝ) + 1 := Nat.lt_floor_add_one r
      have hqm : (q : ℝ) = (m : ℝ) + (d : ℝ) := by
        have : q = m + d := hm_add_d.symm
        rw [this]; push_cast; ring
      linarith
    have hdl_real : 2 * (m : ℝ) + (d : ℝ) ≤ (d : ℝ) * (l : ℝ) := by
      have : ((2 * m + d : ℕ) : ℝ) ≤ ((d * l : ℕ) : ℝ) := by exact_mod_cast hdl
      push_cast at this
      exact this
    rw [hkd_eq]
    have hmul_lt : (d : ℝ) * (c₁ * (n : ℝ) ^ (1 / (d : ℝ))) < (d : ℝ) * (l : ℝ) := by
      have hlhs : (d : ℝ) * (c₁ * (n : ℝ) ^ (1 / (d : ℝ))) = (1 / 2) * (n : ℝ) ^ (1 / (d : ℝ)) := by
        calc (d : ℝ) * (c₁ * (n : ℝ) ^ (1 / (d : ℝ)))
            = ((d : ℝ) * (1 / (d : ℝ))) * ((1 / 2) * (n : ℝ) ^ (1 / (d : ℝ))) := by
                dsimp [c₁]; ring
          _ = 1 * ((1 / 2) * (n : ℝ) ^ (1 / (d : ℝ))) := by rw [hmul_d]
          _ = (1 / 2) * (n : ℝ) ^ (1 / (d : ℝ)) := one_mul _
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hd_pos_real)

end Erdos921Proofs
