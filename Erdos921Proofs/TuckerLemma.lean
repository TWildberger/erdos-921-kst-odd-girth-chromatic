/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Combinatorial Octahedral Tucker's Lemma

Proves the octahedral (signed-vector) Tucker's Lemma on `SignVec N := Fin N → Sign`
entirely combinatorially via Prescott–Su hemisphere flag-parity double counting
and a boolean-word alternating parity induction, with zero topological dependencies.
-/

@[expose] public section

namespace Erdos921Proofs

/-- Three-valued coordinate sign `{-1, 0, +1}`. -/
inductive Sign : Type
  | neg : Sign
  | zero : Sign
  | pos : Sign
  deriving DecidableEq, Repr

instance : Fintype Sign where
  elems := {.neg, .zero, .pos}
  complete := by
    intro x
    cases x <;> simp

/-- Negation on `Sign`. -/
def Sign.negSign : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

@[simp] theorem Sign.negSign_negSign (s : Sign) : s.negSign.negSign = s := by
  cases s <;> rfl

@[simp] theorem Sign.negSign_eq_zero_iff (s : Sign) : s.negSign = .zero ↔ s = .zero := by
  cases s <;> simp [Sign.negSign]

/-- Signed vector in `{-1, 0, +1}^N`. -/
abbrev SignVec (N : ℕ) : Type := Fin N → Sign

/-- Coordinatewise negation on `SignVec N`. -/
def negVec {N : ℕ} (X : SignVec N) : SignVec N :=
  fun i => (X i).negSign

@[simp] theorem negVec_negVec {N : ℕ} (X : SignVec N) : negVec (negVec X) = X := by
  funext i
  exact Sign.negSign_negSign (X i)

theorem negVec_injective (N : ℕ) : Function.Injective (@negVec N) := by
  intro X Y h
  have h2 := congrArg negVec h
  simpa using h2

/-- Support of a signed vector: indices where `X i ≠ .zero`. -/
def suppVec {N : ℕ} (X : SignVec N) : Finset (Fin N) :=
  Finset.univ.filter (fun i => X i ≠ .zero)

@[simp] theorem mem_suppVec {N : ℕ} (X : SignVec N) (i : Fin N) :
    i ∈ suppVec X ↔ X i ≠ .zero := by
  simp [suppVec]

@[simp] theorem suppVec_negVec {N : ℕ} (X : SignVec N) :
    suppVec (negVec X) = suppVec X := by
  ext i
  simp [negVec]

/-- Face inclusion order `X ≤ₛ Y` on `SignVec N`: `Y` extends all nonzero entries of `X`. -/
def LeSign {N : ℕ} (X Y : SignVec N) : Prop :=
  ∀ i : Fin N, X i ≠ .zero → X i = Y i

instance instDecidableLeSign {N : ℕ} (X Y : SignVec N) : Decidable (LeSign X Y) := by
  unfold LeSign
  infer_instance

theorem leSign_refl {N : ℕ} (X : SignVec N) : LeSign X X :=
  fun _ _ => rfl

theorem leSign_trans {N : ℕ} {X Y Z : SignVec N} (hXY : LeSign X Y) (hYZ : LeSign Y Z) :
    LeSign X Z := by
  intro i hi
  have h1 := hXY i hi
  have hiY : Y i ≠ .zero := by rwa [← h1]
  exact h1.trans (hYZ i hiY)

theorem suppVec_subset_of_leSign {N : ℕ} {X Y : SignVec N} (h : LeSign X Y) :
    suppVec X ⊆ suppVec Y := by
  intro i hi
  rw [mem_suppVec] at hi ⊢
  rw [← h i hi]
  exact hi

theorem eq_of_leSign_of_suppVec_eq {N : ℕ} {X Y : SignVec N}
    (h : LeSign X Y) (hs : suppVec X = suppVec Y) : X = Y := by
  funext i
  by_cases hi : X i = .zero
  · have hiY : Y i = .zero := by
      by_contra hne
      have : i ∈ suppVec X := by
        rw [hs, mem_suppVec]
        exact hne
      rw [mem_suppVec] at this
      exact this hi
    rw [hi, hiY]
  · exact h i hi

theorem ssubset_suppVec_of_leSign_ne {N : ℕ} {X Y : SignVec N}
    (h : LeSign X Y) (hne : X ≠ Y) : suppVec X ⊂ suppVec Y := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨suppVec_subset_of_leSign h, ?_⟩
  intro hs
  exact hne (eq_of_leSign_of_suppVec_eq h hs)

theorem leSign_negVec {N : ℕ} {X Y : SignVec N} (h : LeSign X Y) :
    LeSign (negVec X) (negVec Y) := by
  intro i hi
  simp only [negVec, ne_eq, Sign.negSign_eq_zero_iff] at hi
  simp only [negVec, h i hi]

/-! ### Boolean-Word Alternating Parity Lemma -/

/-- Boolean word of length `d` alternating `true, false, true, ...`. -/
def isPosAltWord {d : ℕ} (w : Fin d → Bool) : Bool :=
  decide (∀ i : Fin d, w i = decide (Even i.val))

/-- Boolean word of length `d` alternating `false, true, false, ...`. -/
def isNegAltWord {d : ℕ} (w : Fin d → Bool) : Bool :=
  decide (∀ i : Fin d, w i = decide (Odd i.val))

theorem isPosAltWord_not {d : ℕ} (w : Fin d → Bool) :
    isPosAltWord (fun i => !(w i)) = isNegAltWord w := by
  unfold isPosAltWord isNegAltWord
  rw [decide_eq_decide]
  refine forall_congr' fun i => ?_
  by_cases he : Even i.val
  · have ho : ¬ Odd i.val := Nat.not_odd_iff_even.mpr he
    cases hb : w i <;> simp [hb, he, ho]
  · have ho : Odd i.val := Nat.not_even_iff_odd.mp he
    cases hb : w i <;> simp [hb, he, ho]

theorem isNegAltWord_not {d : ℕ} (w : Fin d → Bool) :
    isNegAltWord (fun i => !(w i)) = isPosAltWord w := by
  have h := isPosAltWord_not (fun i => !(w i))
  simp only [Bool.not_not] at h
  exact h.symm

/-- Number of single-character deletions of `s : Fin (d + 1) → Bool` yielding a `PosAlt` word. -/
def posAltFaceCount : ∀ {d : ℕ}, (Fin (d + 1) → Bool) → ℕ
  | d, s => (Finset.univ.filter (fun j : Fin (d + 1) =>
      isPosAltWord (fun i : Fin d => s (j.succAbove i)) = true)).card

theorem posAltFaceCount_mod_two :
    ∀ (d : ℕ), 1 ≤ d → ∀ (s : Fin (d + 1) → Bool),
      posAltFaceCount s % 2 =
        if (isPosAltWord s || isNegAltWord s) then 1 else 0
  | 0, hd, _ => by omega
  | 1, _, s => by
    have h0 : ∀ b0 b1 : Bool,
        posAltFaceCount (![b0, b1]) % 2 =
          if (isPosAltWord (![b0, b1]) || isNegAltWord (![b0, b1])) then 1 else 0 := by
      intro b0 b1
      dsimp only [posAltFaceCount]
      rw [Finset.card_filter, Fin.sum_univ_two]
      cases b0 <;> cases b1 <;>
        simp [isPosAltWord, isNegAltWord, Fin.forall_fin_one, Fin.forall_fin_two]
    have hs : s = ![s 0, s 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hs]
    exact h0 (s 0) (s 1)
  | d + 2, _, s => by
    let m := d + 1
    have hm : 1 ≤ m := by omega
    let s' : Fin (m + 1) → Bool := fun i => s i.succ
    have hcard : posAltFaceCount s =
        (if isPosAltWord s' = true then 1 else 0) +
        (Finset.univ.filter (fun j' : Fin (m + 1) =>
          isPosAltWord (fun i : Fin (m + 1) => s (j'.succ.succAbove i)) = true)).card := by
      dsimp only [posAltFaceCount]
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      have h0_face : (fun i : Fin (m + 1) => s ((0 : Fin (m + 2)).succAbove i)) = s' := by
        funext i
        simp [s']
      rw [h0_face]
    have hPos_s : isPosAltWord s = true ↔ (s 0 = true ∧ isNegAltWord s' = true) := by
      simp only [isPosAltWord, isNegAltWord, decide_eq_true_iff]
      rw [Fin.forall_fin_succ]
      refine and_congr (by simp) (forall_congr' fun i => ?_)
      have hpar : decide (Even (i.val + 1)) = decide (Odd i.val) :=
        decide_eq_decide.mpr (by simp [Nat.even_add_one, Nat.not_even_iff_odd])
      simp only [s', Fin.val_succ, hpar]
    have hNeg_s : isNegAltWord s = true ↔ (s 0 = false ∧ isPosAltWord s' = true) := by
      simp only [isPosAltWord, isNegAltWord, decide_eq_true_iff]
      rw [Fin.forall_fin_succ]
      refine and_congr (by simp) (forall_congr' fun i => ?_)
      have hpar : decide (Odd (i.val + 1)) = decide (Even i.val) :=
        decide_eq_decide.mpr (by simp [Nat.odd_add_one, Nat.not_odd_iff_even])
      simp only [s', Fin.val_succ, hpar]
    have hsucc_face : ∀ j' : Fin (m + 1),
        (isPosAltWord (fun i : Fin (m + 1) => s (j'.succ.succAbove i)) = true) ↔
          (s 0 = true ∧ isPosAltWord (fun i : Fin m => !(s' (j'.succAbove i))) = true) := by
      intro j'
      rw [isPosAltWord_not]
      simp only [isPosAltWord, isNegAltWord, decide_eq_true_iff]
      rw [Fin.forall_fin_succ]
      refine and_congr ?_ (forall_congr' fun i => ?_)
      · rw [Fin.succ_succAbove_zero]
        simp
      · rw [Fin.succ_succAbove_succ]
        have hpar : decide (Even (i.val + 1)) = decide (Odd i.val) :=
          decide_eq_decide.mpr (by simp [Nat.even_add_one, Nat.not_even_iff_odd])
        simp only [s', Fin.val_succ, hpar]
    cases hs0 : s 0
    · have hsec : (Finset.univ.filter (fun j' : Fin (m + 1) =>
          isPosAltWord (fun i : Fin (m + 1) => s (j'.succ.succAbove i)) = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j' _ hbad
        rw [hsucc_face, hs0] at hbad
        exact Bool.noConfusion hbad.1
      have hP : isPosAltWord s = false := by
        cases hp : isPosAltWord s
        · rfl
        · rw [hPos_s, hs0] at hp
          exact Bool.noConfusion hp.1
      rw [hcard, hsec, Nat.add_zero, hP, Bool.false_or]
      cases hPs' : isPosAltWord s'
      · have hN : isNegAltWord s = false := by
          cases hn : isNegAltWord s
          · rfl
          · rw [hNeg_s, hPs'] at hn
            exact Bool.noConfusion hn.2
        simp [hN]
      · have hN : isNegAltWord s = true := hNeg_s.mpr ⟨hs0, hPs'⟩
        simp [hN]
    · have hsec : (Finset.univ.filter (fun j' : Fin (m + 1) =>
          isPosAltWord (fun i : Fin (m + 1) => s (j'.succ.succAbove i)) = true)).card =
          posAltFaceCount (fun i => !(s' i)) := by
        dsimp only [posAltFaceCount]
        congr 1
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [hsucc_face, hs0]
      have hIH := posAltFaceCount_mod_two m hm (fun i => !(s' i))
      rw [isPosAltWord_not, isNegAltWord_not] at hIH
      have hN : isNegAltWord s = false := by
        cases hn : isNegAltWord s
        · rfl
        · rw [hNeg_s, hs0] at hn
          exact Bool.noConfusion hn.1
      rw [hcard, hsec, hN, Bool.or_false]
      cases hPs' : isPosAltWord s'
      · cases hNs' : isNegAltWord s'
        · have hP : isPosAltWord s = false := by
            cases hp : isPosAltWord s
            · rfl
            · rw [hPos_s, hNs'] at hp
              exact Bool.noConfusion hp.2
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hP]
          simp only [hNs', hPs', Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hIH
          exact hIH
        · have hP : isPosAltWord s = true := hPos_s.mpr ⟨hs0, hNs'⟩
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hP]
          simp only [hNs', hPs', Bool.true_or, ↓reduceIte] at hIH
          exact hIH
      · have hNs' : isNegAltWord s' = false := by
          cases hn : isNegAltWord s'
          · rfl
          · simp only [isPosAltWord, isNegAltWord, decide_eq_true_iff] at hPs' hn
            have h01 := (hPs' ⟨0, by omega⟩).symm.trans (hn ⟨0, by omega⟩)
            simp at h01
        have hP : isPosAltWord s = false := by
          cases hp : isPosAltWord s
          · rfl
          · rw [hPos_s, hNs'] at hp
            exact Bool.noConfusion hp.2
        simp only [↓reduceIte, hP, Bool.false_eq_true]
        simp only [hNs', hPs', Bool.false_or, ↓reduceIte] at hIH
        omega

/-! ### Chains on `{0, ..., m - 1}` in `SignVec N` -/

/-- Predicate that `C : Fin k → SignVec N` is a strict chain of nonempty signed vectors
supported on coordinates `< m`. -/
def IsChain {N : ℕ} (m k : ℕ) (C : Fin k → SignVec N) : Prop :=
  (∀ r : Fin k, ∀ i : Fin N, m ≤ i.val → C r i = .zero) ∧
  (∀ r : Fin k, suppVec (C r) ≠ ∅) ∧
  (∀ r₁ r₂ : Fin k, r₁ < r₂ → LeSign (C r₁) (C r₂) ∧ C r₁ ≠ C r₂)

instance instDecidableIsChain {N : ℕ} (m k : ℕ) (C : Fin k → SignVec N) :
    Decidable (IsChain m k C) := by
  unfold IsChain
  infer_instance

/-- Type of `k`-chains supported on coordinates `< m` in `SignVec N`. -/
abbrev Chain (N m k : ℕ) : Type := {C : Fin k → SignVec N // IsChain m k C}

/-- Negating every vector in a chain gives a chain. -/
def negChain {N m k : ℕ} (C : Chain N m k) : Chain N m k :=
  ⟨fun r => negVec (C.val r), by
    rcases C.property with ⟨hdom, hne, hlt⟩
    refine ⟨fun r i hi => ?_, fun r => ?_, fun r₁ r₂ hr => ?_⟩
    · simp [negVec, hdom r i hi, Sign.negSign]
    · simpa using hne r
    · refine ⟨leSign_negVec (hlt r₁ r₂ hr).1, ?_⟩
      intro heq
      exact (hlt r₁ r₂ hr).2 (negVec_injective N heq)⟩

@[simp] theorem negChain_negChain {N m k : ℕ} (C : Chain N m k) :
    negChain (negChain C) = C := by
  apply Subtype.ext
  funext r
  exact negVec_negVec (C.val r)

theorem suppVec_subset_range {N m k : ℕ} (C : Chain N m k) (r : Fin k) :
    suppVec (C.val r) ⊆ Finset.univ.filter (fun i : Fin N => i.val < m) := by
  intro i hi
  rw [mem_suppVec] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hge
  exact hi (C.property.1 r i (not_lt.mp hge))

theorem card_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
  have hbij : (Finset.univ.filter (fun i : Fin N => i.val < m)) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [hbij, Finset.card_map, Finset.card_fin]

theorem card_fin_lt {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i < j)).card = j.val := by
  simp only [Fin.lt_def]
  exact card_filter_lt (le_of_lt j.isLt)

theorem suppVec_card_strictMono {N m k : ℕ} (C : Chain N m k) :
    StrictMono (fun r : Fin k => (suppVec (C.val r)).card) := by
  intro r₁ r₂ hr
  have hlt := C.property.2.2 r₁ r₂ hr
  exact Finset.card_lt_card (ssubset_suppVec_of_leSign_ne hlt.1 hlt.2)

theorem suppVec_card_ge {N m k : ℕ} (C : Chain N m k) (r : Fin k) :
    r.val + 1 ≤ (suppVec (C.val r)).card := by
  obtain ⟨rv, hrv⟩ := r
  induction rv with
  | zero =>
    have hne := C.property.2.1 ⟨0, hrv⟩
    exact Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hne)
  | succ n ih =>
    have hn : n < k := Nat.lt_of_succ_lt hrv
    have hstep : (suppVec (C.val ⟨n, hn⟩)).card < (suppVec (C.val ⟨n + 1, hrv⟩)).card :=
      suppVec_card_strictMono C (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    have h1 := ih hn
    simp only at h1 ⊢
    omega

/-- In a full `m`-flag on `< m` (`m ≤ N`), the `r`-th vector has support cardinality `r + 1`. -/
theorem flag_suppVec_card {N m : ℕ} (hm : m ≤ N) (C : Chain N m m) (r : Fin m) :
    (suppVec (C.val r)).card = r.val + 1 := by
  have h_upper : ∀ q : ℕ, (hq : r.val + q < m) →
      (suppVec (C.val r)).card + q ≤ (suppVec (C.val ⟨r.val + q, hq⟩)).card := by
    intro q
    induction q with
    | zero =>
      intro _
      simp
    | succ q' ih =>
      intro hq
      have hq' : r.val + q' < m := by omega
      have h1 := ih hq'
      have h2 : (suppVec (C.val ⟨r.val + q', hq'⟩)).card <
          (suppVec (C.val ⟨r.val + (q' + 1), hq⟩)).card :=
        suppVec_card_strictMono C (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hlast_lt : r.val + (m - 1 - r.val) < m := by omega
  have hup := h_upper (m - 1 - r.val) hlast_lt
  have hsub := Finset.card_le_card (suppVec_subset_range C ⟨r.val + (m - 1 - r.val), hlast_lt⟩)
  rw [card_filter_lt hm] at hsub
  have hge := suppVec_card_ge C r
  omega

/-- For a full `(d + 1)`-flag on `< d + 1`, the top vector has full support `{i | i.val < d + 1}`. -/
theorem flag_top_suppVec {N d : ℕ} (hd : d + 1 ≤ N) (σ : Chain N (d + 1) (d + 1)) :
    suppVec (σ.val ⟨d, Nat.lt_succ_self d⟩) =
      Finset.univ.filter (fun i : Fin N => i.val < d + 1) := by
  apply Finset.eq_of_subset_of_card_le (suppVec_subset_range σ _)
  rw [card_filter_lt hd, flag_suppVec_card hd σ ⟨d, Nat.lt_succ_self d⟩]

theorem flag_top_coord_ne_zero {N d : ℕ} (hd : d + 1 ≤ N) (σ : Chain N (d + 1) (d + 1)) :
    σ.val ⟨d, Nat.lt_succ_self d⟩ ⟨d, by omega⟩ ≠ .zero := by
  rw [← mem_suppVec, flag_top_suppVec hd σ]
  simp

/-- Deleting vertex `idx` from a `(k + 1)`-chain produces a `k`-chain. -/
def chainFace {N m k : ℕ} (σ : Chain N m (k + 1)) (idx : Fin (k + 1)) : Chain N m k :=
  ⟨fun r => σ.val (idx.succAbove r), by
    rcases σ.property with ⟨hdom, hne, hlt⟩
    refine ⟨fun r i hi => hdom _ i hi, fun r => hne _, fun r₁ r₂ hr => ?_⟩
    exact hlt _ _ (Fin.succAbove_lt_succAbove_iff.mpr hr)⟩

/-- For a full `(d + 1)`-flag `σ`, `idx ↦ chainFace σ idx` is injective. -/
theorem chainFace_injective {N d : ℕ} (hd : d + 1 ≤ N) (σ : Chain N (d + 1) (d + 1)) :
    Function.Injective (chainFace σ) := by
  have hlt_ne : ∀ idx₁ idx₂ : Fin (d + 1), idx₁ < idx₂ → chainFace σ idx₁ ≠ chainFace σ idx₂ := by
    intro idx₁ idx₂ hlt heq
    have hlt_val : idx₁.val < idx₂.val := Fin.lt_def.mp hlt
    have h1 : idx₁.val < d := by
      have := idx₂.isLt
      omega
    let r : Fin d := ⟨idx₁.val, h1⟩
    have hvec : (chainFace σ idx₁).val r = (chainFace σ idx₂).val r := by rw [heq]
    have hc := congrArg (fun X => (suppVec X).card) hvec
    simp only [chainFace, flag_suppVec_card hd σ] at hc
    have ha1 : idx₁.succAbove r = r.succ := by
      rw [Fin.succAbove_of_le_castSucc]
      simp [r]
    have ha2 : idx₂.succAbove r = r.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      simp [Fin.lt_def, r, hlt_val]
    rw [ha1, ha2] at hc
    simp [r] at hc
  intro idx₁ idx₂ heq
  rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_ne idx₁ idx₂ hlt)
  · rfl
  · exact absurd heq.symm (hlt_ne idx₂ idx₁ hgt)

/-- Embedding an equatorial `d`-flag `Chain N d d` into `Chain N (d + 1) d`. -/
def embedEquator {N d : ℕ} (τ : Chain N d d) : Chain N (d + 1) d :=
  ⟨τ.val, by
    rcases τ.property with ⟨hdom, hne, hlt⟩
    exact ⟨fun r i hi => hdom r i (by omega), hne, hlt⟩⟩

theorem embedEquator_injective {N d : ℕ} :
    Function.Injective (@embedEquator N d) := by
  intro τ₁ τ₂ h
  apply Subtype.ext
  exact congrArg (fun x : Chain N (d + 1) d => x.val) h

/-- Predicate identifying when `τ : Chain N (d + 1) d` lies on the equator `Chain N d d`. -/
def IsEquatorial {N d : ℕ} (τ : Chain N (d + 1) d) : Prop :=
  ∀ r : Fin d, ∀ i : Fin N, d ≤ i.val → τ.val r i = .zero

instance instDecidableIsEquatorial {N d : ℕ} (τ : Chain N (d + 1) d) :
    Decidable (IsEquatorial τ) := by
  unfold IsEquatorial
  infer_instance

theorem isEquatorial_iff_exists_embed {N d : ℕ} (τ : Chain N (d + 1) d) :
    IsEquatorial τ ↔ ∃ τ₀ : Chain N d d, embedEquator τ₀ = τ := by
  constructor
  · intro h
    exact ⟨⟨τ.val, ⟨h, τ.property.2.1, τ.property.2.2⟩⟩, rfl⟩
  · rintro ⟨τ₀, rfl⟩
    exact τ₀.property.1

/-! ### Hemisphere Extension Parity: Every `τ : Chain N (d + 1) d` has an ODD number of extensions
in `U_d⁺` iff `IsEquatorial τ`! -/

/-- Upper hemisphere `U_d⁺` of `(d + 1)`-flags on `< d + 1` with `(d)`-th coordinate `.pos`. -/
def upperHemisphere (N d : ℕ) (hd : d + 1 ≤ N) : Finset (Chain N (d + 1) (d + 1)) :=
  Finset.univ.filter (fun σ => σ.val ⟨d, Nat.lt_succ_self d⟩ ⟨d, by omega⟩ = .pos)

/-- Helper constructing a vector with prescribed support `S ⊆ suppVec Y` matching `Y` on `S`. -/
def restrictVec {N : ℕ} (Y : SignVec N) (S : Finset (Fin N)) : SignVec N :=
  fun i => if i ∈ S then Y i else .zero

theorem suppVec_restrictVec {N : ℕ} (Y : SignVec N) (S : Finset (Fin N))
    (hS : S ⊆ suppVec Y) : suppVec (restrictVec Y S) = S := by
  ext i
  simp only [mem_suppVec, restrictVec]
  by_cases hi : i ∈ S
  · have hY : Y i ≠ .zero := (mem_suppVec Y i).mp (hS hi)
    simp [hi, hY]
  · simp [hi]

theorem leSign_restrictVec_right {N : ℕ} (Y : SignVec N) (S : Finset (Fin N)) :
    LeSign (restrictVec Y S) Y := by
  intro i hi
  simp only [restrictVec] at hi ⊢
  by_cases hmem : i ∈ S
  · simp [hmem]
  · simp [hmem] at hi

theorem leSign_restrictVec_left {N : ℕ} {X Y : SignVec N} (S : Finset (Fin N))
    (hXY : LeSign X Y) (hS : suppVec X ⊆ S) :
    LeSign X (restrictVec Y S) := by
  intro i hi
  have hmem : i ∈ S := hS ((mem_suppVec X i).mpr hi)
  simp [restrictVec, hmem, hXY i hi]

/-- Updating a single zero coordinate `j` of `X` to sign `s`. -/
def extendVec {N : ℕ} (X : SignVec N) (j : Fin N) (s : Sign) : SignVec N :=
  fun i => if i = j then s else X i

theorem suppVec_extendVec {N : ℕ} (X : SignVec N) (j : Fin N) (s : Sign)
    (hj : j ∉ suppVec X) (hs : s ≠ .zero) :
    suppVec (extendVec X j s) = insert j (suppVec X) := by
  ext i
  simp only [mem_suppVec, extendVec, Finset.mem_insert]
  by_cases hij : i = j
  · subst hij
    simp [hs]
  · simp [hij]

theorem leSign_extendVec {N : ℕ} (X : SignVec N) (j : Fin N) (s : Sign)
    (hj : j ∉ suppVec X) :
    LeSign X (extendVec X j s) := by
  intro i hi
  have hne : i ≠ j := by
    intro heq
    subst heq
    exact hj ((mem_suppVec X i).mpr hi)
  simp [extendVec, hne]

/-- Inserting a single vector `Z` at position `idx : Fin (d + 1)` into `τ : Fin d → SignVec N`. -/
def insertAtVec {N d : ℕ} (idx : Fin (d + 1)) (Z : SignVec N) (τ : Fin d → SignVec N) :
    Fin (d + 1) → SignVec N :=
  idx.insertNth Z τ

@[simp] theorem insertAtVec_succAbove {N d : ℕ} (idx : Fin (d + 1)) (Z : SignVec N)
    (τ : Fin d → SignVec N) (r : Fin d) :
    insertAtVec idx Z τ (idx.succAbove r) = τ r := by
  simp [insertAtVec]

@[simp] theorem insertAtVec_self {N d : ℕ} (idx : Fin (d + 1)) (Z : SignVec N)
    (τ : Fin d → SignVec N) :
    insertAtVec idx Z τ idx = Z := by
  simp [insertAtVec]

/-- For a card-2 finset `T`, `T.filter (· ≠ a)` when `T = {a, b}` (`a ≠ b`), or explicit
2-element enumeration of `{S : Finset α | A ⊂ S ∧ S ⊂ B}` when `B.card = A.card + 2` and `A ⊆ B`. -/
theorem card_intermediate_finsets {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (hcard : B.card = A.card + 2) :
    (B.powerset.filter (fun S => A ⊂ S ∧ S ⊂ B)).card = 2 := by
  have hdiff : (B \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset hAB]
    omega
  rw [Finset.card_eq_two] at hdiff
  rcases hdiff with ⟨a, b, hab, hBA⟩
  have haB : a ∈ B := (Finset.mem_sdiff.mp (by rw [hBA]; simp)).1
  have haA : a ∉ A := (Finset.mem_sdiff.mp (by rw [hBA]; simp)).2
  have hbB : b ∈ B := (Finset.mem_sdiff.mp (by rw [hBA]; simp)).1
  have hbA : b ∉ A := (Finset.mem_sdiff.mp (by rw [hBA]; simp)).2
  have hB_eq : B = insert a (insert b A) := by
    ext x
    have hx : x ∈ B \ A ↔ x = a ∨ x = b := by
      rw [hBA]
      simp
    by_cases hxA : x ∈ A
    · simp [hxA, hAB hxA]
    · simp only [Finset.mem_sdiff, hxA, not_false_eq_true, and_true] at hx
      simp [hxA, hx]
  have hfilt : B.powerset.filter (fun S => A ⊂ S ∧ S ⊂ B) = {insert a A, insert b A} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hSB, hAS, hSB_ss⟩
      have hex : ∃ x ∈ S, x ∉ A := Finset.exists_of_ssubset hAS
      rcases hex with ⟨x, hxS, hxA⟩
      have hxBA : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hSB hxS, hxA⟩
      rw [hBA] at hxBA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxBA
      rcases hxBA with hxa | hxb
      · subst hxa
        left
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          by_cases hyA : y ∈ A
          · exact Finset.mem_insert_of_mem hyA
          · have hyBA : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hSB hy, hyA⟩
            rw [hBA] at hyBA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyBA
            rcases hyBA with hya | hyb
            · rw [hya]; exact Finset.mem_insert_self x A
            · exfalso
              subst hyb
              apply hSB_ss.2
              rw [hB_eq]
              intro z hz
              simp only [Finset.mem_insert] at hz
              rcases hz with rfl | rfl | hzA
              · exact hxS
              · exact hy
              · exact hAS.1 hzA
        · rw [Finset.card_insert_of_notMem haA]
          have := Finset.card_lt_card hAS
          omega
      · subst hxb
        right
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          by_cases hyA : y ∈ A
          · exact Finset.mem_insert_of_mem hyA
          · have hyBA : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hSB hy, hyA⟩
            rw [hBA] at hyBA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyBA
            rcases hyBA with hya | hyb
            · exfalso
              subst hya
              apply hSB_ss.2
              rw [hB_eq]
              intro z hz
              simp only [Finset.mem_insert] at hz
              rcases hz with rfl | rfl | hzA
              · exact hy
              · exact hxS
              · exact hAS.1 hzA
            · rw [hyb]; exact Finset.mem_insert_self x A
        · rw [Finset.card_insert_of_notMem hbA]
          have := Finset.card_lt_card hAS
          omega
    · rintro (rfl | rfl)
      · refine ⟨Finset.insert_subset_iff.mpr ⟨haB, hAB⟩, ?_, ?_⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_insert a A, fun h => haA (h ▸ Finset.mem_insert_self a A)⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.insert_subset_iff.mpr ⟨haB, hAB⟩, fun h => ?_⟩
          have : b ∈ insert a A := h ▸ hbB
          simp [hab.symm, hbA] at this
      · refine ⟨Finset.insert_subset_iff.mpr ⟨hbB, hAB⟩, ?_, ?_⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_insert b A, fun h => hbA (h ▸ Finset.mem_insert_self b A)⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hbB, hAB⟩, fun h => ?_⟩
          have : a ∈ insert b A := h ▸ haB
          simp [hab, haA] at this
  rw [hfilt, Finset.card_pair]
  intro heq
  have : a ∈ insert b A := heq ▸ Finset.mem_insert_self a A
  simp [hab, haA] at this

/-- If `1 ≤ f 0 < f 1 < ... < f (d - 1) ≤ d + 1` (`d ≥ 1`), there is a gap either at `0`
(`f 0 = 2`), between `r` and `r + 1`, or at the top (`f (d - 1) = d`). -/
theorem find_support_gap {d : ℕ} (hd : 1 ≤ d) (f : Fin d → ℕ)
    (hpos : 1 ≤ f ⟨0, hd⟩) (hmono : StrictMono f) (hub : ∀ r : Fin d, f r ≤ d + 1) :
    (f ⟨0, hd⟩ = 2 ∧ ∀ r : Fin d, f r = r.val + 2) ∨
    (f ⟨d - 1, by omega⟩ = d ∧ ∀ r : Fin d, f r = r.val + 1) ∨
    (∃ k : ℕ, ∃ hk : k + 1 < d,
      f ⟨k, by omega⟩ = k + 1 ∧ f ⟨k + 1, hk⟩ = k + 3 ∧ f ⟨d - 1, by omega⟩ = d + 1) := by
  have hge : ∀ r : Fin d, r.val + 1 ≤ f r := by
    intro ⟨rv, hrv⟩
    induction rv with
    | zero => simpa using hpos
    | succ n ih =>
      have hn : n < d := by omega
      have h1 : n + 1 ≤ f ⟨n, hn⟩ := ih hn
      have h2 : f ⟨n, hn⟩ < f ⟨n + 1, hrv⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
      simp only
      omega
  have hle : ∀ r : Fin d, f r ≤ r.val + 2 := by
    intro r
    have hstep : ∀ q : ℕ, (hq : r.val + q < d) → f r + q ≤ f ⟨r.val + q, hq⟩ := by
      intro q
      induction q with
      | zero => intro _; simp
      | succ q' ih =>
        intro hq
        have hq' : r.val + q' < d := by omega
        have h1 := ih hq'
        have h2 : f ⟨r.val + q', hq'⟩ < f ⟨r.val + (q' + 1), hq⟩ :=
          hmono (Fin.mk_lt_mk.mpr (by omega))
        omega
    have htop : r.val + (d - 1 - r.val) < d := by omega
    have h1 := hstep (d - 1 - r.val) htop
    have h2 := hub ⟨r.val + (d - 1 - r.val), htop⟩
    omega
  by_cases h0 : f ⟨0, hd⟩ = 2
  · left
    refine ⟨h0, fun r => ?_⟩
    have hstep : ∀ q : ℕ, (hq : q < d) → q + 2 ≤ f ⟨q, hq⟩ := by
      intro q
      induction q with
      | zero => intro _; omega
      | succ q' ih =>
        intro hq
        have hq' : q' < d := by omega
        have h1 := ih hq'
        have h2 : f ⟨q', hq'⟩ < f ⟨q' + 1, hq⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
        omega
    have h1 : r.val + 2 ≤ f r := hstep r.val r.isLt
    have h2 := hle r
    omega
  · by_cases htop : f ⟨d - 1, by omega⟩ = d
    · right; left
      refine ⟨htop, fun r => ?_⟩
      have hstep : ∀ q : ℕ, (hq : r.val + q < d) → f r + q ≤ f ⟨r.val + q, hq⟩ := by
        intro q
        induction q with
        | zero => intro _; simp
        | succ q' ih =>
          intro hq
          have hq' : r.val + q' < d := by omega
          have h1 := ih hq'
          have h2 : f ⟨r.val + q', hq'⟩ < f ⟨r.val + (q' + 1), hq⟩ :=
            hmono (Fin.mk_lt_mk.mpr (by omega))
          omega
      have ht : r.val + (d - 1 - r.val) < d := by omega
      have h1 := hstep (d - 1 - r.val) ht
      have hteq : (⟨r.val + (d - 1 - r.val), ht⟩ : Fin d) = ⟨d - 1, by omega⟩ := by
        ext; simp; omega
      rw [hteq, htop] at h1
      have := hge r
      omega
    · right; right
      have hf0 : f ⟨0, hd⟩ = 1 := by
        have h1 : 1 ≤ f ⟨0, hd⟩ := hpos
        have h2 : f ⟨0, hd⟩ ≤ 2 := hle ⟨0, hd⟩
        omega
      have hfd : f ⟨d - 1, by omega⟩ = d + 1 := by
        have h1 : (d - 1) + 1 ≤ f ⟨d - 1, by omega⟩ := hge ⟨d - 1, by omega⟩
        have h2 : f ⟨d - 1, by omega⟩ ≤ (d - 1) + 2 := hle ⟨d - 1, by omega⟩
        omega
      let S := (Finset.univ : Finset (Fin d)).filter (fun r => f r = r.val + 1)
      have hSne : S.Nonempty := ⟨⟨0, hd⟩, by simp [S, hf0]⟩
      let rmax := S.max' hSne
      have hrmax_mem : rmax ∈ S := Finset.max'_mem S hSne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrmax_mem
      have hrmax_lt : rmax.val + 1 < d := by
        by_contra hge_d
        have heq : rmax = ⟨d - 1, by omega⟩ := by ext; simp; omega
        rw [heq, hfd] at hrmax_mem
        omega
      refine ⟨rmax.val, hrmax_lt, ?_, ?_, hfd⟩
      · exact hrmax_mem
      · have hnot : (⟨rmax.val + 1, hrmax_lt⟩ : Fin d) ∉ S := by
          intro hmem
          have hle_max : (⟨rmax.val + 1, hrmax_lt⟩ : Fin d) ≤ rmax :=
            Finset.le_max' S _ hmem
          rw [Fin.le_iff_val_le_val] at hle_max
          simp only at hle_max
          omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have h1 : (rmax.val + 1) + 1 ≤ f ⟨rmax.val + 1, hrmax_lt⟩ := hge ⟨rmax.val + 1, hrmax_lt⟩
        have h2 : f ⟨rmax.val + 1, hrmax_lt⟩ ≤ (rmax.val + 1) + 2 := hle ⟨rmax.val + 1, hrmax_lt⟩
        omega

@[simp] theorem last_succAbove_eq {d : ℕ} (r : Fin d) :
    (Fin.last d).succAbove r = r.castSucc :=
  Fin.succAbove_of_castSucc_lt (Fin.last d) r (Fin.castSucc_lt_last r)

/-- Core geometric parity lemma: for any `d ≥ 1` (`d + 1 ≤ N`) and any `d`-chain `τ` on `< d + 1`,
the number of `(σ, idx) ∈ U_d⁺ × Fin (d + 1)` with `chainFace σ idx = τ` is `1 (mod 2)` iff
`IsEquatorial τ`, and `0 (mod 2)` otherwise! -/
theorem upperHemisphere_incidence_mod_two {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d + 1 ≤ N)
    (τ : Chain N (d + 1) d) :
    (((upperHemisphere N d hdN) ×ˢ (Finset.univ : Finset (Fin (d + 1)))).filter
      (fun p => chainFace p.1 p.2 = τ)).card % 2 =
      if IsEquatorial τ then 1 else 0 := by
  let P := ((upperHemisphere N d hdN) ×ˢ (Finset.univ : Finset (Fin (d + 1)))).filter
    (fun p => chainFace p.1 p.2 = τ)
  change P.card % 2 = if IsEquatorial τ then 1 else 0
  let f : Fin d → ℕ := fun r => (suppVec (τ.val r)).card
  have hf_pos : 1 ≤ f ⟨0, hd1⟩ := suppVec_card_ge τ ⟨0, hd1⟩
  have hf_mono : StrictMono f := suppVec_card_strictMono τ
  have hf_ub : ∀ r : Fin d, f r ≤ d + 1 := by
    intro r
    have hsub := Finset.card_le_card (suppVec_subset_range τ r)
    rwa [card_filter_lt hdN] at hsub
  rcases find_support_gap hd1 f hf_pos hf_mono hf_ub with ⟨hf0, hfall⟩ | ⟨hftop, hfall⟩ | ⟨k, hk, hfk, hfk1, hftop⟩
  · -- Case 1: Gap at index 0 (`|supp(τ 0)| = 2`, `|supp(τ (d-1))| = d + 1`)
    have hnot_eq : ¬ IsEquatorial τ := by
      intro heq
      have hsub : suppVec (τ.val ⟨d - 1, by omega⟩) ⊆ Finset.univ.filter (fun i : Fin N => i.val < d) := by
        intro i hi
        rw [mem_suppVec] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hi (heq _ i (not_lt.mp hge))
      have hle := Finset.card_le_card hsub
      rw [card_filter_lt (by omega : d ≤ N)] at hle
      have hfd := hfall ⟨d - 1, by omega⟩
      dsimp only [f] at hfd
      omega
    simp only [hnot_eq, ↓reduceIte]
    have hidx0 : ∀ p ∈ P, p.2 = 0 := by
      intro ⟨σ, idx⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      by_contra hne0
      have hpos_idx : 0 < idx.val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have h0 : (chainFace σ idx).val ⟨0, hd1⟩ = σ.val ⟨0, by omega⟩ := by
        simp only [chainFace]
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · simp [Fin.lt_def, hpos_idx]
      rw [hp.2] at h0
      have hc := congrArg (fun X => (suppVec X).card) h0
      rw [flag_suppVec_card hdN σ ⟨0, by omega⟩] at hc
      dsimp only [f] at hf0
      simp only at hc
      omega
    by_cases hsign : τ.val ⟨d - 1, by omega⟩ ⟨d, by omega⟩ = .pos
    · let B := suppVec (τ.val ⟨0, hd1⟩)
      let S_mid := B.powerset.filter (fun S => (∅ : Finset (Fin N)) ⊂ S ∧ S ⊂ B)
      have hS_card : S_mid.card = 2 := by
        apply card_intermediate_finsets (Finset.empty_subset B)
        dsimp only [B, f] at hf0 ⊢
        simp [hf0]
      have hP_card : P.card = S_mid.card := by
        apply Finset.card_bij (fun p _ => suppVec (p.1.val 0))
        · intro ⟨σ, idx⟩ hp
          have hidx := hidx0 ⟨σ, idx⟩ hp
          subst hidx
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          have h1 : σ.val ⟨1, by omega⟩ = τ.val ⟨0, hd1⟩ := by
            have := congrFun (congrArg Subtype.val hp.2) ⟨0, hd1⟩
            simpa [chainFace] using this
          have h01_lt : (0 : Fin (d + 1)) < ⟨1, by omega⟩ := by
            simp [Fin.lt_def]
          have hlt := σ.property.2.2 0 ⟨1, by omega⟩ h01_lt
          have hss := ssubset_suppVec_of_leSign_ne hlt.1 hlt.2
          rw [h1] at hss
          simp only [S_mid, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨hss.1, ?_, hss⟩
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.empty_subset _, Ne.symm (σ.property.2.1 0)⟩
        · intro ⟨σ₁, idx₁⟩ hp₁ ⟨σ₂, idx₂⟩ hp₂ hS
          have hi1 := hidx0 _ hp₁; have hi2 := hidx0 _ hp₂
          subst hi1; subst hi2
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
          refine Prod.ext ?_ rfl
          apply Subtype.ext
          funext r
          cases r using Fin.cases with
          | zero =>
            have h1 : σ₁.val ⟨1, by omega⟩ = τ.val ⟨0, hd1⟩ := by
              have := congrFun (congrArg Subtype.val hp₁.2) ⟨0, hd1⟩
              simpa [chainFace] using this
            have h2 : σ₂.val ⟨1, by omega⟩ = τ.val ⟨0, hd1⟩ := by
              have := congrFun (congrArg Subtype.val hp₂.2) ⟨0, hd1⟩
              simpa [chainFace] using this
            have h01_lt : (0 : Fin (d + 1)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
            have hle1 := (σ₁.property.2.2 0 ⟨1, by omega⟩ h01_lt).1
            have hle2 := (σ₂.property.2.2 0 ⟨1, by omega⟩ h01_lt).1
            rw [h1] at hle1; rw [h2] at hle2
            funext i
            by_cases hi : i ∈ suppVec (σ₁.val 0)
            · have hi1' : σ₁.val 0 i ≠ .zero := (mem_suppVec _ _).mp hi
              have hi2' : σ₂.val 0 i ≠ .zero := (mem_suppVec _ _).mp (hS ▸ hi)
              rw [hle1 i hi1', hle2 i hi2']
            · have hz1 : σ₁.val 0 i = .zero := by
                by_contra hne; exact hi ((mem_suppVec _ _).mpr hne)
              have hz2 : σ₂.val 0 i = .zero := by
                by_contra hne; exact hi (hS ▸ (mem_suppVec _ _).mpr hne)
              rw [hz1, hz2]
          | succ r' =>
            have h1 := congrFun (congrArg Subtype.val hp₁.2) r'
            have h2 := congrFun (congrArg Subtype.val hp₂.2) r'
            simpa [chainFace] using h1.trans h2.symm
        · intro S hS
          simp only [S_mid, Finset.mem_filter, Finset.mem_powerset] at hS
          rcases hS with ⟨hSB, hEmpS, hSSB⟩
          let Z := restrictVec (τ.val ⟨0, hd1⟩) S
          have hZ_supp : suppVec Z = S := suppVec_restrictVec _ S hSB
          have hZ_ne : suppVec Z ≠ ∅ := by
            rw [hZ_supp]
            exact Ne.symm hEmpS.ne
          have hZ_le0 : LeSign Z (τ.val ⟨0, hd1⟩) := leSign_restrictVec_right _ S
          have hZ_ne0 : Z ≠ τ.val ⟨0, hd1⟩ := by
            intro heq
            have := congrArg suppVec heq
            rw [hZ_supp] at this
            exact hSSB.ne this
          let vec : Fin (d + 1) → SignVec N := Fin.cons Z τ.val
          have hchain : IsChain (d + 1) (d + 1) vec := by
            refine ⟨?_, ?_, ?_⟩
            · intro r i hi
              cases r using Fin.cases with
              | zero =>
                simp only [vec, Fin.cons_zero, Z, restrictVec]
                split_ifs with hmem
                · exact τ.property.1 ⟨0, hd1⟩ i hi
                · rfl
              | succ r' => exact τ.property.1 r' i hi
            · intro r
              cases r using Fin.cases with
              | zero => simpa [vec] using hZ_ne
              | succ r' => exact τ.property.2.1 r'
            · intro r₁ r₂ hr
              cases r₁ using Fin.cases with
              | zero =>
                cases r₂ using Fin.cases with
                | zero => exact absurd hr (lt_irrefl _)
                | succ r₂' =>
                  simp only [vec, Fin.cons_zero, Fin.cons_succ]
                  by_cases hr2 : r₂' = ⟨0, hd1⟩
                  · rw [hr2]
                    exact ⟨hZ_le0, hZ_ne0⟩
                  · have h0lt : (⟨0, hd1⟩ : Fin d) < r₂' :=
                      Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (fun h => hr2 (Fin.ext h)))
                    have htr := τ.property.2.2 ⟨0, hd1⟩ r₂' h0lt
                    refine ⟨leSign_trans hZ_le0 htr.1, ?_⟩
                    intro heq
                    have hss := ssubset_suppVec_of_leSign_ne htr.1 htr.2
                    have hssZ : suppVec Z ⊂ suppVec (τ.val ⟨0, hd1⟩) := by
                      rwa [hZ_supp]
                    exact (hssZ.trans hss).ne (congrArg suppVec heq)
              | succ r₁' =>
                cases r₂ using Fin.cases with
                | zero => exact absurd hr (Nat.not_lt_zero _)
                | succ r₂' =>
                  simp only [vec, Fin.cons_succ]
                  exact τ.property.2.2 r₁' r₂' (Fin.succ_lt_succ_iff.mp hr)
          let σ : Chain N (d + 1) (d + 1) := ⟨vec, hchain⟩
          refine ⟨(σ, 0), ?_, hZ_supp⟩
          simp only [P, upperHemisphere, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true]
          refine ⟨?_, ?_⟩
          · have hd_lt : d - 1 < d := by omega
            have hd_eq : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) =
                (⟨d - 1, hd_lt⟩ : Fin d).succ := by ext; simp; omega
            have hvec_succ : σ.val (⟨d - 1, hd_lt⟩ : Fin d).succ = τ.val ⟨d - 1, hd_lt⟩ := by
              simp only [σ, vec, Fin.cons_succ]
            exact ⟨trivial, by rw [hd_eq, hvec_succ]; exact hsign⟩
          · apply Subtype.ext
            funext r
            simp [chainFace, σ, vec]
      rw [hP_card, hS_card]
    · have hP0 : P.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨σ, idx⟩ hp hface
        have hmemP : (σ, idx) ∈ P := Finset.mem_filter.mpr ⟨hp, hface⟩
        have hidx := hidx0 _ hmemP
        subst hidx
        simp only [upperHemisphere, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hp
        have h1 := congrFun (congrArg Subtype.val hface) ⟨d - 1, by omega⟩
        simp only [chainFace, Fin.succAbove_zero] at h1
        have hd_eq : (⟨d - 1, by omega⟩ : Fin d).succ = ⟨d, Nat.lt_succ_self d⟩ := by
          ext; simp; omega
        rw [hd_eq] at h1
        rw [h1] at hp
        exact hsign hp
      rw [hP0]
  · -- Case 2: Gap at the top (`idx = d`, `|supp(τ r)| = r + 1` for all `r : Fin d`)
    have hidxd : ∀ p ∈ P, p.2 = ⟨d, Nat.lt_succ_self d⟩ := by
      intro ⟨σ, idx⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      by_contra hne
      have hne_val : idx.val ≠ d := fun h => hne (Fin.ext h)
      have hlt_d : idx.val < d := by
        have := idx.isLt
        omega
      let r : Fin d := ⟨idx.val, hlt_d⟩
      have ha : idx.succAbove r = r.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        simp [r]
      have h1 := congrFun (congrArg Subtype.val hp.2) r
      dsimp only [chainFace] at h1
      rw [ha] at h1
      have hc := congrArg (fun X => (suppVec X).card) h1
      have hfr := hfall r
      dsimp only [f] at hfr
      rw [flag_suppVec_card hdN σ r.succ, hfr] at hc
      simp [r] at hc
    let D := Finset.univ.filter (fun i : Fin N => i.val < d + 1)
    let S_top := suppVec (τ.val ⟨d - 1, by omega⟩)
    have hS_sub : S_top ⊆ D := suppVec_subset_range τ _
    have hdiff_card : (D \ S_top).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS_sub, card_filter_lt hdN]
      dsimp only [S_top]
      have hfd := hfall ⟨d - 1, by omega⟩
      dsimp only [f] at hfd
      omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨j, hj_eq⟩
    have hjD : j ∈ D := (Finset.mem_sdiff.mp (by rw [hj_eq]; simp)).1
    have hjS : j ∉ S_top := (Finset.mem_sdiff.mp (by rw [hj_eq]; simp)).2
    have hD_eq : D = insert j S_top := by
      ext x
      by_cases hxS : x ∈ S_top
      · simp [hxS, hS_sub hxS]
      · have : x ∈ D ↔ x ∈ D \ S_top := by simp [hxS]
        rw [this, hj_eq]
        simp [hxS]
    have heq_iff : IsEquatorial τ ↔ j = ⟨d, by omega⟩ := by
      constructor
      · intro heq
        have hd_not : (⟨d, by omega⟩ : Fin N) ∉ S_top := by
          rw [mem_suppVec, not_not]
          exact heq _ _ (le_refl d)
        have hd_in_diff : (⟨d, by omega⟩ : Fin N) ∈ D \ S_top :=
          Finset.mem_sdiff.mpr ⟨by simp [D], hd_not⟩
        rw [hj_eq, Finset.mem_singleton] at hd_in_diff
        exact hd_in_diff.symm
      · intro hjd r i hi
        subst hjd
        have hsub_r : suppVec (τ.val r) ⊆ S_top := by
          by_cases hr : r = ⟨d - 1, by omega⟩
          · rw [hr]
          · have hlt : r < ⟨d - 1, by omega⟩ := by
              rw [Fin.lt_def]
              have hris := r.isLt
              have hne : r.val ≠ d - 1 := fun h => hr (Fin.ext h)
              simp only
              omega
            exact suppVec_subset_of_leSign (τ.property.2.2 r _ hlt).1
        by_cases hge1 : d + 1 ≤ i.val
        · exact τ.property.1 r i hge1
        · have hieq : i = ⟨d, by omega⟩ := by ext; simp; omega
          rw [hieq]
          by_contra hne
          exact hjS (hsub_r ((mem_suppVec _ _).mpr hne))
    have mkTop : ∀ s : Sign, s ≠ .zero →
        ∃ σ : Chain N (d + 1) (d + 1),
          chainFace σ ⟨d, Nat.lt_succ_self d⟩ = τ ∧
          σ.val ⟨d, Nat.lt_succ_self d⟩ = extendVec (τ.val ⟨d - 1, by omega⟩) j s := by
      intro s hs
      let Z := extendVec (τ.val ⟨d - 1, by omega⟩) j s
      let vec : Fin (d + 1) → SignVec N := Fin.snoc τ.val Z
      have hZ_supp : suppVec Z = D := by
        rw [hD_eq]
        exact suppVec_extendVec _ j s hjS hs
      have hZ_le : LeSign (τ.val ⟨d - 1, by omega⟩) Z := leSign_extendVec _ j s hjS
      have hZ_ne : τ.val ⟨d - 1, by omega⟩ ≠ Z := by
        intro heq
        have hseq := congrArg suppVec heq
        rw [hZ_supp] at hseq
        have hj_in : j ∈ S_top := by
          dsimp only [S_top]
          rw [hseq]
          exact hjD
        exact hjS hj_in
      have hchain : IsChain (d + 1) (d + 1) vec := by
        refine ⟨?_, ?_, ?_⟩
        · intro r i hi
          cases r using Fin.lastCases with
          | last =>
            have hi_not : i ∉ suppVec Z := by
              rw [hZ_supp]
              simp [D]; omega
            by_contra hne
            exact hi_not ((mem_suppVec Z i).mpr (by simpa [vec] using hne))
          | cast r' =>
            simpa [vec] using τ.property.1 r' i hi
        · intro r
          cases r using Fin.lastCases with
          | last =>
            simpa [vec, hZ_supp] using Finset.Nonempty.ne_empty ⟨j, hjD⟩
          | cast r' =>
            simpa [vec] using τ.property.2.1 r'
        · intro r₁ r₂ hr
          cases r₂ using Fin.lastCases with
          | last =>
            cases r₁ using Fin.lastCases with
            | last => exact absurd hr (lt_irrefl _)
            | cast r₁' =>
              simp only [vec, Fin.snoc_castSucc, Fin.snoc_last]
              by_cases hr1 : r₁' = ⟨d - 1, by omega⟩
              · rw [hr1]; exact ⟨hZ_le, hZ_ne⟩
              · have hlt : r₁' < ⟨d - 1, by omega⟩ := by
                  rw [Fin.lt_def]
                  have := r₁'.isLt
                  have hne : r₁'.val ≠ d - 1 := fun h => hr1 (Fin.ext h)
                  simp only
                  omega
                have htr := τ.property.2.2 r₁' _ hlt
                refine ⟨leSign_trans htr.1 hZ_le, ?_⟩
                intro heq
                have hss1 := ssubset_suppVec_of_leSign_ne htr.1 htr.2
                have hss2 := ssubset_suppVec_of_leSign_ne hZ_le hZ_ne
                exact (hss1.trans hss2).ne (congrArg suppVec heq)
          | cast r₂' =>
            cases r₁ using Fin.lastCases with
            | last =>
              exfalso
              rw [Fin.lt_def] at hr
              simp only [Fin.val_last, Fin.val_castSucc] at hr
              have := r₂'.isLt
              omega
            | cast r₁' =>
              simp only [vec, Fin.snoc_castSucc]
              exact τ.property.2.2 r₁' r₂' (Fin.castSucc_lt_castSucc_iff.mp hr)
      refine ⟨⟨vec, hchain⟩, ?_, ?_⟩
      · apply Subtype.ext
        funext r
        have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
        dsimp only [chainFace]
        rw [hlast, last_succAbove_eq]
        simp [vec]
      · have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
        simp [vec, hlast, Z]
    have huniq : ∀ p ∈ P, p.1.val ⟨d, Nat.lt_succ_self d⟩ =
        extendVec (τ.val ⟨d - 1, by omega⟩) j (p.1.val ⟨d, Nat.lt_succ_self d⟩ j) := by
      intro ⟨σ, idx⟩ hp
      have hidx := hidxd _ hp
      subst hidx
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      have hprev : σ.val ⟨d - 1, by omega⟩ = τ.val ⟨d - 1, by omega⟩ := by
        have h1 := congrFun (congrArg Subtype.val hp.2) ⟨d - 1, by omega⟩
        have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
        dsimp only [chainFace] at h1
        rw [hlast, last_succAbove_eq] at h1
        exact h1
      have hle := (σ.property.2.2 ⟨d - 1, by omega⟩ ⟨d, Nat.lt_succ_self d⟩
        (Fin.mk_lt_mk.mpr (by omega))).1
      rw [hprev] at hle
      have hsupp_σ := flag_top_suppVec hdN σ
      funext i
      by_cases hij : i = j
      · subst hij; simp [extendVec]
      · simp only [extendVec, hij, ↓reduceIte]
        by_cases hiS : i ∈ S_top
        · exact (hle i ((mem_suppVec _ _).mp hiS)).symm
        · have hiD : i ∉ D := by
            rw [hD_eq]
            simp [hij, hiS]
          have hnot_supp : i ∉ suppVec (σ.val ⟨d, Nat.lt_succ_self d⟩) := by
            rwa [hsupp_σ]
          have hz1 : σ.val ⟨d, Nat.lt_succ_self d⟩ i = .zero := by
            by_contra hne; exact hnot_supp ((mem_suppVec _ _).mpr hne)
          have hz2 : τ.val ⟨d - 1, by omega⟩ i = .zero := by
            by_contra hne; exact hiS ((mem_suppVec _ _).mpr hne)
          rw [hz1, hz2]
    by_cases hjd : j = ⟨d, by omega⟩
    · have heq_τ : IsEquatorial τ := heq_iff.mpr hjd
      simp only [heq_τ, ↓reduceIte]
      rcases mkTop .pos (fun h => Sign.noConfusion h) with ⟨σ_pos, hface_pos, htop_pos⟩
      have hP_eq : P = {(σ_pos, ⟨d, Nat.lt_succ_self d⟩)} := by
        ext ⟨σ, idx⟩
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hp
          have hidx : idx = ⟨d, Nat.lt_succ_self d⟩ := hidxd _ hp
          refine ⟨?_, hidx⟩
          have hu := huniq _ hp
          simp only [P, upperHemisphere, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, and_true] at hp
          rw [← hjd] at hp
          rw [hp.1] at hu
          apply Subtype.ext
          funext r
          cases r using Fin.lastCases with
          | last =>
            have hlast : Fin.last d = (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) := rfl
            rw [hlast, hu, htop_pos]
          | cast r' =>
            have h1 := congrFun (congrArg Subtype.val hp.2) r'
            have h2 := congrFun (congrArg Subtype.val hface_pos) r'
            rw [hidx] at h1
            have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
            simpa [chainFace, hlast] using h1.trans h2.symm
        · rintro ⟨h1, h2⟩
          subst h1; subst h2
          simp only [P, upperHemisphere, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, and_true]
          refine ⟨?_, hface_pos⟩
          rw [htop_pos, ← hjd]
          simp [extendVec]
      rw [hP_eq, Finset.card_singleton]
    · have hnot_eq : ¬ IsEquatorial τ := fun h => hjd (heq_iff.mp h)
      simp only [hnot_eq, ↓reduceIte]
      by_cases hsign : τ.val ⟨d - 1, by omega⟩ ⟨d, by omega⟩ = .pos
      · rcases mkTop .pos (fun h => Sign.noConfusion h) with ⟨σ_pos, hface_pos, htop_pos⟩
        rcases mkTop .neg (fun h => Sign.noConfusion h) with ⟨σ_neg, hface_neg, htop_neg⟩
        have hP_eq : P = {(σ_pos, ⟨d, Nat.lt_succ_self d⟩), (σ_neg, ⟨d, Nat.lt_succ_self d⟩)} := by
          ext ⟨σ, idx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro hp
            have hidx : idx = ⟨d, Nat.lt_succ_self d⟩ := hidxd _ hp
            have hu := huniq _ hp
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
            have hnj : σ.val ⟨d, Nat.lt_succ_self d⟩ j ≠ .zero := by
              rw [← mem_suppVec, flag_top_suppVec hdN σ]
              exact hjD
            cases hsj : σ.val ⟨d, Nat.lt_succ_self d⟩ j with
            | zero => exact absurd hsj hnj
            | pos =>
              left; refine ⟨?_, hidx⟩
              rw [hsj] at hu
              apply Subtype.ext; funext r
              cases r using Fin.lastCases with
              | last =>
                have hlast : Fin.last d = (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) := rfl
                rw [hlast, hu, htop_pos]
              | cast r' =>
                have h1 := congrFun (congrArg Subtype.val hp.2) r'
                have h2 := congrFun (congrArg Subtype.val hface_pos) r'
                rw [hidx] at h1
                have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
                simpa [chainFace, hlast] using h1.trans h2.symm
            | neg =>
              right; refine ⟨?_, hidx⟩
              rw [hsj] at hu
              apply Subtype.ext; funext r
              cases r using Fin.lastCases with
              | last =>
                have hlast : Fin.last d = (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) := rfl
                rw [hlast, hu, htop_neg]
              | cast r' =>
                have h1 := congrFun (congrArg Subtype.val hp.2) r'
                have h2 := congrFun (congrArg Subtype.val hface_neg) r'
                rw [hidx] at h1
                have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
                simpa [chainFace, hlast] using h1.trans h2.symm
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · subst h1; subst h2
              simp only [P, upperHemisphere, Finset.mem_filter, Finset.mem_product,
                Finset.mem_univ, true_and, and_true]
              refine ⟨?_, hface_pos⟩
              rw [htop_pos]
              simp [extendVec, Ne.symm hjd, hsign]
            · subst h1; subst h2
              simp only [P, upperHemisphere, Finset.mem_filter, Finset.mem_product,
                Finset.mem_univ, true_and, and_true]
              refine ⟨?_, hface_neg⟩
              rw [htop_neg]
              simp [extendVec, Ne.symm hjd, hsign]
        rw [hP_eq, Finset.card_pair]
        intro heq
        have h1 := congrFun (congrArg Subtype.val (Prod.mk.inj heq).1) ⟨d, Nat.lt_succ_self d⟩
        have h2 := congrFun h1 j
        rw [htop_pos, htop_neg] at h2
        simp [extendVec] at h2
      · have hP0 : P.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨σ, idx⟩ hp hface
          have hmemP : (σ, idx) ∈ P := Finset.mem_filter.mpr ⟨hp, hface⟩
          have hu := huniq _ hmemP
          simp only [upperHemisphere, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true] at hp
          have h2 := congrFun hu ⟨d, by omega⟩
          simp only [extendVec, Ne.symm hjd, ↓reduceIte] at h2
          rw [h2] at hp
          exact hsign hp
        rw [hP0]
  · -- Case 3: Interior gap between `k` and `k + 1` (`idx = ⟨k + 1, _⟩`)
    have hnot_eq : ¬ IsEquatorial τ := by
      intro heq
      have hsub : suppVec (τ.val ⟨d - 1, by omega⟩) ⊆ Finset.univ.filter (fun i : Fin N => i.val < d) := by
        intro i hi
        rw [mem_suppVec] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hi (heq _ i (not_lt.mp hge))
      have hle := Finset.card_le_card hsub
      rw [card_filter_lt (by omega : d ≤ N)] at hle
      dsimp only [f] at hftop
      omega
    simp only [hnot_eq, ↓reduceIte]
    let idx₀ : Fin (d + 1) := ⟨k + 1, by omega⟩
    have hidx : ∀ p ∈ P, p.2 = idx₀ := by
      intro ⟨σ, idx⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      by_contra hne
      by_cases hlt : idx.val ≤ k
      · have ha : idx.succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp
          · rw [Fin.le_iff_val_le_val]
            simp only [Fin.val_castSucc]
            exact hlt
        have h1 := congrFun (congrArg Subtype.val hp.2) ⟨k, by omega⟩
        dsimp only [chainFace] at h1
        rw [ha] at h1
        have hc := congrArg (fun X => (suppVec X).card) h1
        rw [flag_suppVec_card hdN σ] at hc
        dsimp only [f] at hfk
        simp only at hc
        omega
      · have hgt : k + 2 ≤ idx.val := by
          have : idx.val ≠ k + 1 := fun h => hne (Fin.ext h)
          omega
        have ha : idx.succAbove ⟨k + 1, hk⟩ = ⟨k + 1, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · ext; simp
          · rw [Fin.lt_def]
            simp only [Fin.val_castSucc]
            omega
        have h1 := congrFun (congrArg Subtype.val hp.2) ⟨k + 1, hk⟩
        dsimp only [chainFace] at h1
        rw [ha] at h1
        have hc := congrArg (fun X => (suppVec X).card) h1
        rw [flag_suppVec_card hdN σ] at hc
        dsimp only [f] at hfk1
        simp only at hc
        omega
    by_cases hsign : τ.val ⟨d - 1, by omega⟩ ⟨d, by omega⟩ = .pos
    · let A := suppVec (τ.val ⟨k, by omega⟩)
      let B := suppVec (τ.val ⟨k + 1, hk⟩)
      have hAB_le : LeSign (τ.val ⟨k, by omega⟩) (τ.val ⟨k + 1, hk⟩) :=
        (τ.property.2.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (by omega))).1
      have hAB : A ⊆ B := suppVec_subset_of_leSign hAB_le
      let S_mid := B.powerset.filter (fun S => A ⊂ S ∧ S ⊂ B)
      have hS_card : S_mid.card = 2 := by
        apply card_intermediate_finsets hAB
        dsimp only [A, B, f] at hfk hfk1 ⊢
        omega
      have h_sa_lo : idx₀.succAbove ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]
        · ext; simp
        · rw [Fin.lt_def]
          simp only [Fin.val_castSucc, idx₀]
          omega
      have h_sa_hi : idx₀.succAbove ⟨k + 1, hk⟩ = ⟨k + 2, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc]
        · ext; simp
        · rw [Fin.le_iff_val_le_val]
          simp only [Fin.val_castSucc, idx₀]
          exact le_rfl
      have hP_card : P.card = S_mid.card := by
        apply Finset.card_bij (fun p _ => suppVec (p.1.val idx₀))
        · intro ⟨σ, idx⟩ hp
          have hi := hidx _ hp
          subst hi
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          have h_lo : σ.val ⟨k, by omega⟩ = τ.val ⟨k, by omega⟩ := by
            have h1 := congrFun (congrArg Subtype.val hp.2) ⟨k, by omega⟩
            simpa [chainFace, h_sa_lo] using h1
          have h_hi : σ.val ⟨k + 2, by omega⟩ = τ.val ⟨k + 1, hk⟩ := by
            have h1 := congrFun (congrArg Subtype.val hp.2) ⟨k + 1, hk⟩
            simpa [chainFace, h_sa_hi] using h1
          have hlt1 := σ.property.2.2 ⟨k, by omega⟩ idx₀ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          have hlt2 := σ.property.2.2 idx₀ ⟨k + 2, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
          have hss1 := ssubset_suppVec_of_leSign_ne hlt1.1 hlt1.2
          have hss2 := ssubset_suppVec_of_leSign_ne hlt2.1 hlt2.2
          rw [h_lo] at hss1; rw [h_hi] at hss2
          simp only [S_mid, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hss2.1, hss1, hss2⟩
        · intro ⟨σ₁, idx₁⟩ hp₁ ⟨σ₂, idx₂⟩ hp₂ hS
          have hi1 := hidx _ hp₁; have hi2 := hidx _ hp₂
          subst hi1; subst hi2
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
          refine Prod.ext ?_ rfl
          apply Subtype.ext
          funext r
          by_cases hr : r = idx₀
          · subst hr
            have h_hi1 : σ₁.val ⟨k + 2, by omega⟩ = τ.val ⟨k + 1, hk⟩ := by
              have h1 := congrFun (congrArg Subtype.val hp₁.2) ⟨k + 1, hk⟩
              simpa [chainFace, h_sa_hi] using h1
            have h_hi2 : σ₂.val ⟨k + 2, by omega⟩ = τ.val ⟨k + 1, hk⟩ := by
              have h1 := congrFun (congrArg Subtype.val hp₂.2) ⟨k + 1, hk⟩
              simpa [chainFace, h_sa_hi] using h1
            have hle1 := (σ₁.property.2.2 idx₀ ⟨k + 2, by omega⟩
              (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))).1
            have hle2 := (σ₂.property.2.2 idx₀ ⟨k + 2, by omega⟩
              (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))).1
            rw [h_hi1] at hle1; rw [h_hi2] at hle2
            funext i
            by_cases hi : i ∈ suppVec (σ₁.val idx₀)
            · have hi1' : σ₁.val idx₀ i ≠ .zero := (mem_suppVec _ _).mp hi
              have hi2' : σ₂.val idx₀ i ≠ .zero := (mem_suppVec _ _).mp (hS ▸ hi)
              rw [hle1 i hi1', hle2 i hi2']
            · have hz1 : σ₁.val idx₀ i = .zero := by
                by_contra hne; exact hi ((mem_suppVec _ _).mpr hne)
              have hz2 : σ₂.val idx₀ i = .zero := by
                by_contra hne; exact hi (hS ▸ (mem_suppVec _ _).mpr hne)
              rw [hz1, hz2]
          · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
            have h1 := congrFun (congrArg Subtype.val hp₁.2) r'
            have h2 := congrFun (congrArg Subtype.val hp₂.2) r'
            simpa [chainFace] using h1.trans h2.symm
        · intro S hS
          simp only [S_mid, Finset.mem_filter, Finset.mem_powerset] at hS
          rcases hS with ⟨hSB, hAS, hSSB⟩
          let Z := restrictVec (τ.val ⟨k + 1, hk⟩) S
          have hZ_supp : suppVec Z = S := suppVec_restrictVec _ S hSB
          have hZ_ne : suppVec Z ≠ ∅ := by
            rw [hZ_supp]
            rcases Finset.exists_of_ssubset hAS with ⟨x, hxS, _⟩
            exact Finset.Nonempty.ne_empty ⟨x, hxS⟩
          have hZ_hi : LeSign Z (τ.val ⟨k + 1, hk⟩) := leSign_restrictVec_right _ S
          have hZ_ne_hi : Z ≠ τ.val ⟨k + 1, hk⟩ := by
            intro heq
            exact hSSB.ne (hZ_supp ▸ congrArg suppVec heq)
          have hZ_lo : LeSign (τ.val ⟨k, by omega⟩) Z :=
            leSign_restrictVec_left S hAB_le hAS.1
          have hZ_ne_lo : τ.val ⟨k, by omega⟩ ≠ Z := by
            intro heq
            exact hAS.ne (hZ_supp ▸ congrArg suppVec heq)
          let vec := insertAtVec idx₀ Z τ.val
          have hchain : IsChain (d + 1) (d + 1) vec := by
            refine ⟨?_, ?_, ?_⟩
            · intro r i hi
              by_cases hr : r = idx₀
              · subst hr
                simp only [vec, insertAtVec_self, Z, restrictVec]
                split_ifs with hm
                · exact τ.property.1 ⟨k + 1, hk⟩ i hi
                · rfl
              · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
                simpa [vec] using τ.property.1 r' i hi
            · intro r
              by_cases hr : r = idx₀
              · subst hr; simpa [vec] using hZ_ne
              · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
                simpa [vec] using τ.property.2.1 r'
            · intro r₁ r₂ hr
              by_cases hr1 : r₁ = idx₀
              · subst hr1
                have hr2_ne : r₂ ≠ idx₀ := ne_of_gt hr
                obtain ⟨r₂', rfl⟩ := Fin.exists_succAbove_eq hr2_ne
                simp only [vec, insertAtVec_self, insertAtVec_succAbove]
                have hr2_ge : k + 1 ≤ r₂'.val := by
                  rw [Fin.lt_def] at hr
                  by_contra hlt_k
                  have ha : idx₀.succAbove r₂' = r₂'.castSucc := by
                    rw [Fin.succAbove_of_castSucc_lt]
                    simp [Fin.lt_def, idx₀]; omega
                  rw [ha] at hr
                  simp [idx₀] at hr; omega
                by_cases heq2 : r₂' = ⟨k + 1, hk⟩
                · rw [heq2]; exact ⟨hZ_hi, hZ_ne_hi⟩
                · have hlt2 : (⟨k + 1, hk⟩ : Fin d) < r₂' := by
                    rw [Fin.lt_def]
                    have : r₂'.val ≠ k + 1 := fun h => heq2 (Fin.ext h)
                    simp only
                    omega
                  have htr := τ.property.2.2 ⟨k + 1, hk⟩ r₂' hlt2
                  refine ⟨leSign_trans hZ_hi htr.1, ?_⟩
                  intro heq
                  have hss1 := ssubset_suppVec_of_leSign_ne hZ_hi hZ_ne_hi
                  have hss2 := ssubset_suppVec_of_leSign_ne htr.1 htr.2
                  exact (hss1.trans hss2).ne (congrArg suppVec heq)
              · obtain ⟨r₁', rfl⟩ := Fin.exists_succAbove_eq hr1
                by_cases hr2 : r₂ = idx₀
                · subst hr2
                  simp only [vec, insertAtVec_succAbove, insertAtVec_self]
                  have hr1_le : r₁'.val ≤ k := by
                    rw [Fin.lt_def] at hr
                    by_contra hgt_k
                    have ha : idx₀.succAbove r₁' = r₁'.succ := by
                      rw [Fin.succAbove_of_le_castSucc]
                      simp [Fin.le_iff_val_le_val, idx₀]; omega
                    rw [ha] at hr
                    simp [idx₀] at hr; omega
                  by_cases heq1 : r₁' = ⟨k, by omega⟩
                  · rw [heq1]; exact ⟨hZ_lo, hZ_ne_lo⟩
                  · have hlt1 : r₁' < ⟨k, by omega⟩ := by
                      rw [Fin.lt_def]
                      have : r₁'.val ≠ k := fun h => heq1 (Fin.ext h)
                      simp only
                      omega
                    have htr := τ.property.2.2 r₁' ⟨k, by omega⟩ hlt1
                    refine ⟨leSign_trans htr.1 hZ_lo, ?_⟩
                    intro heq
                    have hss1 := ssubset_suppVec_of_leSign_ne htr.1 htr.2
                    have hss2 := ssubset_suppVec_of_leSign_ne hZ_lo hZ_ne_lo
                    exact (hss1.trans hss2).ne (congrArg suppVec heq)
                · obtain ⟨r₂', rfl⟩ := Fin.exists_succAbove_eq hr2
                  simp only [vec, insertAtVec_succAbove]
                  exact τ.property.2.2 r₁' r₂' (Fin.succAbove_lt_succAbove_iff.mp hr)
          let σ : Chain N (d + 1) (d + 1) := ⟨vec, hchain⟩
          refine ⟨(σ, idx₀), ?_, ?_⟩
          · simp only [P, upperHemisphere, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and, and_true]
            refine ⟨?_, ?_⟩
            · have ha : idx₀.succAbove ⟨d - 1, by omega⟩ = ⟨d, Nat.lt_succ_self d⟩ := by
                rw [Fin.succAbove_of_le_castSucc]
                · ext; simp; omega
                · simp [Fin.le_iff_val_le_val, idx₀]; omega
              rw [← ha]
              simpa [σ, vec] using hsign
            · apply Subtype.ext
              funext r
              simp [chainFace, σ, vec]
          · simpa [σ, vec] using hZ_supp
      rw [hP_card, hS_card]
    · have hP0 : P.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨σ, idx⟩ hp hface
        have hmemP : (σ, idx) ∈ P := Finset.mem_filter.mpr ⟨hp, hface⟩
        have hi := hidx _ hmemP
        subst hi
        simp only [upperHemisphere, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hp
        have h1 := congrFun (congrArg Subtype.val hface) ⟨d - 1, by omega⟩
        have ha : idx₀.succAbove ⟨d - 1, by omega⟩ = ⟨d, Nat.lt_succ_self d⟩ := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp; omega
          · simp [Fin.le_iff_val_le_val, idx₀]; omega
        dsimp only [chainFace] at h1
        rw [ha] at h1
        rw [h1] at hp
        exact hsign hp
      rw [hP0]

/-! ### Alternating Labelings on Chains and Octahedral Tucker's Lemma -/

theorem fin_injective_of_card_image_eq {α : Type*} [DecidableEq α] {n : ℕ} {f : Fin n → α}
    (h : (Finset.univ.image f).card = n) : Function.Injective f := by
  intro a b hab
  by_contra hne
  have hsub : Finset.univ.image f ⊆ (Finset.univ.erase a).image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    by_cases hxa : x = a
    · subst hxa
      exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩, hab.symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩, rfl⟩
  have h1 : (Finset.univ.image f).card ≤ ((Finset.univ.erase a).image f).card :=
    Finset.card_le_card hsub
  have h2 : ((Finset.univ.erase a).image f).card ≤ (Finset.univ.erase a).card :=
    Finset.card_image_le
  rw [h] at h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin] at h2
  have hn := a.isLt
  omega

/-- A `k`-chain `C` (`k ≥ 1`) is `PosAlt` under `lbl : SignVec N → ℤ` if all `k` magnitudes
`(lbl (C r)).natAbs` are distinct and, when sorted in strictly increasing order of magnitude,
their signs alternate `+, -, +, -, ...`. -/
def IsPosAltChain {N m k : ℕ} (lbl : SignVec N → ℤ) (C : Chain N m k) : Prop :=
  Function.Injective (fun r : Fin k => (lbl (C.val r)).natAbs) ∧
  ∀ r : Fin k,
    (0 < lbl (C.val r)) ↔
      Even ((Finset.univ.filter (fun q : Fin k =>
        (lbl (C.val q)).natAbs < (lbl (C.val r)).natAbs)).card)

/-- A `k`-chain `C` is `NegAlt` under `lbl` if all `k` magnitudes are distinct and, when sorted
in strictly increasing order of magnitude, their signs alternate `-, +, -, +, ...`. -/
def IsNegAltChain {N m k : ℕ} (lbl : SignVec N → ℤ) (C : Chain N m k) : Prop :=
  Function.Injective (fun r : Fin k => (lbl (C.val r)).natAbs) ∧
  ∀ r : Fin k,
    (0 < lbl (C.val r)) ↔
      Odd ((Finset.univ.filter (fun q : Fin k =>
        (lbl (C.val q)).natAbs < (lbl (C.val r)).natAbs)).card)

instance instDecidableIsPosAltChain {N m k : ℕ} (lbl : SignVec N → ℤ) (C : Chain N m k) :
    Decidable (IsPosAltChain lbl C) := by
  unfold IsPosAltChain
  infer_instance

instance instDecidableIsNegAltChain {N m k : ℕ} (lbl : SignVec N → ℤ) (C : Chain N m k) :
    Decidable (IsNegAltChain lbl C) := by
  unfold IsNegAltChain
  infer_instance

theorem isPosAltChain_embedEquator {N d : ℕ} (lbl : SignVec N → ℤ) (τ₀ : Chain N d d) :
    IsPosAltChain lbl (embedEquator τ₀) ↔ IsPosAltChain lbl τ₀ :=
  Iff.rfl

/-- Under antipodality `lbl (negVec X) = - lbl X` (with `lbl X ≠ 0` on nonempty supports),
`negChain C` is `PosAlt` iff `C` is `NegAlt`. -/
theorem isPosAltChain_negChain_iff {N m k : ℕ} (lbl : SignVec N → ℤ)
    (hnz : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl X ≠ 0)
    (hantip : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl (negVec X) = - lbl X)
    (C : Chain N m k) :
    IsPosAltChain lbl (negChain C) ↔ IsNegAltChain lbl C := by
  have h_eq : ∀ r : Fin k, lbl ((negChain C).val r) = - lbl (C.val r) :=
    fun r => hantip (C.val r) (C.property.2.1 r)
  have h_abs : ∀ r : Fin k, (lbl ((negChain C).val r)).natAbs = (lbl (C.val r)).natAbs := by
    intro r; rw [h_eq r, Int.natAbs_neg]
  unfold IsPosAltChain IsNegAltChain
  simp only [h_abs]
  refine and_congr_right fun _ => forall_congr' fun r => ?_
  rw [h_eq r]
  have hne0 : lbl (C.val r) ≠ 0 := hnz (C.val r) (C.property.2.1 r)
  have hpos_neg : (0 < -lbl (C.val r)) ↔ ¬ (0 < lbl (C.val r)) := by omega
  rw [hpos_neg, ← Nat.not_even_iff_odd]
  tauto

/-- On a chain `σ` with no complementary pair (`∀ A ≤ₛ B, lbl A ≠ -lbl B`), two indices have
equal label magnitude iff they have equal label. -/
theorem chain_lbl_eq_of_natAbs_eq {N m k : ℕ} (lbl : SignVec N → ℤ)
    (hnocomp : ∀ X Y : SignVec N, suppVec X ≠ ∅ → suppVec Y ≠ ∅ → LeSign X Y → lbl X ≠ - lbl Y)
    (σ : Chain N m k) {r₁ r₂ : Fin k}
    (habs : (lbl (σ.val r₁)).natAbs = (lbl (σ.val r₂)).natAbs) :
    lbl (σ.val r₁) = lbl (σ.val r₂) := by
  rcases Int.natAbs_eq_natAbs_iff.mp habs with heq | hneg
  · exact heq
  · exfalso
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact hnocomp _ _ (σ.property.2.1 r₁) (σ.property.2.1 r₂) (σ.property.2.2 r₁ r₂ hlt).1 hneg
    · exact hnocomp _ _ (σ.property.2.1 r₁) (σ.property.2.1 r₁) (leSign_refl _) hneg
    · have hneg' : lbl (σ.val r₂) = - lbl (σ.val r₁) := by omega
      exact hnocomp _ _ (σ.property.2.1 r₂) (σ.property.2.1 r₁) (σ.property.2.2 r₂ r₁ hgt).1 hneg'

/-- Label-side parity on a single `(d + 1)`-chain `σ`: assuming no complementary pair along `σ`,
the number of `idx : Fin (d + 1)` such that `chainFace σ idx` is `PosAlt` is `1 (mod 2)` iff
`σ` is `PosAlt` or `NegAlt`, and `0 (mod 2)` otherwise! -/
theorem chain_posAlt_faces_mod_two {N m d : ℕ} (hd1 : 1 ≤ d) (lbl : SignVec N → ℤ)
    (hnocomp : ∀ X Y : SignVec N, suppVec X ≠ ∅ → suppVec Y ≠ ∅ → LeSign X Y → lbl X ≠ - lbl Y)
    (σ : Chain N m (d + 1)) :
    (Finset.univ.filter (fun idx : Fin (d + 1) => IsPosAltChain lbl (chainFace σ idx))).card % 2 =
      if (IsPosAltChain lbl σ ∨ IsNegAltChain lbl σ) then 1 else 0 := by
  let g : Fin (d + 1) → ℕ := fun r => (lbl (σ.val r)).natAbs
  let M : Finset ℕ := Finset.univ.image g
  by_cases hM_all : M.card = d + 1
  · have hinj : Function.Injective g := fin_injective_of_card_image_eq hM_all
    let oEmb : Fin (d + 1) ↪o ℕ := M.orderEmbOfFin hM_all
    have hoEmb_mem : ∀ j : Fin (d + 1), ∃ r : Fin (d + 1), g r = oEmb j := by
      intro j
      have hmem : oEmb j ∈ M := Finset.orderEmbOfFin_mem M hM_all j
      simpa [M] using hmem
    let eFun : Fin (d + 1) → Fin (d + 1) := fun j => Classical.choose (hoEmb_mem j)
    have heFun : ∀ j : Fin (d + 1), g (eFun j) = oEmb j :=
      fun j => Classical.choose_spec (hoEmb_mem j)
    have he_inj : Function.Injective eFun := by
      intro j₁ j₂ heq
      apply oEmb.injective
      rw [← heFun j₁, ← heFun j₂, heq]
    let e : Fin (d + 1) ≃ Fin (d + 1) := Equiv.ofBijective eFun
      ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨he_inj, rfl⟩)
    have he_mono : StrictMono (g ∘ e) := by
      intro j₁ j₂ hj
      dsimp only [Function.comp, e, Equiv.ofBijective_apply]
      rw [heFun j₁, heFun j₂]
      exact oEmb.strictMono hj
    have hrank_full : ∀ j : Fin (d + 1),
        (Finset.univ.filter (fun q : Fin (d + 1) => g q < g (e j))).card = j.val := by
      intro j
      have hbij : (Finset.univ.filter (fun q : Fin (d + 1) => g q < g (e j))).card =
          (Finset.univ.filter (fun i : Fin (d + 1) => i < j)).card := by
        apply Finset.card_bij (fun q _ => e.symm q)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          by_contra hge
          have hle := he_mono.monotone (not_lt.mp hge)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle
          omega
        · intro q₁ _ q₂ _ h; exact e.symm.injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hgi : g (e i) < g (e j) := he_mono hi
          exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩, e.symm_apply_apply i⟩
      rw [hbij, card_fin_lt]
    let s : Fin (d + 1) → Bool := fun j => decide (0 < lbl (σ.val (e j)))
    have hPos_iff : IsPosAltChain lbl σ ↔ isPosAltWord s = true := by
      simp only [IsPosAltChain, isPosAltWord, decide_eq_true_iff, s, decide_eq_decide]
      constructor
      · rintro ⟨_, hall⟩ j
        have hj := hall (e j)
        rwa [hrank_full j] at hj
      · intro hs
        refine ⟨hinj, fun r => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, e j = r := ⟨e.symm r, e.apply_symm_apply r⟩
        rw [hrank_full j]
        exact hs j
    have hNeg_iff : IsNegAltChain lbl σ ↔ isNegAltWord s = true := by
      simp only [IsNegAltChain, isNegAltWord, decide_eq_true_iff, s, decide_eq_decide]
      constructor
      · rintro ⟨_, hall⟩ j
        have hj := hall (e j)
        rwa [hrank_full j] at hj
      · intro hs
        refine ⟨hinj, fun r => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, e j = r := ⟨e.symm r, e.apply_symm_apply r⟩
        rw [hrank_full j]
        exact hs j
    have hface_iff : ∀ j : Fin (d + 1),
        IsPosAltChain lbl (chainFace σ (e j)) ↔
          isPosAltWord (fun i : Fin d => s (j.succAbove i)) = true := by
      intro j
      have hmem_im : ∀ i : Fin d, e (j.succAbove i) ≠ e j :=
        fun i h => Fin.succAbove_ne j i (e.injective h)
      let φFun : Fin d → Fin d := fun i => Classical.choose (Fin.exists_succAbove_eq (hmem_im i))
      have hφ : ∀ i : Fin d, (e j).succAbove (φFun i) = e (j.succAbove i) :=
        fun i => Classical.choose_spec (Fin.exists_succAbove_eq (hmem_im i))
      have hφ_inj : Function.Injective φFun := by
        intro i₁ i₂ heq
        apply Fin.succAbove_right_injective
        apply e.injective
        rw [← hφ i₁, ← hφ i₂, heq]
      let φ : Fin d ≃ Fin d := Equiv.ofBijective φFun
        ((Fintype.bijective_iff_injective_and_card φFun).mpr ⟨hφ_inj, rfl⟩)
      have hφ_eq : ∀ i : Fin d, (e j).succAbove (φ i) = e (j.succAbove i) :=
        fun i => hφ i
      have hrank_face : ∀ i : Fin d,
          (Finset.univ.filter (fun q : Fin d =>
            (lbl ((chainFace σ (e j)).val q)).natAbs <
              (lbl ((chainFace σ (e j)).val (φ i))).natAbs)).card = i.val := by
        intro i
        have hbij : (Finset.univ.filter (fun q : Fin d =>
            (lbl ((chainFace σ (e j)).val q)).natAbs <
              (lbl ((chainFace σ (e j)).val (φ i))).natAbs)).card =
            (Finset.univ.filter (fun i' : Fin d => i' < i)).card := by
          apply Finset.card_bij (fun q _ => φ.symm q)
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            by_contra hge
            have h1 : j.succAbove i ≤ j.succAbove (φ.symm q) :=
              Fin.succAbove_le_succAbove_iff.mpr (not_lt.mp hge)
            have h2 : g (e (j.succAbove i)) ≤ g (e (j.succAbove (φ.symm q))) :=
              he_mono.monotone h1
            have hq_eq : e (j.succAbove (φ.symm q)) = (e j).succAbove q := by
              rw [← hφ_eq (φ.symm q), φ.apply_symm_apply]
            rw [hq_eq, ← hφ_eq i] at h2
            dsimp only [g] at h2
            dsimp only [chainFace] at hq
            omega
          · intro q₁ _ q₂ _ h; exact φ.symm.injective h
          · intro i' hi'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            refine ⟨φ i', ?_, φ.symm_apply_apply i'⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [chainFace]
            have hlt_g : g (e (j.succAbove i')) < g (e (j.succAbove i)) :=
              he_mono (Fin.succAbove_lt_succAbove_iff.mpr hi')
            dsimp only [g] at hlt_g
            rwa [hφ_eq i', hφ_eq i]
        rw [hbij, card_fin_lt]
      have hinj_face : Function.Injective (fun r : Fin d => (lbl ((chainFace σ (e j)).val r)).natAbs) := by
        intro r₁ r₂ heq
        exact Fin.succAbove_right_injective (hinj heq)
      simp only [IsPosAltChain, isPosAltWord, decide_eq_true_iff, s, decide_eq_decide]
      constructor
      · rintro ⟨_, hall⟩ i
        have hi := hall (φ i)
        rw [hrank_face i] at hi
        dsimp only [chainFace] at hi
        rwa [hφ_eq i] at hi
      · intro hs
        refine ⟨hinj_face, fun r => ?_⟩
        obtain ⟨i, rfl⟩ : ∃ i, φ i = r := ⟨φ.symm r, φ.apply_symm_apply r⟩
        rw [hrank_face i]
        dsimp only [chainFace]
        rw [hφ_eq i]
        exact hs i
    have hcount_eq : (Finset.univ.filter (fun idx : Fin (d + 1) =>
        IsPosAltChain lbl (chainFace σ idx))).card = posAltFaceCount s := by
      unfold posAltFaceCount
      apply Finset.card_bij (fun idx _ => e.symm idx)
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        rw [← hface_iff (e.symm idx), e.apply_symm_apply]
        exact hidx
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨e j, by simp [(hface_iff j).mpr hj], e.symm_apply_apply j⟩
    rw [hcount_eq, posAltFaceCount_mod_two d hd1 s]
    by_cases hP : IsPosAltChain lbl σ
    · have hPs : isPosAltWord s = true := hPos_iff.mp hP
      simp [hP, hPs]
    · by_cases hN : IsNegAltChain lbl σ
      · have hNs : isNegAltWord s = true := hNeg_iff.mp hN
        simp [hP, hN, hNs]
      · have hPs : isPosAltWord s = false := Bool.eq_false_iff.mpr (fun h => hP (hPos_iff.mpr h))
        have hNs : isNegAltWord s = false := Bool.eq_false_iff.mpr (fun h => hN (hNeg_iff.mpr h))
        simp [hP, hN, hPs, hNs]
  · -- `M.card ≤ d` (`g` is NOT injective on `Fin (d + 1)`)!
    have hnot_inj : ¬ Function.Injective g := by
      intro hinj
      apply hM_all
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hnot_Pos : ¬ IsPosAltChain lbl σ := fun h => hnot_inj h.1
    have hnot_Neg : ¬ IsNegAltChain lbl σ := fun h => hnot_inj h.1
    have hnot_either : ¬ (IsPosAltChain lbl σ ∨ IsNegAltChain lbl σ) := by tauto
    simp only [hnot_either, ↓reduceIte]
    have hM_le : M.card ≤ d := by
      have hle : M.card ≤ (Finset.univ : Finset (Fin (d + 1))).card := Finset.card_image_le
      rw [Finset.card_fin] at hle
      omega
    by_cases hM_d : M.card = d
    · have hex_pair : ∃ r₁ r₂ : Fin (d + 1), r₁ < r₂ ∧ g r₁ = g r₂ := by
        simp only [Function.Injective, not_forall] at hnot_inj
        rcases hnot_inj with ⟨a, b, hab, hne⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨a, b, hlt, hab⟩
        · exact absurd rfl hne
        · exact ⟨b, a, hgt, hab.symm⟩
      rcases hex_pair with ⟨r₁, r₂, hr12, hg12⟩
      have h_only_pair : ∀ idx : Fin (d + 1),
          IsPosAltChain lbl (chainFace σ idx) → idx = r₁ ∨ idx = r₂ := by
        intro idx halt
        by_contra hneither
        have hne1 : idx ≠ r₁ := fun h => hneither (Or.inl h)
        have hne2 : idx ≠ r₂ := fun h => hneither (Or.inr h)
        obtain ⟨q₁, hq₁⟩ := Fin.exists_succAbove_eq hne1.symm
        obtain ⟨q₂, hq₂⟩ := Fin.exists_succAbove_eq hne2.symm
        have hq_eq : q₁ = q₂ := by
          apply halt.1
          simp only [chainFace, hq₁, hq₂]
          exact hg12
        rw [hq_eq] at hq₁
        exact (ne_of_lt hr12) (hq₁.symm.trans hq₂)
      have him1 : Finset.univ.image (fun q : Fin d => g (r₁.succAbove q)) = M := by
        ext x
        simp only [M, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, rfl⟩; exact ⟨r₁.succAbove q, rfl⟩
        · rintro ⟨r, rfl⟩
          by_cases hr : r = r₁
          · subst hr
            obtain ⟨q₂, hq₂⟩ := Fin.exists_succAbove_eq (ne_of_gt hr12)
            exact ⟨q₂, by rw [hq₂, hg12]⟩
          · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hr
            exact ⟨q, by rw [hq]⟩
      have him2 : Finset.univ.image (fun q : Fin d => g (r₂.succAbove q)) = M := by
        ext x
        simp only [M, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, rfl⟩; exact ⟨r₂.succAbove q, rfl⟩
        · rintro ⟨r, rfl⟩
          by_cases hr : r = r₂
          · subst hr
            obtain ⟨q₁, hq₁⟩ := Fin.exists_succAbove_eq (ne_of_lt hr12)
            exact ⟨q₁, by rw [hq₁, ← hg12]⟩
          · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hr
            exact ⟨q, by rw [hq]⟩
      have hinj1 : Function.Injective (fun q : Fin d => g (r₁.succAbove q)) :=
        fin_injective_of_card_image_eq (by rw [him1, hM_d])
      have hinj2 : Function.Injective (fun q : Fin d => g (r₂.succAbove q)) :=
        fin_injective_of_card_image_eq (by rw [him2, hM_d])
      have hex_ψ : ∀ q : Fin d, ∃ q' : Fin d, g (r₂.succAbove q') = g (r₁.succAbove q) := by
        intro q
        have hmem : g (r₁.succAbove q) ∈ Finset.univ.image (fun q' : Fin d => g (r₂.succAbove q')) := by
          rw [him2, ← him1]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
        simpa using hmem
      let ψFun : Fin d → Fin d := fun q => Classical.choose (hex_ψ q)
      have hψ_g : ∀ q : Fin d, g (r₂.succAbove (ψFun q)) = g (r₁.succAbove q) :=
        fun q => Classical.choose_spec (hex_ψ q)
      have hψ_inj : Function.Injective ψFun := by
        intro q₁ q₂ heq
        apply hinj1
        dsimp only
        rw [← hψ_g q₁, ← hψ_g q₂, heq]
      let ψ : Fin d ≃ Fin d := Equiv.ofBijective ψFun
        ((Fintype.bijective_iff_injective_and_card ψFun).mpr ⟨hψ_inj, rfl⟩)
      have hψ_lbl : ∀ q : Fin d,
          lbl ((chainFace σ r₂).val (ψ q)) = lbl ((chainFace σ r₁).val q) := by
        intro q
        exact chain_lbl_eq_of_natAbs_eq lbl hnocomp σ (hψ_g q)
      have hr1_iff_r2 :
          IsPosAltChain lbl (chainFace σ r₁) ↔ IsPosAltChain lbl (chainFace σ r₂) := by
        unfold IsPosAltChain
        constructor
        · rintro ⟨_, hall1⟩
          refine ⟨hinj2, fun q' => ?_⟩
          obtain ⟨q, rfl⟩ : ∃ q, ψ q = q' := ⟨ψ.symm q', ψ.apply_symm_apply q'⟩
          rw [hψ_lbl q]
          have hcard_eq : (Finset.univ.filter (fun p : Fin d =>
              (lbl ((chainFace σ r₂).val p)).natAbs < (lbl ((chainFace σ r₁).val q)).natAbs)).card =
              (Finset.univ.filter (fun p : Fin d =>
              (lbl ((chainFace σ r₁).val p)).natAbs < (lbl ((chainFace σ r₁).val q)).natAbs)).card := by
            apply Finset.card_bij (fun p _ => ψ.symm p)
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              have := hψ_lbl (ψ.symm p)
              rw [ψ.apply_symm_apply] at this
              rwa [← this]
            · intro _ _ _ _ h; exact ψ.symm.injective h
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨ψ p, ?_, ψ.symm_apply_apply p⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hψ_lbl p]
              exact hp
          rw [hcard_eq]
          exact hall1 q
        · rintro ⟨_, hall2⟩
          refine ⟨hinj1, fun q => ?_⟩
          have h2 := hall2 (ψ q)
          rw [hψ_lbl q] at h2
          have hcard_eq : (Finset.univ.filter (fun p : Fin d =>
              (lbl ((chainFace σ r₁).val p)).natAbs < (lbl ((chainFace σ r₁).val q)).natAbs)).card =
              (Finset.univ.filter (fun p : Fin d =>
              (lbl ((chainFace σ r₂).val p)).natAbs < (lbl ((chainFace σ r₁).val q)).natAbs)).card := by
            apply Finset.card_bij (fun p _ => ψ p)
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              rwa [hψ_lbl p]
            · intro _ _ _ _ h; exact ψ.injective h
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              refine ⟨ψ.symm p, ?_, ψ.apply_symm_apply p⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have := hψ_lbl (ψ.symm p)
              rw [ψ.apply_symm_apply] at this
              rwa [← this]
          rw [hcard_eq]
          exact h2
      by_cases hr1 : IsPosAltChain lbl (chainFace σ r₁)
      · have hr2 : IsPosAltChain lbl (chainFace σ r₂) := hr1_iff_r2.mp hr1
        have hset : Finset.univ.filter (fun idx : Fin (d + 1) =>
            IsPosAltChain lbl (chainFace σ idx)) = {r₁, r₂} := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨h_only_pair idx, fun h => by rcases h with rfl | rfl <;> assumption⟩
        rw [hset, Finset.card_pair (ne_of_lt hr12)]
      · have hr2 : ¬ IsPosAltChain lbl (chainFace σ r₂) := fun h => hr1 (hr1_iff_r2.mpr h)
        have hset : (Finset.univ.filter (fun idx : Fin (d + 1) =>
            IsPosAltChain lbl (chainFace σ idx))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro idx _ h
          rcases h_only_pair idx h with rfl | rfl
          · exact hr1 h
          · exact hr2 h
        rw [hset]
    · have hM_lt : M.card < d := lt_of_le_of_ne hM_le hM_d
      have h0 : (Finset.univ.filter (fun idx : Fin (d + 1) =>
          IsPosAltChain lbl (chainFace σ idx))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro idx _ halt
        have hsub : Finset.univ.image (fun q : Fin d => g (idx.succAbove q)) ⊆ M := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨q, rfl⟩
          exact Finset.mem_image_of_mem g (Finset.mem_univ _)
        have hc := Finset.card_le_card hsub
        have hinj_idx : Function.Injective (fun q : Fin d => g (idx.succAbove q)) := halt.1
        rw [Finset.card_image_of_injective _ hinj_idx, Finset.card_fin] at hc
        omega
      rw [h0]

/-- Sum of `f a % 2` mod 2 equals `(∑ a, f a) % 2`. -/
theorem sum_mod_two {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ a ∈ S, f a) % 2 = (∑ a ∈ S, (f a % 2)) % 2 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    omega

/-- Key Inductive Step of Prescott–Su Parity Counting: across spheres `d = 1, ..., N`,
the number of `PosAlt` full `d`-flags on `< d` is ODD! -/
theorem odd_card_posAltFlags {N : ℕ} (lbl : SignVec N → ℤ)
    (hnz : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl X ≠ 0)
    (hantip : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl (negVec X) = - lbl X)
    (hnocomp : ∀ X Y : SignVec N, suppVec X ≠ ∅ → suppVec Y ≠ ∅ → LeSign X Y → lbl X ≠ - lbl Y) :
    ∀ (d : ℕ), 1 ≤ d → d ≤ N →
      ((Finset.univ : Finset (Chain N d d)).filter (IsPosAltChain lbl)).card % 2 = 1 := by
  intro d hd1
  induction d with
  | zero => omega
  | succ m ih =>
    intro hmN
    by_cases hm0 : m = 0
    · -- Base case `d = 1`: `Chain N 1 1` has exactly 2 elements (`+e₀` and `-e₀`), one `PosAlt`!
      subst hm0
      let vPos : SignVec N := fun i => if i.val = 0 then .pos else .zero
      let vNeg : SignVec N := negVec vPos
      have hvPos_supp : suppVec vPos = {⟨0, by omega⟩} := by
        ext i; simp only [mem_suppVec, vPos, Finset.mem_singleton]
        constructor
        · intro h; by_cases hi : i.val = 0
          · ext; exact hi
          · simp [hi] at h
        · rintro rfl; simp
      have hcPos : IsChain 1 1 (fun _ : Fin 1 => vPos) := by
        refine ⟨fun _ i hi => ?_, fun _ => ?_, fun r₁ r₂ hr => ?_⟩
        · simp [vPos]; omega
        · rw [hvPos_supp]; simp
        · exfalso; exact lt_irrefl _ (Subsingleton.elim r₁ r₂ ▸ hr)
      let cPos : Chain N 1 1 := ⟨fun _ => vPos, hcPos⟩
      let cNeg : Chain N 1 1 := negChain cPos
      have huniv : (Finset.univ : Finset (Chain N 1 1)) = {cPos, cNeg} := by
        ext C
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hne : suppVec (C.val 0) = {⟨0, by omega⟩} := by
          apply Finset.eq_of_subset_of_card_le
          · intro i hi
            have hlt : i.val < 1 := by
              have := suppVec_subset_range C 0 hi
              simpa using this
            simp only [Finset.mem_singleton]
            ext; simp; omega
          · rw [Finset.card_singleton, flag_suppVec_card hmN C 0]
            simp
        have h0_ne : C.val 0 ⟨0, by omega⟩ ≠ .zero := by
          rw [← mem_suppVec, hne]; simp
        cases hs : C.val 0 ⟨0, by omega⟩ with
        | zero => exact absurd hs h0_ne
        | pos =>
          left; apply Subtype.ext; funext r
          have hr0 : r = 0 := Subsingleton.elim r 0
          rw [hr0]; funext i
          by_cases hi : i.val = 0
          · have hieq : i = ⟨0, by omega⟩ := by ext; exact hi
            rw [hieq]; simp [cPos, vPos, hs]
          · have hi1 : 1 ≤ i.val := by omega
            simp [cPos, vPos, hi, C.property.1 0 i hi1]
        | neg =>
          right; apply Subtype.ext; funext r
          have hr0 : r = 0 := Subsingleton.elim r 0
          rw [hr0]; funext i
          by_cases hi : i.val = 0
          · have hieq : i = ⟨0, by omega⟩ := by ext; exact hi
            rw [hieq]; simp [cNeg, negChain, cPos, negVec, vPos, Sign.negSign, hs]
          · have hi1 : 1 ≤ i.val := by omega
            simp [cNeg, negChain, cPos, negVec, vPos, Sign.negSign, hi, C.property.1 0 i hi1]
      have hne_c : cPos ≠ cNeg := by
        intro heq
        have h1 := congrFun (congrFun (congrArg Subtype.val heq) 0) ⟨0, by omega⟩
        simp [cPos, cNeg, negChain, negVec, vPos, Sign.negSign] at h1
      have hpos_iff : ∀ C : Chain N 1 1, IsPosAltChain lbl C ↔ 0 < lbl (C.val 0) := by
        intro C
        have hcard0 : (Finset.univ.filter (fun q : Fin 1 =>
            (lbl (C.val q)).natAbs < (lbl (C.val 0)).natAbs)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _
          rw [Subsingleton.elim q 0]
          exact lt_irrefl _
        unfold IsPosAltChain
        constructor
        · intro h
          have h0 := h.2 0
          rw [hcard0] at h0
          exact h0.mpr ⟨0, rfl⟩
        · intro h
          refine ⟨fun r₁ r₂ _ => Subsingleton.elim r₁ r₂, fun r => ?_⟩
          rw [Subsingleton.elim r 0, hcard0]
          exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h⟩
      have hl_neg : lbl (cNeg.val 0) = - lbl (cPos.val 0) :=
        hantip vPos (by rw [hvPos_supp]; simp)
      have hl_nz : lbl (cPos.val 0) ≠ 0 :=
        hnz vPos (by rw [hvPos_supp]; simp)
      rw [huniv]
      by_cases hp : 0 < lbl (cPos.val 0)
      · have hp1 : IsPosAltChain lbl cPos := (hpos_iff cPos).mpr hp
        have hp2 : ¬ IsPosAltChain lbl cNeg := by
          rw [hpos_iff, hl_neg]; omega
        simp [Finset.filter_insert, Finset.filter_singleton, hp1, hp2]
      · have hp1 : ¬ IsPosAltChain lbl cPos := by rw [hpos_iff]; exact hp
        have hp2 : IsPosAltChain lbl cNeg := by
          rw [hpos_iff, hl_neg]; omega
        simp [Finset.filter_insert, Finset.filter_singleton, hp1, hp2]
    · -- Inductive step `m → m + 1` (`1 ≤ m`, `m + 1 ≤ N`)!
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hIH := ih hm1 (by omega)
      let Upos := upperHemisphere N m hmN
      let PosAlt_m : Finset (Chain N (m + 1) m) := Finset.univ.filter (IsPosAltChain lbl)
      -- Double-count incidences via `Finset.sum_comm`!
      have hdouble :
          (∑ σ ∈ Upos, (Finset.univ.filter (fun idx : Fin (m + 1) =>
            IsPosAltChain lbl (chainFace σ idx))).card) =
          (∑ τ ∈ PosAlt_m, ((Upos ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
            (fun p => chainFace p.1 p.2 = τ)).card) := by
        have hL : (∑ σ ∈ Upos, (Finset.univ.filter (fun idx : Fin (m + 1) =>
            IsPosAltChain lbl (chainFace σ idx))).card) =
            ∑ σ ∈ Upos, ∑ idx : Fin (m + 1), ∑ τ ∈ PosAlt_m,
              (if chainFace σ idx = τ then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro idx _
          simp [PosAlt_m]
        have hR : (∑ τ ∈ PosAlt_m, ((Upos ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
            (fun p => chainFace p.1 p.2 = τ)).card) =
            ∑ τ ∈ PosAlt_m, ∑ σ ∈ Upos, ∑ idx : Fin (m + 1),
              (if chainFace σ idx = τ then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro τ _
          rw [Finset.card_filter, Finset.sum_product]
        rw [hL, hR]
        trans (∑ σ ∈ Upos, ∑ τ ∈ PosAlt_m, ∑ idx : Fin (m + 1),
          (if chainFace σ idx = τ then (1 : ℕ) else 0))
        · apply Finset.sum_congr rfl
          intro σ _
          exact Finset.sum_comm
        · exact Finset.sum_comm
      have hMod_τ :
          (∑ τ ∈ PosAlt_m, ((Upos ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
            (fun p => chainFace p.1 p.2 = τ)).card) % 2 = 1 := by
        rw [sum_mod_two]
        have hcongr : (∑ τ ∈ PosAlt_m,
            (((Upos ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
              (fun p => chainFace p.1 p.2 = τ)).card % 2)) =
            ∑ τ ∈ PosAlt_m, (if IsEquatorial τ then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro τ _
          exact upperHemisphere_incidence_mod_two hm1 hmN τ
        rw [hcongr]
        have heq_card : (∑ τ ∈ PosAlt_m, (if IsEquatorial τ then (1 : ℕ) else 0)) =
            ((Finset.univ : Finset (Chain N m m)).filter (IsPosAltChain lbl)).card := by
          rw [Finset.sum_boole]
          simp only [Nat.cast_id]
          apply Finset.card_bij (fun τ hτ => Classical.choose ((isEquatorial_iff_exists_embed τ).mp
            (Finset.mem_filter.mp hτ).2))
          · intro τ hτ
            have hspec := Classical.choose_spec ((isEquatorial_iff_exists_embed τ).mp
              (Finset.mem_filter.mp hτ).2)
            have halt : IsPosAltChain lbl τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
            rw [← hspec, isPosAltChain_embedEquator] at halt
            simpa using halt
          · intro τ₁ hτ₁ τ₂ hτ₂ heq
            have hs1 := Classical.choose_spec ((isEquatorial_iff_exists_embed τ₁).mp
              (Finset.mem_filter.mp hτ₁).2)
            have hs2 := Classical.choose_spec ((isEquatorial_iff_exists_embed τ₂).mp
              (Finset.mem_filter.mp hτ₂).2)
            rw [← hs1, ← hs2, heq]
          · intro τ₀ hτ₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ₀
            let τ := embedEquator τ₀
            have hmem : τ ∈ PosAlt_m.filter IsEquatorial := by
              simp only [PosAlt_m, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hτ₀, (isEquatorial_iff_exists_embed τ).mpr ⟨τ₀, rfl⟩⟩
            refine ⟨τ, hmem, ?_⟩
            apply embedEquator_injective
            exact Classical.choose_spec ((isEquatorial_iff_exists_embed τ).mp
              (Finset.mem_filter.mp hmem).2)
        rw [heq_card, hIH]
      have hMod_σ :
          (∑ σ ∈ Upos, (Finset.univ.filter (fun idx : Fin (m + 1) =>
            IsPosAltChain lbl (chainFace σ idx))).card) % 2 =
          ((Upos.filter (fun σ => IsPosAltChain lbl σ ∨ IsNegAltChain lbl σ)).card) % 2 := by
        rw [sum_mod_two]
        have hcongr : (∑ σ ∈ Upos,
            ((Finset.univ.filter (fun idx : Fin (m + 1) =>
              IsPosAltChain lbl (chainFace σ idx))).card % 2)) =
            ∑ σ ∈ Upos, (if (IsPosAltChain lbl σ ∨ IsNegAltChain lbl σ) then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro σ _
          exact chain_posAlt_faces_mod_two hm1 lbl hnocomp σ
        rw [hcongr, Finset.sum_boole]
        simp
      have hdisj_PN : Disjoint (Upos.filter (IsPosAltChain lbl)) (Upos.filter (IsNegAltChain lbl)) := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        let M_σ := Finset.univ.image (fun r : Fin (m + 1) => (lbl (σ.val r)).natAbs)
        have hne_M : M_σ.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
        have hmin_mem : M_σ.min' hne_M ∈ M_σ := Finset.min'_mem M_σ hne_M
        simp only [M_σ, Finset.mem_image, Finset.mem_univ, true_and] at hmin_mem
        rcases hmin_mem with ⟨r₀, hr₀⟩
        have hrank0 : (Finset.univ.filter (fun q : Fin (m + 1) =>
            (lbl (σ.val q)).natAbs < (lbl (σ.val r₀)).natAbs)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _ hlt
          rw [hr₀] at hlt
          exact not_le_of_gt hlt (Finset.min'_le M_σ _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
        have hp1 := h1.2.2 r₀
        have hp2 := h2.2.2 r₀
        rw [hrank0] at hp1 hp2
        have hev : Even 0 := ⟨0, rfl⟩
        have hnot_odd : ¬ Odd 0 := by simp
        have hpos : 0 < lbl (σ.val r₀) := hp1.mpr hev
        exact hnot_odd (hp2.mp hpos)
      have hunion_PN : Upos.filter (fun σ => IsPosAltChain lbl σ ∨ IsNegAltChain lbl σ) =
          Upos.filter (IsPosAltChain lbl) ∪ Upos.filter (IsNegAltChain lbl) := by
        ext σ; simp [Finset.mem_filter, Finset.mem_union]; tauto
      let Uneg : Finset (Chain N (m + 1) (m + 1)) :=
        Finset.univ.filter (fun σ => σ.val ⟨m, Nat.lt_succ_self m⟩ ⟨m, by omega⟩ = .neg)
      have hbij_neg : (Upos.filter (IsNegAltChain lbl)).card =
          (Uneg.filter (IsPosAltChain lbl)).card := by
        apply Finset.card_bij (fun σ _ => negChain σ)
        · intro σ hσ
          simp only [Upos, Uneg, upperHemisphere, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          refine ⟨?_, (isPosAltChain_negChain_iff lbl hnz hantip σ).mpr hσ.2⟩
          simp [negChain, negVec, hσ.1, Sign.negSign]
        · intro σ₁ _ σ₂ _ heq
          have := congrArg negChain heq
          simpa using this
        · intro σ' hσ'
          simp only [Uneg, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
          refine ⟨negChain σ', ?_, negChain_negChain σ'⟩
          simp only [Upos, upperHemisphere, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · simp [negChain, negVec, hσ'.1, Sign.negSign]
          · rw [← isPosAltChain_negChain_iff lbl hnz hantip (negChain σ'), negChain_negChain]
            exact hσ'.2
      have hdisj_U : Disjoint (Upos.filter (IsPosAltChain lbl)) (Uneg.filter (IsPosAltChain lbl)) := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [Upos, Uneg, upperHemisphere, Finset.mem_filter] at h1 h2
        rw [h1.1.2] at h2
        cases h2.1.2
      have hunion_U : (Finset.univ : Finset (Chain N (m + 1) (m + 1))).filter (IsPosAltChain lbl) =
          Upos.filter (IsPosAltChain lbl) ∪ Uneg.filter (IsPosAltChain lbl) := by
        ext σ
        simp only [Upos, Uneg, upperHemisphere, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have hnz_top := flag_top_coord_ne_zero hmN σ
          cases hs : σ.val ⟨m, Nat.lt_succ_self m⟩ ⟨m, by omega⟩ with
          | zero => exact absurd hs hnz_top
          | pos => exact Or.inl ⟨rfl, h⟩
          | neg => exact Or.inr ⟨rfl, h⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      rw [hunion_U, Finset.card_union_of_disjoint hdisj_U, ← hbij_neg,
        ← Finset.card_union_of_disjoint hdisj_PN, ← hunion_PN, ← hMod_σ, hdouble, hMod_τ]

/-- **Combinatorial Octahedral Tucker's Lemma:**
If `lbl : SignVec N → ℤ` (`N ≥ 1`) assigns nonzero labels of magnitude `≤ N - 1` to every nonzero
signed vector `X ∈ {-1, 0, +1}^N \ {0}` antipodally (`lbl (negVec X) = - lbl X`), then there exist
nonzero `A, B : SignVec N` with `LeSign A B` and `lbl A = - lbl B`. -/
theorem octahedral_tucker_lemma {N : ℕ} (hN : 1 ≤ N) (lbl : SignVec N → ℤ)
    (hnz : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl X ≠ 0)
    (hub : ∀ X : SignVec N, suppVec X ≠ ∅ → (lbl X).natAbs ≤ N - 1)
    (hantip : ∀ X : SignVec N, suppVec X ≠ ∅ → lbl (negVec X) = - lbl X) :
    ∃ A B : SignVec N, suppVec A ≠ ∅ ∧ suppVec B ≠ ∅ ∧ LeSign A B ∧ lbl A = - lbl B := by
  by_contra hno
  have hnocomp : ∀ X Y : SignVec N, suppVec X ≠ ∅ → suppVec Y ≠ ∅ → LeSign X Y → lbl X ≠ - lbl Y :=
    fun X Y hX hY hXY heq => hno ⟨X, Y, hX, hY, hXY, heq⟩
  have hodd := odd_card_posAltFlags lbl hnz hantip hnocomp N hN (le_refl N)
  have hnonempty : ((Finset.univ : Finset (Chain N N N)).filter (IsPosAltChain lbl)).Nonempty := by
    apply Finset.card_pos.mp
    omega
  rcases hnonempty with ⟨σ, hσ⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  let M := Finset.univ.image (fun r : Fin N => (lbl (σ.val r)).natAbs)
  have hM_card : M.card = N := by
    rw [Finset.card_image_of_injective _ hσ.1, Finset.card_fin]
  have hM_sub : M ⊆ Finset.Icc 1 (N - 1) := by
    intro x hx
    simp only [M, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨r, rfl⟩
    rw [Finset.mem_Icc]
    have h1 : lbl (σ.val r) ≠ 0 := hnz _ (σ.property.2.1 r)
    have h2 : (lbl (σ.val r)).natAbs ≤ N - 1 := hub _ (σ.property.2.1 r)
    omega
  have hle := Finset.card_le_card hM_sub
  rw [hM_card, Nat.card_Icc] at hle
  omega

end Erdos921Proofs
