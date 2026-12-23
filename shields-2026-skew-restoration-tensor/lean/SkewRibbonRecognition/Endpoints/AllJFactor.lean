-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AllJFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AllJFactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AllJFactor.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AllJNeutral
import SkewCoframeRigidity.Coframe.Irreducible
import SkewCoframeRigidity.Unshifted.SmallSpan

/-!
# Unique factorization of the neutral identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the second paragraph of the proof of
`ph:all-J`.

* `numerator_irreducible`: the numerator `P = [H G]_{<M}` of a connected diagram with a free row
  (a position `0 < i < M` that is not a row position) is irreducible over the raw field.  In the
  coordinate ring of the atlas, `P = ϑ + ∑_{free i} p_i z^i` is linear in one free coordinate
  `p_i`, with coprime coefficients `z^i` and a polynomial of constant term `ϑ`; Gauss's lemma
  carries this to the raw field.
* `neutral_dichotomy`: from `G Q = G' Q'`, with `G` irreducible and `Q` irreducible or a constant,
  either `G = G'` or `G` divides `Q'`.  With `G = G'` the two diagrams are literal
  (`eq_of_coframe_eq`), so for two distinct coequal diagrams with every `J_a` divisible by `e`, the
  right coframe of each divides the left numerator of the other (`crossed_of_allJ_dvd`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Polynomial

/-! ### The numerator in the coordinate ring -/

section Numerator

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- The model numerator coefficient as a polynomial in the variables and an extra `z = none`. -/
noncomputable def mNumMv (k : ℕ) : MvPolynomial (Option (VarIdx D)) ℚ :=
  if k = 0 then MvPolynomial.X (some (Sum.inl none))
  else if h : 0 < k ∧ k < span D ∧ k ∉ rowSet D then
    MvPolynomial.X (some (Sum.inl (some (Sum.inr ⟨k, h⟩))))
  else 0

theorem optionEquivLeft_mNumMv (k : ℕ) :
    MvPolynomial.optionEquivLeft ℚ (VarIdx D) (mNumMv D k) = C (mNum D k) := by
  unfold mNumMv mNum
  split_ifs <;> simp [MvPolynomial.optionEquivLeft_X_some]

/-- The model numerator over `Option (VarIdx D)`. -/
noncomputable def mPmv : MvPolynomial (Option (VarIdx D)) ℚ :=
  ∑ k ∈ Finset.range (span D), mNumMv D k * MvPolynomial.X none ^ k

theorem optionEquivLeft_mPmv :
    MvPolynomial.optionEquivLeft ℚ (VarIdx D) (mPmv D) = mP D := by
  simp [mPmv, mP, optionEquivLeft_mNumMv, MvPolynomial.optionEquivLeft_X_none]

theorem vars_mNumMv_subset (k : ℕ) :
    (mNumMv D k).vars ⊆ {some (Sum.inl none)} ∪
      (if h : 0 < k ∧ k < span D ∧ k ∉ rowSet D then
        {some (Sum.inl (some (Sum.inr ⟨k, h⟩)))} else ∅) := by
  classical
  unfold mNumMv
  split_ifs with h0 h1 <;> simp_all [MvPolynomial.vars_X]

theorem mPmv_irreducible {i0 : ℕ} (hi0 : 0 < i0 ∧ i0 < span D ∧ i0 ∉ rowSet D) :
    Irreducible (mPmv D) := by
  classical
  set v : Option (VarIdx D) := some (Sum.inl (some (Sum.inr ⟨i0, hi0⟩))) with hv
  set f : MvPolynomial (Option (VarIdx D)) ℚ := MvPolynomial.X none ^ i0 with hf
  set g : MvPolynomial (Option (VarIdx D)) ℚ :=
    ∑ k ∈ (Finset.range (span D)).erase i0, mNumMv D k * MvPolynomial.X none ^ k with hg
  have hsplit : mPmv D = f * MvPolynomial.X v + g := by
    unfold mPmv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi0.2.1)]
    have : mNumMv D i0 = MvPolynomial.X v := by
      unfold mNumMv; rw [if_neg hi0.1.ne', dif_pos hi0]
    rw [this, hf, hg]; ring
  rw [hsplit]
  apply MvPolynomial.irreducible_mul_X_add
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  · intro h
    have h1 := MvPolynomial.vars_pow _ _ h
    rw [MvPolynomial.vars_X] at h1
    simp [hv] at h1
  · intro h
    have h3 := MvPolynomial.vars_sum_subset _ _ h
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.mp h3
    have h4 := MvPolynomial.vars_mul _ _ hmem
    rcases Finset.mem_union.mp h4 with h5 | h5
    · have h6 := vars_mNumMv_subset D k h5
      have hk0 := Finset.ne_of_mem_erase hk
      split_ifs at h6 with hk1
      · simp only [Finset.mem_union, Finset.mem_singleton] at h6
        rcases h6 with h7 | h7
        · simp [hv] at h7
        · simp only [hv, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h7
          exact hk0 h7.symm
      · simp [hv] at h6
    · have h6 := MvPolynomial.vars_pow _ _ h5
      rw [MvPolynomial.vars_X] at h6
      simp [hv] at h6
  · have hnd : ¬ (MvPolynomial.X none : MvPolynomial (Option (VarIdx D)) ℚ) ∣ g := by
      rintro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval (fun w => if w = none then (0 : ℚ) else 1)) hq
      have hspan : 0 < span D := by have := hi0.2.1; omega
      rw [hg, map_sum, Finset.sum_eq_single 0] at this
      · simp [mNumMv] at this
      · intro k _ hk
        simp [hk]
      · intro h0
        exact absurd (Finset.mem_erase.mpr ⟨hi0.1.ne, Finset.mem_range.mpr hspan⟩) h0
    exact ((MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd).2 hnd).pow_left

theorem mP_irreducible {i0 : ℕ} (hi0 : 0 < i0 ∧ i0 < span D ∧ i0 ∉ rowSet D) :
    Irreducible (mP D) := by
  rw [← optionEquivLeft_mPmv]
  exact (MulEquiv.irreducible_iff
    (MvPolynomial.optionEquivLeft ℚ (VarIdx D)).toMulEquiv).2 (mPmv_irreducible D hi0)

/-- **The numerator is irreducible when the diagram has a free row.** -/
theorem numerator_irreducible (hD : D.Connected) {i0 : ℕ}
    (hi0 : 0 < i0 ∧ i0 < span D ∧ i0 ∉ rowSet D) : Irreducible (numerator D) := by
  have hT := properDet_cohLetters_ne_zero hD
  let _ := modelAlgebra D
  have _ := isFractionRing_modelRing D hT
  have hirr := mP_irreducible D hi0
  have hdeg : (mP D).natDegree ≠ 0 := by
    intro h0
    have hc : (mP D).coeff i0 ≠ 0 := by
      rw [mP_coeff, if_pos hi0.2.1]
      unfold mNum
      rw [if_neg hi0.1.ne', dif_pos hi0]
      exact MvPolynomial.X_ne_zero _
    exact hc (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have h := ((hirr.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map
    (K := CohField)).1 hirr
  have e : (mP D).map (algebraMap (ModelRing D) CohField) = numerator D := toField_mP D hT
  rwa [e] at h

end Numerator

/-! ### The crossed assignment -/

section Crossed

variable {n : ℕ}

theorem span_betaDiagramOf (P : Profile n) : (span (betaDiagramOf P) : ℤ) = P.xi 0 := by
  rw [span_cast, largestLabel_betaDiagramOf]

/-- A numerator with no free row is the constant `ϑ`. -/
theorem numerator_eq_C {D : BetaDiagram (n + 1)} (hD : D.Connected)
    (hfree : ∀ i, 0 < i → i < span D → i ∈ rowSet D) :
    numerator D = C (cohLetters 0) := by
  ext i
  rw [Polynomial.coeff_C]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [if_pos rfl]; exact numeratorOf_coeff_zero cohLetters D
  · rw [if_neg hi.ne']
    by_cases hM : i < span D
    · exact (numerator_coeff_eq_zero_iff hD hi hM).2 (hfree i hi hM)
    · rw [show numerator D = numeratorOf cohLetters D from rfl, numeratorOf_coeff, if_neg hM]

/-- An irreducible polynomial dividing a numerator is associated to it. -/
theorem associated_numerator_of_dvd {D : BetaDiagram (n + 1)} (hD : D.Connected) {g : CohField[X]}
    (hg : Irreducible g) (hdvd : g ∣ numerator D) : Associated g (numerator D) := by
  by_cases hfree : ∃ i, 0 < i ∧ i < span D ∧ i ∉ rowSet D
  · obtain ⟨i, hi⟩ := hfree
    have hP := numerator_irreducible D hD hi
    obtain ⟨u, hu⟩ := hdvd
    rcases hP.isUnit_or_isUnit hu with h | h
    · exact absurd h hg.not_isUnit
    · exact ⟨h.unit, hu.symm⟩
  · push Not at hfree
    rw [numerator_eq_C hD hfree] at hdvd
    have hθ : cohLetters 0 ≠ 0 := SkewCoframeRigidity.Unshifted.cohLetters_ne_zero 0
    exact absurd (isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.mpr (Ne.isUnit hθ))) hg.not_isUnit

/-- Equal right coframes of coequal profiles make them equal. -/
theorem profile_eq_of_coframe_eq {V V' : Profile n} (hM : V.xi 0 = V'.xi 0)
    (h : coframe (betaDiagramOf V) = coframe (betaDiagramOf V')) : V = V' := by
  have hs : span (betaDiagramOf V) = span (betaDiagramOf V') := by
    have := span_betaDiagramOf V; have := span_betaDiagramOf V'; omega
  obtain ⟨-, he⟩ := eq_of_coframe_eq V.zeta_last V'.zeta_last (betaDiagramOf_connected V)
    (betaDiagramOf_connected V') hs h
  have he' := eq_of_heq he
  exact profile_eq_of_vals (by rw [he']) (by rw [he'])

/-- **The crossed assignment.**  For two coequal profiles of the same span that are not
translates, with every `J_a` divisible by the whole polynomial, the right coframe of each is
associated to the left numerator of the other. -/
theorem crossed_of_allJ_dvd {V V' : Profile n} (hM : V.xi 0 = V'.xi 0) (h : V.schur = V'.schur)
    (hne : ∀ t : ℤ × ℤ, V'.cells ≠ translate t V.cells)
    (hJ : ∀ a : ℤ, 2 ≤ a → a < V.xi 0 → cohSchur (betaDiagramOf V) ∣ allJ V V' a) :
    0 < n ∧ Associated (coframe (betaDiagramOf V)) (numerator (betaDiagramOf V').rotation) ∧
      Associated (coframe (betaDiagramOf V')) (numerator (betaDiagramOf V).rotation) := by
  have hneq : coframe (betaDiagramOf V) ≠ coframe (betaDiagramOf V') := fun hG => by
    apply hne 0
    rw [SkewGluing.translate_zero, profile_eq_of_coframe_eq hM hG]
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by rw [coframe_of_zero, coframe_of_zero]) hneq
    · exact hn
  have hid := neutral_identity hM h hJ
  have key : ∀ {W W' : Profile n},
      coframe (betaDiagramOf W) * numerator (betaDiagramOf W).rotation =
        coframe (betaDiagramOf W') * numerator (betaDiagramOf W').rotation →
      coframe (betaDiagramOf W) ≠ coframe (betaDiagramOf W') →
      Associated (coframe (betaDiagramOf W)) (numerator (betaDiagramOf W').rotation) := by
    intro W W' hWW hG
    have hirr := coframe_irreducible (betaDiagramOf_connected W) hn
    have hd : coframe (betaDiagramOf W) ∣
        coframe (betaDiagramOf W') * numerator (betaDiagramOf W').rotation := ⟨_, hWW.symm⟩
    rcases hirr.prime.dvd_or_dvd hd with h1 | h1
    · exact absurd (coframe_dvd_eq (betaDiagramOf_connected W) (betaDiagramOf_connected W') hn h1)
        hG
    · exact associated_numerator_of_dvd (betaDiagramOf_connected W').rotation hirr h1
  exact ⟨hn, key hid hneq, key hid.symm (Ne.symm hneq)⟩

end Crossed

end SkewRibbonRecognition.Endpoints
