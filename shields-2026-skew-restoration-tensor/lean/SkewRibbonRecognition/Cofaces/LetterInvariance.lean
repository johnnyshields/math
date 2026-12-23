-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LetterInvariance.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LetterInvariance.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LetterInvariance.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.FixedCap.LetterField
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# A top letter is transcendental over the letters below it

Formalizes the independence step used by the response-to-coface links of
`shields-2026-skew-ribbon-recognition.tex` (`ph:zero-matrix`, `ph:ordinary-zero`): a relation
`∑ a_i h_N^i = 0` with every `a_i` a polynomial in the letters `h_j`, `j < N`, has every `a_i = 0`
(`coeff_eq_zero_of_sum_top`).  Over the fraction field this says that the top letter `h_N` is
transcendental over `letterField N` (`eval_top_eq_zero`), which excludes a nonconstant dependence
of an element of `letterField N` on the clock `R = c₀ h_N + ρ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap MvPolynomial

/-- **A relation in the top letter with coefficients below it is trivial.** -/
theorem coeff_eq_zero_of_sum_top (N n : ℕ) (a : ℕ → CohRing)
    (ha : ∀ i, (a i).vars ⊆ Finset.range N)
    (h : ∑ i ∈ Finset.range n, a i * (X N : CohRing) ^ i = 0) :
    ∀ i < n, a i = 0 := by
  classical
  set B := MvPolynomial.supported ℚ (↑(Finset.range N) : Set ℕ) with hB
  have hind : AlgebraicIndependent ℚ (X : ℕ → CohRing) := MvPolynomial.algebraicIndependent_X ℕ ℚ
  have htr : Transcendental B (X N : CohRing) := by
    have := hind.transcendental_adjoin (s := (↑(Finset.range N) : Set ℕ)) (i := N)
      (by simp)
    rwa [← MvPolynomial.supported_eq_adjoin_X] at this
  have hmem : ∀ i, a i ∈ B := fun i =>
    (MvPolynomial.mem_supported (R := ℚ)).2 (fun j hj => by simpa using ha i hj)
  let Pl : Polynomial B := ∑ i ∈ Finset.range n, Polynomial.monomial i ⟨a i, hmem i⟩
  have hev : Polynomial.aeval (X N : CohRing) Pl = 0 := by
    simp only [Pl, map_sum, Polynomial.aeval_monomial]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hP0 : Pl = 0 := by
    by_contra hne
    exact htr ⟨Pl, hne, hev⟩
  intro i hi
  have := congrArg (fun q => Polynomial.coeff q i) hP0
  simp only [Pl, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_ite_eq' (Finset.range n) i, ite_eq_left (Finset.mem_range.2 hi)] at this
  exact congrArg Subtype.val this

private noncomputable abbrev embC : CohRing →+* CohField := algebraMap CohRing CohField

private theorem embC_injective : Function.Injective embC :=
  IsFractionRing.injective CohRing CohField

/-- **The top letter `h_N` is transcendental over `letterField N`.**  A polynomial `T` with
coefficients in `letterField N` that vanishes at `h_N` is zero. -/
theorem eq_zero_of_eval_top (N : ℕ) (T : Polynomial CohField)
    (hT : ∀ i, T.coeff i ∈ letterField N) (h : T.eval (cohLetters N) = 0) : T = 0 := by
  classical
  set n := T.natDegree + 1 with hn
  choose p q hp hq hq0 hx using fun i => exists_frac_of_mem_letterField (hT i)
  set D : CohRing := ∏ i ∈ Finset.range n, q i with hD
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hq0 k
  have hDe : embC D ≠ 0 := (map_ne_zero_iff _ embC_injective).2 hDne
  let a : ℕ → CohRing := fun i => p i * ∏ k ∈ (Finset.range n).erase i, q k
  have hay : ∀ i ∈ Finset.range n, embC (a i) = embC D * T.coeff i := by
    intro i hi
    have hqj : embC (q i) ≠ 0 := (map_ne_zero_iff _ embC_injective).2 (hq0 i)
    have hprod : D = q i * ∏ k ∈ (Finset.range n).erase i, q k :=
      (Finset.mul_prod_erase (Finset.range n) q hi).symm
    simp only [a, hprod, map_mul, hx i]
    field_simp
  have hva : ∀ i, (a i).vars ⊆ Finset.range N := by
    intro i
    refine (vars_mul _ _).trans (Finset.union_subset (hp i) ?_)
    refine (vars_prod _).trans ?_
    intro j hj
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hj
    exact hq k hk
  have hsum : ∑ i ∈ Finset.range n, a i * (X N : CohRing) ^ i = 0 := by
    apply embC_injective
    rw [map_sum, map_zero]
    have hev : T.eval (cohLetters N) = ∑ i ∈ Finset.range n, T.coeff i * cohLetters N ^ i := by
      rw [Polynomial.eval_eq_sum_range]
    have : ∀ i ∈ Finset.range n, embC (a i * (X N : CohRing) ^ i) =
        embC D * (T.coeff i * cohLetters N ^ i) := by
      intro i hi
      rw [map_mul, hay i hi, map_pow]
      have : embC (X N) = cohLetters N := rfl
      rw [this]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← hev, h, mul_zero]
  have hz := coeff_eq_zero_of_sum_top N n a hva hsum
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i < n
  · have := hay i (Finset.mem_range.2 hi)
    rw [hz i hi, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hDe
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem letterField_mono {m N : ℕ} (h : m ≤ N) : letterField m ≤ letterField N :=
  Subfield.closure_mono (Set.image_mono fun j hj => lt_of_lt_of_le hj h)

/-- The coefficients of a composition with an affine map over a subfield stay in the subfield. -/
theorem coeff_comp_affine_mem (F : Subfield CohField) (U : Polynomial CohField)
    (hU : ∀ i, U.coeff i ∈ F) {a b : CohField} (ha : a ∈ F) (hb : b ∈ F) (i : ℕ) :
    (U.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff i ∈ F := by
  obtain ⟨U', hU'⟩ : ∃ U' : Polynomial F, U'.map F.subtype = U := by
    refine Polynomial.lifts_iff_coeff_lifts _ |>.2 fun n => ?_
    exact ⟨⟨_, hU n⟩, rfl⟩
  set A' : Polynomial F := Polynomial.C ⟨a, ha⟩ * Polynomial.X + Polynomial.C ⟨b, hb⟩
  have hA : A'.map F.subtype = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    simp [A']
  rw [← hU', ← hA, ← Polynomial.map_comp, Polynomial.coeff_map]
  exact ((U'.comp A').coeff i).2

/-- **A rational function of the clock `R = c₀ h_N + ρ` that lies in `letterField N` lies in the
smaller field of its coefficients.**  If `x ∈ letterField N`, `c₀ ≠ 0` and `ρ` lie in
`letterField N`, and `x · Q(R) = P(R)` with `Q(R) ≠ 0` and the coefficients of `P`, `Q` in
`letterField m`, `m ≤ N`, then `x ∈ letterField m`. -/
theorem mem_of_clock_rational {m N : ℕ} (hmN : m ≤ N) {c0 ρ x : CohField}
    (hc0 : c0 ∈ letterField N) (hc0ne : c0 ≠ 0) (hρ : ρ ∈ letterField N)
    (hx : x ∈ letterField N) {P Q : Polynomial CohField}
    (hP : ∀ i, P.coeff i ∈ letterField m) (hQ : ∀ i, Q.coeff i ∈ letterField m)
    (hQR : Q.eval (c0 * cohLetters N + ρ) ≠ 0)
    (hrel : x * Q.eval (c0 * cohLetters N + ρ) = P.eval (c0 * cohLetters N + ρ)) :
    x ∈ letterField m := by
  set U : Polynomial CohField := P - Polynomial.C x * Q with hUdef
  have hUc : ∀ i, U.coeff i ∈ letterField N := by
    intro i
    rw [hUdef, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact Subfield.sub_mem _ (letterField_mono hmN (hP i))
      (Subfield.mul_mem _ hx (letterField_mono hmN (hQ i)))
  set T : Polynomial CohField := U.comp (Polynomial.C c0 * Polynomial.X + Polynomial.C ρ) with hT
  have hTc : ∀ i, T.coeff i ∈ letterField N := fun i =>
    coeff_comp_affine_mem _ U hUc hc0 hρ i
  have hTev : T.eval (cohLetters N) = 0 := by
    rw [hT, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hUdef]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← hrel]; ring
  have hT0 : T = 0 := eq_zero_of_eval_top N T hTc hTev
  have hU0 : U = 0 := by
    have hinv : (Polynomial.C c0 * Polynomial.X + Polynomial.C ρ).comp
        (Polynomial.C c0⁻¹ * Polynomial.X - Polynomial.C (c0⁻¹ * ρ)) = Polynomial.X := by
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      have : Polynomial.C c0 * (Polynomial.C c0⁻¹ * Polynomial.X - Polynomial.C (c0⁻¹ * ρ)) +
          Polynomial.C ρ = Polynomial.C (c0 * c0⁻¹) * Polynomial.X -
          Polynomial.C (c0 * (c0⁻¹ * ρ)) + Polynomial.C ρ := by
        simp only [Polynomial.C_mul]; ring
      rw [this, mul_inv_cancel₀ hc0ne, ← mul_assoc, mul_inv_cancel₀ hc0ne]
      simp
    have := congrArg (fun q => q.comp (Polynomial.C c0⁻¹ * Polynomial.X -
      Polynomial.C (c0⁻¹ * ρ))) hT0
    simp only [hT, Polynomial.comp_assoc, hinv, Polynomial.comp_X, Polynomial.zero_comp] at this
    exact this
  have hPQ : ∀ i, P.coeff i = x * Q.coeff i := by
    intro i
    have := congrArg (fun q => Polynomial.coeff q i) hU0
    simp only [hUdef, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
    exact sub_eq_zero.1 this
  have hQne : Q ≠ 0 := fun h => hQR (by rw [h]; simp)
  obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hQne (Polynomial.ext fun i => by simpa using hall i)
  have : x = P.coeff i / Q.coeff i := by
    rw [hPQ i]; field_simp
  rw [this]
  exact Subfield.div_mem _ (hP i) (hQ i)

end SkewRibbonRecognition
