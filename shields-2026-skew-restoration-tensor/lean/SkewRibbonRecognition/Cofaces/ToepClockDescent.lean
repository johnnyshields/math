-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepClockDescent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepClockDescent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepClockDescent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Const
import SkewRibbonRecognition.Comparison.LandingStageC2Coherent

/-!
# An element stationary along every coordinate but one is a rational function of that coordinate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing` ("the complete aliases put
each response `f` in `ℚ(ϑ)`"): an element of the rational coordinate field all of whose partial
derivations other than `∂/∂x_{c₀}` vanish is a quotient of two polynomials in `x_{c₀}` alone.

* `exists_poly_of_pderiv_eq_zero`: a polynomial stationary along every other variable is a
  polynomial in `x_{c₀}`.
* `exists_ratfun_of_partialField_eq_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι : Type*} [DecidableEq ι]

/-- A polynomial stationary along every variable other than `c₀` is a polynomial in `c₀`. -/
theorem exists_poly_of_pderiv_eq_zero (c₀ : ι) (f : MvPolynomial ι ℚ)
    (h : ∀ i, i ≠ c₀ → pderiv i f = 0) :
    ∃ P : Polynomial ℚ, f = Polynomial.eval₂ (C : ℚ →+* MvPolynomial ι ℚ) (X c₀) P := by
  classical
  have hsupp : ∀ m ∈ f.support, m = Finsupp.single c₀ (m c₀) := by
    intro m hm
    ext i
    by_cases hi : i = c₀
    · subst hi; simp
    · by_contra hne
      have hmi : m i ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp [Finsupp.single_apply, Ne.symm hi]
      have hle : Finsupp.single i 1 ≤ m := by
        rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr hmi
      have h1 := congrArg (fun p : MvPolynomial ι ℚ => p.coeff (m - Finsupp.single i 1)) (h i hi)
      simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
      have h0 : (0 : MvPolynomial ι ℚ).coeff (m - Finsupp.single i 1) = 0 := rfl
      rw [h0] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact (mem_support_iff.mp hm) h2
      · have h3 : (0 : ℚ) < (((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : ℚ) + 1 := by positivity
        exact h3.ne' h2
  refine ⟨∑ m ∈ f.support, Polynomial.monomial (m c₀) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Polynomial.eval₂_finset_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.eval₂_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, ← hsupp m hm]

/-- **An element of the rational coordinate field stationary along every coordinate but `c₀` is a
quotient of two polynomials in `x_{c₀}`.** -/
theorem exists_ratfun_of_partialField_eq_zero (x : CoordField ι) (c₀ : ι)
    (h : ∀ i, i ≠ c₀ → partialField i x = 0) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) ≠ 0 ∧
      x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) =
        P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) := by
  let _ : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  haveI := charZero_coordField ι
  set A := MvPolynomial ι ℚ
  set ι' := algebraMap A (CoordField ι) with hι
  set a : A := IsFractionRing.num A x
  set b : A := (IsFractionRing.den A x : A)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den A x).2
  have hxd : x = ι' a / ι' b := (IsFractionRing.mk'_num_den' A x).symm
  have hbne : ι' b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (CoordField ι))).mpr hb0
  have hxb : x * ι' b = ι' a := by rw [hxd]; field_simp
  have hrel : ∀ i, i ≠ c₀ → a * pderiv i b = b * pderiv i a := by
    intro i hi
    have h1 := congrArg (partialField i) hxb
    rw [Derivation.leibniz, h i hi, partialField_algebraMap, partialField_algebraMap] at h1
    simp only [smul_eq_mul, mul_zero, add_zero] at h1
    apply IsFractionRing.injective A (CoordField ι)
    rw [map_mul, map_mul, ← hι]
    calc ι' a * ι' (pderiv i b) = x * ι' b * ι' (pderiv i b) := by rw [hxb]
      _ = ι' b * (x * ι' (pderiv i b)) := by ring
      _ = ι' b * ι' (pderiv i a) := by rw [show ι' (pderiv i b) = _ from rfl] at h1 ⊢; rw [h1]
  have hdb : ∀ i, i ≠ c₀ → pderiv i b = 0 := by
    intro i hi
    by_contra hne
    have hdvd : b ∣ pderiv i b := by
      have : b ∣ a * pderiv i b := ⟨pderiv i a, hrel i hi⟩
      exact ((IsFractionRing.num_den_reduced A x).symm).dvd_of_dvd_mul_left this
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
    have h1 := degreeOf_mul_eq hb0 hq0 (n := i)
    rw [← hq] at h1
    have := degreeOf_pderiv_lt i b hne
    omega
  have hda : ∀ i, i ≠ c₀ → pderiv i a = 0 := fun i hi => by
    have := hrel i hi
    rw [hdb i hi, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  obtain ⟨P, hP⟩ := exists_poly_of_pderiv_eq_zero c₀ a hda
  obtain ⟨Q, hQ⟩ := exists_poly_of_pderiv_eq_zero c₀ b hdb
  have e : ∀ R : Polynomial ℚ, ι' (Polynomial.eval₂ (C : ℚ →+* A) (X c₀) R) =
      R.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) := fun R => by
    rw [Polynomial.hom_eval₂]
    have : ι'.comp (C : ℚ →+* A) = Rat.castHom (CoordField ι) := RingHom.ext_rat _ _
    rw [this]; rfl
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    apply hb0; rw [hQ]; simp
  refine ⟨P, Q, hQ0, ?_, ?_⟩
  · rw [← e, ← hQ]; exact hbne
  · rw [← e, ← e, ← hP, ← hQ]; exact hxb

end SkewRibbonRecognition.Comparison
