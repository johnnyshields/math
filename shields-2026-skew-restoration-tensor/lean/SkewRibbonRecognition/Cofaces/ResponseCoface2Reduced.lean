-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ResponseCoface2Reduced.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ResponseCoface2Reduced.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ResponseCoface2Reduced.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import SkewRibbonRecognition.Cofaces.ResponseCoface2Deriv
import SkewRibbonRecognition.Comparison.RationalField

/-!
# Outside-constant elements of the coordinate field are reduced fractions off the outside variables

Formalizes the fraction-field half of the passage, used by the response-to-coface links of
`shields-2026-skew-ribbon-recognition.tex` (`ph:zero-matrix`, `ph:ordinary-zero`), from a response
entry with vanishing partial derivatives in the outside coordinates to an entry that is unchanged
when the outside coordinates are specialized.

* `dvd_pderiv_imp_eq_zero`: over `ℚ`, a polynomial dividing its own partial derivative has
  vanishing partial derivative.
* `exists_reduced_of_partialField_eq_zero`: an element of `CoordField ι` killed by `∂/∂x_k` for
  every `k` in a set `T` is a quotient of polynomials with no variable in `T` (the coprime
  representative `IsFractionRing.num / IsFractionRing.den`).
* `specialize_fixed`: such an element is unchanged by every algebra substitution fixing the
  variables outside `T`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewRibbonRecognition.Comparison

/-- Every exponent in the support of `∂/∂x_i p` is one below an exponent in the support of `p`. -/
theorem succ_le_degreeOf_of_mem_support_pderiv {σ : Type*} {i : σ} {p : MvPolynomial σ ℚ}
    {m : σ →₀ ℕ} (hm : m ∈ (pderiv i p).support) : m i + 1 ≤ degreeOf i p := by
  classical
  have hc : (pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h1 : p.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hc
  have := monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr h1)
  simpa using this

/-- A polynomial over `ℚ` dividing its own partial derivative has zero partial derivative. -/
theorem dvd_pderiv_imp_eq_zero {σ : Type*} {i : σ} {p : MvPolynomial σ ℚ}
    (h : p ∣ pderiv i p) : pderiv i p = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm⟩ := h
  have hp : p ≠ 0 := by rintro rfl; exact hne (by simp)
  have hm0 : m ≠ 0 := by rintro rfl; exact hne (by simpa using hm)
  have h1 : degreeOf i (pderiv i p) = degreeOf i p + degreeOf i m := by
    rw [hm]; exact degreeOf_mul_eq hp hm0
  obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hne
  have h2 := succ_le_degreeOf_of_mem_support_pderiv hm'
  have h3 : degreeOf i (pderiv i p) ≤ degreeOf i p - 1 := by
    rw [degreeOf_le_iff]
    intro m'' hm''
    have := succ_le_degreeOf_of_mem_support_pderiv hm''
    omega
  omega

/-- A coprime representative of an element killed by `∂/∂x_k` has no `x_k`. -/
theorem notMem_vars_num_den {ι : Type*} {k : ι} {a : CoordField ι}
    (h : partialField k a = 0) :
    k ∉ (IsFractionRing.num (MvPolynomial ι ℚ) a).vars ∧
      k ∉ (IsFractionRing.den (MvPolynomial ι ℚ) a : MvPolynomial ι ℚ).vars := by
  classical
  set p := IsFractionRing.num (MvPolynomial ι ℚ) a with hp
  set q : MvPolynomial ι ℚ := (IsFractionRing.den (MvPolynomial ι ℚ) a : MvPolynomial ι ℚ) with hq
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (MvPolynomial ι ℚ) a).2
  have hrel : IsRelPrime p q := IsFractionRing.num_den_reduced _ a
  have hrep : a = algebraMap (MvPolynomial ι ℚ) (CoordField ι) p /
      algebraMap (MvPolynomial ι ℚ) (CoordField ι) q :=
    (IsFractionRing.mk'_num_den' (MvPolynomial ι ℚ) a).symm
  have hinj := IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι)
  have hqne : algebraMap (MvPolynomial ι ℚ) (CoordField ι) q ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hq0
  have hd : partialField k (algebraMap (MvPolynomial ι ℚ) (CoordField ι) p /
      algebraMap (MvPolynomial ι ℚ) (CoordField ι) q) = 0 := by rw [← hrep]; exact h
  have hq' : partialField k (algebraMap _ (CoordField ι) q) =
      algebraMap _ (CoordField ι) (pderiv k q) := partialField_algebraMap k q
  have hp' : partialField k (algebraMap _ (CoordField ι) p) =
      algebraMap _ (CoordField ι) (pderiv k p) := partialField_algebraMap k p
  have hdiv := (partialField k).leibniz_div
  have key : algebraMap _ (CoordField ι) (pderiv k p * q) =
      algebraMap _ (CoordField ι) (p * pderiv k q) := by
    have h0 : algebraMap _ (CoordField ι) (pderiv k p) * algebraMap _ (CoordField ι) q -
        algebraMap _ (CoordField ι) p * algebraMap _ (CoordField ι) (pderiv k q) = 0 := by
      have := hd
      rw [show algebraMap (MvPolynomial ι ℚ) (CoordField ι) p /
        algebraMap (MvPolynomial ι ℚ) (CoordField ι) q = _ from rfl] at this
      have e : partialField k (algebraMap (MvPolynomial ι ℚ) (CoordField ι) p *
          (algebraMap (MvPolynomial ι ℚ) (CoordField ι) q)⁻¹) = 0 := by
        rw [← div_eq_mul_inv]; exact this
      rw [Derivation.leibniz, Derivation.leibniz_inv, hp', hq'] at e
      simp only [smul_eq_mul] at e
      field_simp at e
      linear_combination e
    simp only [map_mul]
    linear_combination h0
  have key' : pderiv k p * q = p * pderiv k q := hinj key
  have h1 : p ∣ pderiv k p := by
    have : p ∣ pderiv k p * q := ⟨pderiv k q, key'.symm ▸ rfl⟩
    exact hrel.dvd_of_dvd_mul_right this
  have h2 : q ∣ pderiv k q := by
    have : q ∣ pderiv k q * p := ⟨pderiv k p, by rw [mul_comm, ← key', mul_comm]⟩
    exact hrel.symm.dvd_of_dvd_mul_right this
  exact ⟨notMem_vars_of_pderiv_eq_zero (dvd_pderiv_imp_eq_zero h1),
    notMem_vars_of_pderiv_eq_zero (dvd_pderiv_imp_eq_zero h2)⟩

/-- An element of `CoordField ι` killed by `∂/∂x_k` for every `k` in `T` is a quotient of
polynomials involving no variable of `T`. -/
theorem exists_reduced_of_partialField_eq_zero {ι : Type*} (T : Set ι) {a : CoordField ι}
    (h : ∀ k ∈ T, partialField k a = 0) :
    ∃ p q : MvPolynomial ι ℚ, q ≠ 0 ∧
      a = algebraMap (MvPolynomial ι ℚ) (CoordField ι) p /
        algebraMap (MvPolynomial ι ℚ) (CoordField ι) q ∧
      ∀ k ∈ T, k ∉ p.vars ∧ k ∉ q.vars :=
  ⟨IsFractionRing.num (MvPolynomial ι ℚ) a,
    (IsFractionRing.den (MvPolynomial ι ℚ) a : MvPolynomial ι ℚ),
    nonZeroDivisors.ne_zero (IsFractionRing.den (MvPolynomial ι ℚ) a).2,
    (IsFractionRing.mk'_num_den' (MvPolynomial ι ℚ) a).symm,
    fun k hk => notMem_vars_num_den (h k hk)⟩

/-- A substitution fixing the variables outside `T` fixes every polynomial with no variable in
`T`. -/
theorem substitution_fixes_of_disjoint {ι : Type*} (T : Set ι)
    (φ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ) (hφ : ∀ j, j ∉ T → φ (X j) = X j)
    {p : MvPolynomial ι ℚ} (hp : ∀ k ∈ T, k ∉ p.vars) : φ p = p := by
  classical
  conv_lhs => rw [MvPolynomial.aeval_unique φ]
  conv_rhs => rw [← MvPolynomial.aeval_X_left_apply p]
  unfold MvPolynomial.aeval
  refine MvPolynomial.eval₂_congr _ _ _ ?_
  intro i c hi hc
  have hiv : i ∈ p.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hi⟩
  have hiT : i ∉ T := fun hiT => hp i hiT hiv
  exact hφ i hiT

/-- **Specialization invariance.**  An element of `CoordField ι` killed by `∂/∂x_k` for every `k`
in `T` is a quotient of polynomials unchanged by every substitution fixing the variables outside
`T`, whose specialized denominator is therefore nonzero and whose specialized quotient is the
element itself. -/
theorem partialField_eq_zero_specialize {ι : Type*} (T : Set ι) {a : CoordField ι}
    (h : ∀ k ∈ T, partialField k a = 0) :
    ∃ p q : MvPolynomial ι ℚ, q ≠ 0 ∧
      a = algebraMap (MvPolynomial ι ℚ) (CoordField ι) p /
        algebraMap (MvPolynomial ι ℚ) (CoordField ι) q ∧
      ∀ φ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ, (∀ j, j ∉ T → φ (X j) = X j) →
        φ q ≠ 0 ∧ a = algebraMap (MvPolynomial ι ℚ) (CoordField ι) (φ p) /
          algebraMap (MvPolynomial ι ℚ) (CoordField ι) (φ q) := by
  obtain ⟨p, q, hq, ha, hv⟩ := exists_reduced_of_partialField_eq_zero T h
  refine ⟨p, q, hq, ha, fun φ hφ => ?_⟩
  rw [substitution_fixes_of_disjoint T φ hφ (fun k hk => (hv k hk).1),
    substitution_fixes_of_disjoint T φ hφ (fun k hk => (hv k hk).2)]
  exact ⟨hq, ha⟩

end SkewRibbonRecognition
