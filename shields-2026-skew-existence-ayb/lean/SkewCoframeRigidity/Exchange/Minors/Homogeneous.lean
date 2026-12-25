/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Homogeneous.lean (the cited common cut window of the coframe paper)
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Factors of a homogeneous polynomial are homogeneous

Used in `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`: a nontrivial
factorization of the homogeneous generic minor would specialize to a factorization by nonzero
homogeneous factors of positive degree.  Over an integral domain, every factor of a nonzero
homogeneous polynomial is homogeneous.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- The grading homomorphism `x_i ↦ x_i T` into polynomials over the ring. -/
noncomputable def gradeHom (σ K : Type*) [CommRing K] :
    MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

theorem gradeHom_monomial (m : σ →₀ ℕ) (c : K) :
    gradeHom σ K (monomial m c) = Polynomial.C (monomial m c) * Polynomial.X ^ m.degree := by
  unfold gradeHom
  rw [aeval_monomial]
  simp only [Finsupp.prod]
  have : ∀ i ∈ m.support, (Polynomial.C (X i : MvPolynomial σ K) * Polynomial.X) ^ m i =
      Polynomial.C ((X i) ^ m i) * Polynomial.X ^ m i := fun i _ => by
    rw [mul_pow, Polynomial.C_pow]
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have h1 : (∑ i ∈ m.support, m i) = m.degree := rfl
  rw [h1, monomial_eq, Polynomial.C_mul]
  have h3 : ∏ i ∈ m.support, (X i : MvPolynomial σ K) ^ m i =
      m.prod fun n e => X n ^ e := rfl
  rw [h3, Polynomial.algebraMap_apply]
  simp [algebraMap_eq]
  ring

theorem gradeHom_homogeneous {φ : MvPolynomial σ K} {d : ℕ} (hφ : φ.IsHomogeneous d) :
    gradeHom σ K φ = Polynomial.C φ * Polynomial.X ^ d := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  have : ∀ m ∈ φ.support, gradeHom σ K (monomial m (φ.coeff m)) =
      Polynomial.C (monomial m (φ.coeff m)) * Polynomial.X ^ d := by
    intro m hm
    have h1 : m.degree = d := (hφ.degree_eq_sum_deg_support hm).symm
    rw [gradeHom_monomial, h1]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum, ← φ.as_sum]

theorem coeff_gradeHom (φ : MvPolynomial σ K) (d : ℕ) :
    (gradeHom σ K φ).coeff d = homogeneousComponent d φ := by
  conv_lhs => rw [← sum_homogeneousComponent φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have : ∀ e ∈ Finset.range (φ.totalDegree + 1), (gradeHom σ K (homogeneousComponent e φ)).coeff d =
      if e = d then homogeneousComponent e φ else 0 := by
    intro e _
    rw [gradeHom_homogeneous (homogeneousComponent_isHomogeneous e φ), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases h : d = e
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl this]
  by_cases hd : d ∈ Finset.range (φ.totalDegree + 1)
  · rw [Finset.sum_ite_eq' ]; simp [hd]
  · rw [Finset.sum_eq_zero]
    · rw [homogeneousComponent_eq_zero]
      have := Finset.mem_range.not.mp hd
      omega
    · intro e he
      have : e ≠ d := fun h => hd (h ▸ he)
      simp [this]

theorem gradeHom_ne_zero {φ : MvPolynomial σ K} (hφ : φ ≠ 0) : gradeHom σ K φ ≠ 0 := by
  intro h0
  apply hφ
  rw [← sum_homogeneousComponent φ]
  refine Finset.sum_eq_zero fun d _ => ?_
  have := congrArg (fun q => q.coeff d) h0
  simpa [coeff_gradeHom] using this

/-- A polynomial whose grading is a single monomial in `T` is homogeneous. -/
theorem isHomogeneous_of_grade {φ : MvPolynomial σ K} {a : ℕ}
    (h : ∀ e, e ≠ a → (gradeHom σ K φ).coeff e = 0) : φ.IsHomogeneous a := by
  have h1 : ∀ e, e ≠ a → homogeneousComponent e φ = 0 := fun e he => by
    rw [← coeff_gradeHom]; exact h e he
  have : φ = homogeneousComponent a φ := by
    conv_lhs => rw [← sum_homogeneousComponent φ]
    rw [Finset.sum_eq_single a (fun e _ he => h1 e he)]
    intro ha
    have := Finset.mem_range.not.mp ha
    rw [homogeneousComponent_eq_zero]
    omega
  rw [this]
  exact homogeneousComponent_isHomogeneous a φ

/-- Over a field, every factor of a nonzero homogeneous polynomial is homogeneous. -/
theorem isHomogeneous_factor {f g h : MvPolynomial σ K} {D : ℕ} (hf : f.IsHomogeneous D)
    (hf0 : f ≠ 0) (hfgh : f = g * h) :
    ∃ a b : ℕ, g.IsHomogeneous a ∧ h.IsHomogeneous b ∧ a + b = D := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hfgh; exact hf0 hfgh
  have hh0 : h ≠ 0 := by rintro rfl; simp at hfgh; exact hf0 hfgh
  have hP : gradeHom σ K g * gradeHom σ K h = Polynomial.monomial D f := by
    rw [← map_mul, ← hfgh, gradeHom_homogeneous hf, Polynomial.C_mul_X_pow_eq_monomial]
  have hP0 := gradeHom_ne_zero hg0
  have hQ0 := gradeHom_ne_zero hh0
  have e1 := Polynomial.natDegree_mul hP0 hQ0
  have e2 := Polynomial.natTrailingDegree_mul hP0 hQ0
  rw [hP, Polynomial.natDegree_monomial_eq D hf0] at e1
  rw [hP, Polynomial.natTrailingDegree_monomial hf0] at e2
  have l1 := Polynomial.natTrailingDegree_le_natDegree (gradeHom σ K g)
  have l2 := Polynomial.natTrailingDegree_le_natDegree (gradeHom σ K h)
  have a1 : (gradeHom σ K g).natTrailingDegree = (gradeHom σ K g).natDegree := by omega
  have a2 : (gradeHom σ K h).natTrailingDegree = (gradeHom σ K h).natDegree := by omega
  refine ⟨(gradeHom σ K g).natDegree, (gradeHom σ K h).natDegree, ?_, ?_, by omega⟩
  · refine isHomogeneous_of_grade fun e he => ?_
    rcases lt_or_gt_of_ne he with hlt | hgt
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  · refine isHomogeneous_of_grade fun e he => ?_
    rcases lt_or_gt_of_ne he with hlt | hgt
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

end SkewCoframeRigidity.Exchange
