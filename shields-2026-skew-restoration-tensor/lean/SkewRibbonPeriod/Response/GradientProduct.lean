-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/GradientProduct.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/GradientProduct.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/GradientProduct.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.FractionDerivation
import SkewRibbonPeriod.Response.SchurGradient
import SkewRibbonPeriod.Response.ShiftedGradient
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The whole source gradient

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The whole source gradient"), `eq:schur-complement` in its
quotient form and `eq:gradient-product`.

For lists `I`, `C` of equal length put `A = JT(I, C)`, `b = (h_i)_{i∈I}`, `w = (h_{N-j})_{j∈C}` and
`f = h_N - w A⁻¹ b` in the fraction field of the ring of symmetric functions.  With
`u = A⁻¹ b`, `v = w A⁻¹` and the endpoint coframes
`R(z) = 1 - ∑_j u_j z^j`, `L(z) = 1 - ∑_i v_i z^{N-i}`, the partial derivative of `f` in `h_m` is
the coefficient of `z^{N-m}` in `R L`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix

/-- The fraction field of the ring of symmetric functions. -/
abbrev LamK : Type := FractionRing Lambda

noncomputable instance : Algebra Lambda LamK := inferInstance

/-- The coefficient embedding. -/
noncomputable abbrev iota : Lambda →+* LamK := algebraMap Lambda LamK

/-- `∂_{h_m}`, extended to the fraction field. -/
noncomputable def gradK (m : ℕ+) : Derivation ℚ LamK LamK := fracDer (pderiv m)

theorem gradK_iota_hh (m : ℕ+) (z : ℤ) :
    gradK m (iota (hh z)) = if z = (m : ℕ) then 1 else 0 := by
  unfold gradK
  rw [fracDer_algebraMap]
  rcases lt_trichotomy z 0 with h | h | h
  · rw [hh_of_neg h, map_zero, map_zero, if_neg (by omega)]
  · subst h
    rw [hh_zero, Derivation.map_one_eq_zero, map_zero, if_neg (by have := m.pos; omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, pderiv_X]
    by_cases hk : k = m
    · subst hk; simp
    · rw [if_neg (by intro e; exact hk (PNat.coe_injective (by exact_mod_cast e)))]
      simp [Pi.single_apply, Ne.symm hk]

section Gradient

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The Jacobi--Trudi matrix `A_S = JT(I, C)` over the fraction field. -/
noncomputable def srcMat : Matrix (Fin n) (Fin n) LamK := (jtMatrix I C).map iota

/-- `b = (h_i)_{i ∈ I}`. -/
noncomputable def srcB : Fin n → LamK := fun i => iota (hh (I i))

/-- `w = (h_{N-j})_{j ∈ C}`. -/
noncomputable def srcW : Fin n → LamK := fun j => iota (hh (N - C j))

/-- The normalized function `f_S = h_N - w A⁻¹ b` (`eq:schur-complement`). -/
noncomputable def srcF : LamK := iota (hh N) - srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ srcB I)

/-- `u = A⁻¹ b`. -/
noncomputable def srcU : Fin n → LamK := (srcMat I C)⁻¹ *ᵥ srcB I

/-- `v = w A⁻¹`. -/
noncomputable def srcV : Fin n → LamK := srcW C N ᵥ* (srcMat I C)⁻¹

theorem srcMat_unit (hκ : (jtMatrix I C).det ≠ 0) : IsUnit (srcMat I C).det := by
  unfold srcMat
  change IsUnit ((iota.mapMatrix (jtMatrix I C)).det)
  rw [← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hκ))

/-- The full gradient of `f_S` in `h_m`, with the inverse-motion term. -/
theorem gradK_srcF (hκ : (jtMatrix I C).det ≠ 0) (m : ℕ+) :
    gradK m (srcF I C N)
      = (if N = (m : ℕ) then 1 else 0)
        - ∑ j, (if N - C j = (m : ℕ) then srcU I C j else 0)
        - ∑ i, (if I i = (m : ℕ) then srcV I C N i else 0)
        + ∑ i, ∑ j, (if I i - C j = (m : ℕ) then srcV I C N i * srcU I C j else 0) := by
  have hM := srcMat_unit I C hκ
  unfold srcF
  rw [derivation_schur_complement (gradK m) (srcMat I C) hM (srcW C N) (srcB I) (iota (hh N))]
  have hD : ∀ i j, gradK m ((srcMat I C) i j) = if I i - C j = (m : ℕ) then 1 else 0 := by
    intro i j
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    rw [gradK_iota_hh]
  rw [gradK_iota_hh]
  have h1 : (fun i => gradK m (srcW C N i)) ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ srcB I)
      = ∑ j, (if N - C j = (m : ℕ) then srcU I C j else 0) := by
    simp only [dotProduct, srcW, gradK_iota_hh, srcU]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have h2 : srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ (fun i => gradK m (srcB I i)))
      = ∑ i, (if I i = (m : ℕ) then srcV I C N i else 0) := by
    rw [Matrix.dotProduct_mulVec]
    simp only [dotProduct, srcB, gradK_iota_hh, srcV]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have h3 : srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ (((srcMat I C).map fun x => gradK m x) *ᵥ
      ((srcMat I C)⁻¹ *ᵥ srcB I)))
      = ∑ i, ∑ j, (if I i - C j = (m : ℕ) then srcV I C N i * srcU I C j else 0) := by
    rw [Matrix.dotProduct_mulVec]
    change srcV I C N ⬝ᵥ (((srcMat I C).map fun x => gradK m x) *ᵥ srcU I C) = _
    simp only [dotProduct, mulVec, Matrix.map_apply, hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1, h2, h3]

/-- The upper endpoint coframe `R(z) = 1 - ∑_j u_j z^j`. -/
noncomputable def srcR : Polynomial LamK := 1 - ∑ j, Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat

/-- The lower endpoint coframe `L(z) = 1 - ∑_i v_i z^{N-i}`. -/
noncomputable def srcL : Polynomial LamK := 1 - ∑ i, Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat

/-- `eq:gradient-product`: `∂_{h_m} f_S = [z^{N-m}] R_S L_S`. -/
theorem gradient_product (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (hI : ∀ i, I i ≤ N)
    (m : ℕ+) (hm : ((m : ℕ) : ℤ) ≤ N) :
    gradK m (srcF I C N) = (srcR I C * srcL I C N).coeff (N - (m : ℕ)).toNat := by
  rw [gradK_srcF I C N hκ m]
  set P : Polynomial LamK := ∑ j, Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat with hP
  set Q : Polynomial LamK := ∑ i, Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat with hQ
  have e : srcR I C * srcL I C N = 1 - P - Q + P * Q := by
    unfold srcR srcL; ring
  rw [e, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one]
  have hPc : P.coeff (N - (m : ℕ)).toNat = ∑ j, (if N - C j = (m : ℕ) then srcU I C j else 0) := by
    rw [hP, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have := hC j
    by_cases h : N - C j = (m : ℕ)
    · rw [if_pos h, if_pos (by omega), mul_one]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  have hQc : Q.coeff (N - (m : ℕ)).toNat = ∑ i, (if I i = (m : ℕ) then srcV I C N i else 0) := by
    rw [hQ, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have := hI i
    by_cases h : I i = (m : ℕ)
    · rw [if_pos h, if_pos (by omega), mul_one]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  have hPQ : (P * Q).coeff (N - (m : ℕ)).toNat
      = ∑ i, ∑ j, (if I i - C j = (m : ℕ) then srcV I C N i * srcU I C j else 0) := by
    rw [hP, hQ, Finset.sum_mul_sum, Polynomial.finset_sum_coeff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat * (Polynomial.C (srcV I C N i)
        * Polynomial.X ^ (N - I i).toNat)
        = Polynomial.C (srcV I C N i * srcU I C j) * Polynomial.X ^ ((C j).toNat + (N - I i).toNat) := by
      rw [pow_add, Polynomial.C_mul]; ring
    rw [e2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h1 := hC j
    have h2 := hI i
    by_cases h : I i - C j = (m : ℕ)
    · rw [if_pos h, if_pos (by omega), mul_one]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  rw [hPc, hQc, hPQ]
  have : (if (N - (m : ℕ)).toNat = 0 then (1 : LamK) else 0) = if N = (m : ℕ) then 1 else 0 := by
    by_cases h : N = (m : ℕ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [this]

end Gradient

end SkewRibbonPeriod.Response
