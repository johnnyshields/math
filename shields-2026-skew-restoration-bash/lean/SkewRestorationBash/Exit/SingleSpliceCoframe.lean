/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewRestorationBash.SelfRotation

/-!
# Block-triangular solves for the coframes of a splice

The complete proper matrix of a splice `A ⋆ B` is block lower triangular, with the proper matrix
of `A` as its leading block.  A solve against it therefore returns, on the leading block, the
solve against `A` alone.  This is the linear-algebra content of "the forward coframe of the splice
agrees with that of `A` below the seam".
-/

namespace SkewRestorationBash

namespace SpliceCoframe

open Matrix

variable {F : Type*} [Field F]

/-- The leading block of a block lower triangular solve is the solve against the leading block. -/
theorem inv_mulVec_block_left {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) F)
    (hM : M.det ≠ 0) (M₁ : Matrix (Fin p) (Fin p) F) (hM₁ : M₁.det ≠ 0) (b : Fin (p + q) → F)
    (hblk : ∀ i j, M (Fin.castAdd q i) (Fin.castAdd q j) = M₁ i j)
    (hz : ∀ i (j : Fin q), M (Fin.castAdd q i) (Fin.natAdd p j) = 0) (i : Fin p) :
    (M⁻¹ *ᵥ b) (Fin.castAdd q i) = (M₁⁻¹ *ᵥ fun i => b (Fin.castAdd q i)) i := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hM₁u : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁
  set y := M⁻¹ *ᵥ b with hy
  have hMy : M *ᵥ y = b := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
  have h1 : M₁ *ᵥ (fun i => y (Fin.castAdd q i)) = fun i => b (Fin.castAdd q i) := by
    funext i'
    have := congrFun hMy (Fin.castAdd q i')
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at this
    simp only [hz, hblk, zero_mul, Finset.sum_const_zero, add_zero] at this
    exact this
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM₁u, Matrix.one_mulVec]

/-- The trailing block of a block lower triangular left solve is the left solve against the
trailing block. -/
theorem vecMul_inv_block_right {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) F)
    (hM : M.det ≠ 0) (M₂ : Matrix (Fin q) (Fin q) F) (hM₂ : M₂.det ≠ 0) (w : Fin (p + q) → F)
    (hblk : ∀ i j, M (Fin.natAdd p i) (Fin.natAdd p j) = M₂ i j)
    (hz : ∀ (i : Fin p) j, M (Fin.castAdd q i) (Fin.natAdd p j) = 0) (j : Fin q) :
    (w ᵥ* M⁻¹) (Fin.natAdd p j) = ((fun j => w (Fin.natAdd p j)) ᵥ* M₂⁻¹) j := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hM₂u : IsUnit M₂.det := isUnit_iff_ne_zero.mpr hM₂
  set v := w ᵥ* M⁻¹ with hv
  have hvM : v ᵥ* M = w := by
    rw [hv, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hMu, Matrix.vecMul_one]
  have h1 : (fun i => v (Fin.natAdd p i)) ᵥ* M₂ = fun j => w (Fin.natAdd p j) := by
    funext j'
    have := congrFun hvM (Fin.natAdd p j')
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_add] at this
    simp only [hz, hblk, mul_zero, Finset.sum_const_zero, zero_add] at this
    exact this
  rw [← h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM₂u, Matrix.vecMul_one]

open SkewGluing SkewRibbonPeriod.Response

/-- The forward coframe of a splice agrees with that of its leading factor below the seam. -/
theorem splice_forward_coframe_prefix {p q : ℕ} (I₁ C₁ : Fin p → ℤ) (I₂ C₂ : Fin q → ℤ) (N : ℤ)
    (hκ : (jtMatrix (Fin.append I₁ I₂) (Fin.append C₁ C₂)).det ≠ 0)
    (hκ₁ : (jtMatrix I₁ C₁).det ≠ 0)
    (hz : ∀ i j, I₁ i - C₂ j < 0) (hC₁ : ∀ j, C₁ j < N) (hC₂ : ∀ j, N ≤ C₂ j) (k : ℕ)
    (hk : (k : ℤ) < N) :
    (srcR (Fin.append I₁ I₂) (Fin.append C₁ C₂)).coeff k = (srcR I₁ C₁).coeff k := by
  have hU : ∀ i, srcU (Fin.append I₁ I₂) (Fin.append C₁ C₂) (Fin.castAdd q i) =
      srcU I₁ C₁ i := by
    intro i
    unfold srcU
    have hb : (fun i : Fin p => srcB (Fin.append I₁ I₂) (Fin.castAdd q i)) = srcB I₁ :=
      funext fun i => by simp [srcB]
    rw [← hb]
    refine inv_mulVec_block_left _ (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ)) _
      (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ₁)) (srcB (Fin.append I₁ I₂)) ?_ ?_ i
    · intro a b; simp [srcMat, jtMatrix]
    · intro a b; simp [srcMat, jtMatrix, hh_of_neg (hz a b)]
  unfold srcR
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Fin.sum_univ_add]
  simp only [Polynomial.coeff_C_mul_X_pow, Fin.append_left, Fin.append_right, hU]
  have : ∀ j : Fin q, (if k = (C₂ j).toNat then srcU (Fin.append I₁ I₂) (Fin.append C₁ C₂)
      (Fin.natAdd p j) else 0) = 0 := fun j => by
    rw [if_neg]; have := hC₂ j; omega
  simp [this]

/-- The reflected coframe of a splice agrees with that of its trailing factor through its span. -/
theorem splice_reflected_coframe_block {p q : ℕ} (I₁ C₁ : Fin p → ℤ) (I₂ C₂ : Fin q → ℤ)
    (N dB : ℤ)
    (hκ : (jtMatrix (Fin.append I₁ fun i => N + I₂ i) (Fin.append C₁ fun j => N + C₂ j)).det ≠ 0)
    (hκ₂ : (jtMatrix I₂ C₂).det ≠ 0)
    (hz : ∀ i j, I₁ i - (N + C₂ j) < 0) (hI₁ : ∀ i, I₁ i < N) (k : ℕ) (hk : (k : ℤ) ≤ dB) :
    (srcL (Fin.append I₁ fun i => N + I₂ i) (Fin.append C₁ fun j => N + C₂ j) (N + dB)).coeff k =
      (srcL I₂ C₂ dB).coeff k := by
  have hV : ∀ j, srcV (Fin.append I₁ fun i => N + I₂ i) (Fin.append C₁ fun j => N + C₂ j)
      (N + dB) (Fin.natAdd p j) = srcV I₂ C₂ dB j := by
    intro j
    unfold srcV
    have hw : (fun j : Fin q => srcW (Fin.append C₁ fun j => N + C₂ j) (N + dB)
        (Fin.natAdd p j)) = srcW C₂ dB := funext fun j => by
      simp [srcW]
    rw [← hw]
    refine vecMul_inv_block_right _ (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ)) _
      (isUnit_iff_ne_zero.mp (srcMat_unit _ _ hκ₂))
      (srcW (Fin.append C₁ fun j => N + C₂ j) (N + dB)) ?_ ?_ j
    · intro a b; simp [srcMat, jtMatrix]
    · intro a b; simp [srcMat, jtMatrix, hh_of_neg (hz a b)]
  unfold srcL
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Fin.sum_univ_add]
  simp only [Polynomial.coeff_C_mul_X_pow, Fin.append_left, Fin.append_right, hV]
  have h1 : ∀ i : Fin p, (if k = (N + dB - I₁ i).toNat then
      srcV (Fin.append I₁ fun i => N + I₂ i) (Fin.append C₁ fun j => N + C₂ j) (N + dB)
        (Fin.castAdd q i) else 0) = 0 := fun i => by
    rw [if_neg]; have := hI₁ i; omega
  simp [h1]

end SpliceCoframe

end SkewRestorationBash
