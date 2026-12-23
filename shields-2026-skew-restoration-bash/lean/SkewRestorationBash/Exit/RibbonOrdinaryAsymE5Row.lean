/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurnAlgebra
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFramesBuild

/-!
# The common outgoing row from the half-turn relation of the zero references

If the zero references of the two readings are half-turn conjugates in the product gauge `Gw`, and the
tensor row is the last row of `Gw`, then the outgoing rows of the two readings agree.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Outgoing

variable {K : Type*} [Field K] {w : ℕ}

theorem zeroConnection_mulVec_e0 (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    zeroConnection Z *ᵥ Pi.single (0 : Fin (w + 1)) (1 : K) =
      Z *ᵥ Pi.single (Fin.last w) (1 : K) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, zeroConnection, Shields.toeplitzLower_apply]
  rw [if_pos (by simp)]
  simp [columnCoefficients, i.isLt, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The last row of a lower Toeplitz matrix is its first column, reversed. -/
theorem toeplitz_last_row (a : ℕ → K) (j : Fin (w + 1)) :
    Shields.toeplitzLower a (w + 1) (Fin.last w) j =
      (Shields.toeplitzLower a (w + 1) *ᵥ Pi.single (0 : Fin (w + 1)) (1 : K)) j.rev := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Shields.toeplitzLower_apply, Fin.val_last,
    Fin.val_rev, Fin.val_zero, Nat.zero_le, Nat.sub_zero]
  simp only [Nat.add_sub_add_right]
  rw [if_pos (Nat.le_of_lt_succ j.isLt)]

/-- The outgoing row of a zero reference that is the half-turn conjugate of another. -/
theorem rho_conn_eq (b : ℕ → K) (hb : b 0 = 1)
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (hGv : G.val = Shields.toeplitzLower b (w + 1)) (ρ : Fin (w + 1) → K)
    (hρ : ∀ k : Fin (w + 1), ρ k = b (w - k.val))
    (Z Z' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : Z = G⁻¹.val * wturn Z' * G.val) :
    Matrix.vecMul ρ (zeroConnection Z) = fun j => Z' 0 j := by
  have hρG : ρ = Matrix.vecMul (Pi.single (Fin.last w) (1 : K)) G.val := by
    funext k
    rw [hρ k, hGv]
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, Shields.toeplitzLower_apply]
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp only [Fin.le_last, if_true, Fin.val_last]
      rw [if_pos (Nat.le_of_lt_succ k.isLt), one_mul]
    · intro x _ hx
      simp [hx]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hGe : G.val *ᵥ Pi.single (Fin.last w) (1 : K) = Pi.single (Fin.last w) (1 : K) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hGv, Shields.toeplitzLower_apply, Fin.val_last]
    by_cases hi : i = Fin.last w
    · subst hi; simp [hb]
    · have : ¬ (w ≤ (i : ℕ)) := fun h' => hi (Fin.ext (by have := i.isLt; simp; omega))
      simp [hi, this]
  -- the first column of `G * conn Z`
  have hprod : G.val * zeroConnection Z =
      Shields.toeplitzLower (Shields.convCoeff b (columnCoefficients
        (Z *ᵥ Pi.single (Fin.last w) (1 : K)))) (w + 1) := by
    rw [hGv, zeroConnection, Shields.toeplitzLower_mul]
  have hcol : (G.val * zeroConnection Z) *ᵥ Pi.single (0 : Fin (w + 1)) (1 : K) =
      fun i => Z' 0 i.rev := by
    rw [← Matrix.mulVec_mulVec, zeroConnection_mulVec_e0, h]
    have h2 : (G⁻¹.val * wturn Z' * G.val) *ᵥ Pi.single (Fin.last w) (1 : K) =
        G⁻¹.val *ᵥ (fun i => Z' 0 i.rev) := by
      rw [← Matrix.mulVec_mulVec, hGe, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      simp [Matrix.mulVec, dotProduct, wturn_apply, Pi.single_apply]
    rw [h2, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  funext j
  have hv : Matrix.vecMul ρ (zeroConnection Z) =
      Matrix.vecMul (Pi.single (Fin.last w) (1 : K)) (G.val * zeroConnection Z) := by
    rw [hρG, Matrix.vecMul_vecMul]
  rw [hv]
  have hrow : Matrix.vecMul (Pi.single (Fin.last w) (1 : K)) (G.val * zeroConnection Z) j =
      (G.val * zeroConnection Z) (Fin.last w) j := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hrow, hprod, toeplitz_last_row, ← hprod, hcol]
  simp only [Fin.rev_rev]

/-- The common outgoing row, from the half-turn relation of the two zero references. -/
theorem outgoing_common_of_duality (b : ℕ → K) (hb : b 0 = 1)
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (hGv : G.val = Shields.toeplitzLower b (w + 1)) (ρ : Fin (w + 1) → K)
    (hρ : ∀ k : Fin (w + 1), ρ k = b (w - k.val))
    (Zf Zt : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h1 : Zt = G⁻¹.val * wturn Zf * G.val) (h2 : Zf = G⁻¹.val * wturn Zt * G.val) :
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) ρ *
          ordinaryStrideShift K (w + 1) w * Zf +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) ρ * zeroConnection Zf =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) ρ *
          ordinaryStrideShift K (w + 1) w * Zt +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) ρ * zeroConnection Zt := by
  have hρT : Matrix.vecMul ρ (ordinaryStrideShift K (w + 1) w) =
      Pi.single (0 : Fin (w + 1)) (1 : K) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, ordinaryStrideShift, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.last w)]
    · rw [hρ, Fin.val_last, Nat.sub_self, hb]
      by_cases hj : j = 0
      · subst hj; simp
      · have : ¬ ((Fin.last w).val = j.val + w) := fun h => hj (Fin.ext (by simp at h; omega))
        simp [hj, this]
    · intro i _ hi
      have : ¬ (i.val = j.val + w) := by
        intro h
        apply hi
        apply Fin.ext
        have := i.isLt
        simp
        omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have r1 := rho_conn_eq b hb G hGv ρ hρ Zf Zt h2
  have r2 := rho_conn_eq b hb G hGv ρ hρ Zt Zf h1
  simp only [Matrix.vecMulVec_mul, hρT, r1, r2]
  have e1 : Matrix.vecMul (Pi.single (0 : Fin (w + 1)) (1 : K)) Zf = fun j => Zf 0 j := by
    funext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have e2 : Matrix.vecMul (Pi.single (0 : Fin (w + 1)) (1 : K)) Zt = fun j => Zt 0 j := by
    funext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [e1, e2, ← Matrix.vecMulVec_add, ← Matrix.vecMulVec_add,
    add_comm (fun j : Fin (w + 1) => Zf 0 j) (fun j => Zt 0 j)]

end Outgoing

end SkewRestorationBash
