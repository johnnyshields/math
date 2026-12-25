/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/GaugedHeadFlags.lean (cited tensor)
import SkewRestorationClock.Operators.Projection

/-!
# Recovering a head from its upper triangle

The common-gauge flag test in `sec:paths`: equality on and above the diagonal of two
head projections determines their padded inverse boards when the gauges agree.
-/

namespace SkewRestorationTensor

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

private theorem upper_mul_left {A P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hA : ∀ i j, i < j → A i j = 0) (h : ∀ i j, i ≤ j → P i j = Q i j)
    (i j : Fin (w + 1)) (hij : i ≤ j) : (A * P) i j = (A * Q) i j := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_or_gt k i with hk | hk
  · rw [h k j (hk.trans hij)]
  · rw [hA i k hk, zero_mul, zero_mul]

private theorem upper_mul_right {B P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hB : ∀ i j, i < j → B i j = 0) (h : ∀ i j, i ≤ j → P i j = Q i j)
    (i j : Fin (w + 1)) (hij : i ≤ j) : (P * B) i j = (Q * B) i j := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_or_gt j k with hk | hk
  · rw [h i k (hij.trans hk)]
  · rw [hB k j hk, mul_zero, mul_zero]

private theorem indicator_iff {a b : Prop} [Decidable a] [Decidable b]
    (h : (if a then 1 else 0 : K) = if b then 1 else 0) : a ↔ b := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

/-- Two padded inverses with the same gauge agree if the upper triangles of their gauged
projections agree. Undoing the lower-triangular gauges preserves upper equality. The diagonals
of the two products with the Toeplitz matrix then identify both selections. -/
theorem padded_inverse_eq_of_gauged_upper {L L' : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {C I C' I' : Finset (Fin (w + 1))} {H U : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hL : IsPaddedInverse (mulMat w H) L C I) (hL' : IsPaddedInverse (mulMat w H) L' C' I')
    (hu : ∀ i j, i ≤ j → projOpOf L H U i j = projOpOf L' H U i j) : L = L' := by
  classical
  have hV : constantCoeff (H * U) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hH hU
  have lower (V : K⟦X⟧) (i j : Fin (w + 1)) (hij : i < j) : mulMat w V i j = 0 := by
    rw [mulMat_apply, ite_eq_right (not_le.mpr (Fin.lt_def.mp hij))]
  have cancel (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
      mulMat w U * projOpOf A H U * mulMat w (H * U)⁻¹ = A := by
    unfold projOpOf
    calc
      _ = (mulMat w U * mulMat w U⁻¹) * A *
          (mulMat w (H * U) * mulMat w (H * U)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [mulMat_mul_inv hU, mulMat_mul_inv hV, one_mul, mul_one]
  have h : ∀ i j, i ≤ j → L i j = L' i j := by
    intro i j hij
    rw [← cancel L, ← cancel L']
    exact upper_mul_right (lower _) (upper_mul_left (lower _) hu) i j hij
  have hC : C = C' := by
    ext j
    apply indicator_iff (K := K)
    rw [← hL.flags_left j, ← hL'.flags_left j]
    exact upper_mul_right (lower H) h j j le_rfl
  have hI : I = I' := by
    ext j
    apply indicator_iff (K := K)
    rw [← hL.flags_right j, ← hL'.flags_right j]
    exact upper_mul_left (lower H) h j j le_rfl
  exact hL.unique (hC.symm ▸ hI.symm ▸ hL')

end SkewRestorationTensor
