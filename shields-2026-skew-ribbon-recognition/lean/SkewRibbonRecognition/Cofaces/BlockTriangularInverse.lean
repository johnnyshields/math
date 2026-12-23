import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse support of a block upper triangular matrix

If the lower left block vanishes and both diagonal blocks are invertible, the inverse has a
vanishing lower left block as well.
-/

open Matrix

namespace SkewRibbonRecognition
namespace Cofaces

variable {K : Type*} [Field K] {c m : ℕ}

theorem inv_fromBlocks_lowerLeft_zero (A : Matrix (Fin c) (Fin c) K)
    (B : Matrix (Fin c) (Fin m) K) (D : Matrix (Fin m) (Fin m) K)
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) (i : Fin m) (j : Fin c) :
    (fromBlocks A B 0 D)⁻¹ (Sum.inr i) (Sum.inl j) = 0 := by
  have hAu : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  have hDu : IsUnit D := (isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD)
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff A B D ⟨fun _ => hDu, fun _ => hAu⟩]
  simp

/-- A vector supported on the upper coordinates has inverse image supported on the upper
coordinates. -/
theorem inv_mulVec_lower_zero (A : Matrix (Fin c) (Fin c) K)
    (B : Matrix (Fin c) (Fin m) K) (D : Matrix (Fin m) (Fin m) K)
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) (b : Fin c ⊕ Fin m → K)
    (hb : ∀ i, b (Sum.inr i) = 0) (i : Fin m) :
    ((fromBlocks A B 0 D)⁻¹ *ᵥ b) (Sum.inr i) = 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, hb, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact Finset.sum_eq_zero fun j _ => by
    rw [inv_fromBlocks_lowerLeft_zero A B D hA hD]; simp

end Cofaces
end SkewRibbonRecognition
