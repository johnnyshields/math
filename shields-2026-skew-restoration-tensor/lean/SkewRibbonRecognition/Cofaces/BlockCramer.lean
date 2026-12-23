-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BlockCramer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BlockCramer.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BlockCramer.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Cramer's rule on a block upper triangular matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities,
and native residues" (`app:cofaces`, `ph:coface-data`), the algebraic step of the proof: the full
triangular solve cancels exactly the blocks past the one that contains the solved column.

For `T = [[A, B], [0, C]]` with `det T ≠ 0`, the coordinate of `T⁻¹ b` at a column of `C` is the
ratio of `det C` with that column replaced by the lower part of `b`, over `det C`.  No factor of
`det A` survives.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {F : Type*} [Field F] {κ θ : Type*} [Fintype κ] [DecidableEq κ] [Fintype θ]
  [DecidableEq θ]

omit [Fintype κ] [Fintype θ] in
/-- Replacing a column of the lower right block of a block upper triangular matrix keeps it block
upper triangular, with the lower part of the new column in the lower right block. -/
theorem updateCol_fromBlocks_inr (A : Matrix κ κ F) (B : Matrix κ θ F) (C : Matrix θ θ F)
    (b : κ ⊕ θ → F) (k : θ) :
    (fromBlocks A B 0 C).updateCol (Sum.inr k) b =
      fromBlocks A (B.updateCol k fun i => b (Sum.inl i)) 0
        (C.updateCol k fun i => b (Sum.inr i)) := by
  ext (i | i) (j | j) <;> simp [updateCol_apply, fromBlocks]

/-- **Block Cramer.**  For `T = [[A, B], [0, C]]` invertible and `x = T⁻¹ b`,
`x_k = det (C with column k replaced by b_lower) / det C`. -/
theorem block_cramer (A : Matrix κ κ F) (B : Matrix κ θ F) (C : Matrix θ θ F)
    (hA : A.det ≠ 0) (hC : C.det ≠ 0) (b : κ ⊕ θ → F) (k : θ) :
    ((fromBlocks A B 0 C)⁻¹ *ᵥ b) (Sum.inr k) =
      (C.updateCol k fun i => b (Sum.inr i)).det / C.det := by
  have hT : (fromBlocks A B 0 C).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hA hC
  have hu : IsUnit (fromBlocks A B 0 C).det := isUnit_iff_ne_zero.mpr hT
  have h1 : ((fromBlocks A B 0 C)⁻¹ *ᵥ b) (Sum.inr k) =
      (fromBlocks A B 0 C).det⁻¹ * ((fromBlocks A B 0 C).adjugate *ᵥ b) (Sum.inr k) := by
    rw [inv_def, Ring.inverse_eq_inv, smul_mulVec]; rfl
  rw [h1, ← cramer_eq_adjugate_mulVec, cramer_apply, updateCol_fromBlocks_inr,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
  field_simp

end SkewRibbonRecognition
