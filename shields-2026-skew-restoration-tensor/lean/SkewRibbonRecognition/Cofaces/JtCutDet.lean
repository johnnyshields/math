-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/JtCutDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/JtCutDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/JtCutDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceGeneric

/-!
# The Jacobi-Trudi determinant at a closed cut factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`: at a
closed cut of the rows and columns the Jacobi-Trudi matrix is block triangular, so its determinant
is the product of the determinants of the two diagonal blocks.

* `det_jtG_cut`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K]

/-- **The determinant at a closed cut is the product of the two blocks.** -/
theorem det_jtG_cut {c m : ℕ} (h : ℤ → K) (hneg0 : ∀ n < 0, h n = 0) {ξ ζ : Fin (c + m) → ℤ}
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) :
    (jtG h ξ ζ).det = (jtG h (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j))).det *
      (lowerBlockG h ξ ζ).det := by
  have hb := jtG_blocks h hneg0 hcut
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (jtG h ξ ζ), hb,
    Matrix.det_fromBlocks_zero₂₁]

end SkewRibbonRecognition
