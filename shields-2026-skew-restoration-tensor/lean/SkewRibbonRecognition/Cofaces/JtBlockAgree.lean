-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/JtBlockAgree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/JtBlockAgree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/JtBlockAgree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupportGen
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A block-triangular Jacobi-Trudi board depends only on the letters below `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): if the rows and columns of a
Jacobi-Trudi board split at the same position into a high and a low part, with the low rows
strictly below the high columns and every same-part index below `r`, then the board is block
triangular and its determinant involves only the letters below `r`.  Applied to the fixed-word
boards of a mixed landing it shows that they do not involve the top letter `h_{N_J}`.

* `det_jtK_eq_of_agree`: two letter functions agreeing below `r` give the same determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- **A block-triangular board depends only on the letters below `r`.** -/
theorem det_jtK_eq_of_agree {K : Type*} [CommRing K] (h h' : ℤ → K)
    (hneg : ∀ m < 0, h m = 0) (hneg' : ∀ m < 0, h' m = 0) (r : ℤ)
    (hag : ∀ m < r, h m = h' m) {k : ℕ} (ξ ζ : Fin k → ℤ) (p : ℕ)
    (hz : ∀ i j : Fin k, p ≤ i.val → j.val < p → ξ i < ζ j)
    (hs : ∀ i j : Fin k, (i.val < p ↔ j.val < p) → ξ i - ζ j < r) :
    (jtK h ξ ζ).det = (jtK h' ξ ζ).det := by
  classical
  set b : Fin k → ℕ := fun i => if i.val < p then 0 else 1 with hb
  have hbt : ∀ (g : ℤ → K), (∀ m < 0, g m = 0) → (jtK g ξ ζ).BlockTriangular b := by
    intro g hg i j hij
    have hj : j.val < p := by
      by_contra hc; simp only [hb, if_neg hc] at hij; split_ifs at hij <;> omega
    have hi : ¬ i.val < p := by
      intro hc; simp only [hb, if_pos hc, if_pos hj] at hij; omega
    simp only [jtK, Matrix.of_apply]
    exact hg _ (by have := hz i j (by omega) hj; omega)
  rw [(hbt h hneg).det, (hbt h' hneg').det]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply, jtK, Matrix.of_apply]
  apply hag
  have hi := i.2
  have hj := j.2
  apply hs
  simp only [hb] at hi hj
  split_ifs at hi hj <;> omega

end SkewRibbonRecognition
