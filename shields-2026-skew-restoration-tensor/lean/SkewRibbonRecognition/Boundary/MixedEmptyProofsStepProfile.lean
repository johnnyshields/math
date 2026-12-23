-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepProfile.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepSpec
import SkewRibbonRecognition.Boundary.CofactorRecovery
import SkewRibbonRecognition.Completion.SourceReductionBridgeRev

/-!
# The ascending replaced-row expansion is the cofactor expansion of a profile

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the passage from the ascending Jacobi--Trudi matrix
of the source in `rt:mixed-terminal-reader` to the descending matrix of its profile.

* `sum_adj_asc`: for two finite sets of integers that are the value sets of strictly decreasing
  lists `ξ`, `ζ`, the expansion `∑_{p'} h(a - ζ'_{p'}) adj(A)_{p', top}` of the sorted (ascending)
  matrix along its last row equals the expansion `∑_j h(a - ζ_j) adj(B)_{j, 0}` of the descending
  matrix along its first.
* `sum_adj_asc_profile`: at the letters `hF` this is the image of `rowRep P a`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing

theorem sum_adj_asc {R : Type*} [CommRing R] (h : ℤ → R) {m : ℕ} (I C : Finset ℤ) (hI : I.card = m + 1)
    (hC : C.card = m + 1) (ξ ζ : Fin (m + 1) → ℤ) (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hIξ : I = Finset.univ.image ξ) (hCζ : C = Finset.univ.image ζ) (top : Fin (m + 1))
    (htop : I.orderEmbOfFin hI top = ξ 0) (a : ℤ) :
    ∑ p' : Fin (m + 1), h (a - C.orderEmbOfFin hC p') *
      adjugate (Matrix.of fun p p' : Fin (m + 1) =>
        h (I.orderEmbOfFin hI p - C.orderEmbOfFin hC p')) p' top =
    ∑ j : Fin (m + 1), h (a - ζ j) * adjugate (Matrix.of fun i j : Fin (m + 1) => h (ξ i - ζ j)) j 0 := by
  subst hIξ hCζ
  have eI := orderEmbOfFin_image_strictAnti hξ hI
  have eC := orderEmbOfFin_image_strictAnti hζ hC
  have hmat : (Matrix.of fun p p' : Fin (m + 1) =>
      h ((Finset.univ.image ξ).orderEmbOfFin hI p - (Finset.univ.image ζ).orderEmbOfFin hC p')) =
      (Matrix.of fun i j : Fin (m + 1) => h (ξ i - ζ j)).submatrix Fin.rev Fin.rev := by
    ext p p'; simp [eI, eC]
  have hr : Fin.rev top = 0 := by
    rw [eI] at htop
    have := hξ.injective htop
    rw [← this]
  rw [hmat]
  have := adjugate_submatrix_equiv_self (Fin.revPerm (n := m + 1))
    (Matrix.of fun i j : Fin (m + 1) => h (ξ i - ζ j))
  refine Fintype.sum_equiv (Fin.revPerm (n := m + 1)) _ _ fun p' => ?_
  rw [eC]
  have h2 : adjugate ((Matrix.of fun i j : Fin (m + 1) => h (ξ i - ζ j)).submatrix Fin.rev Fin.rev) =
      (adjugate (Matrix.of fun i j : Fin (m + 1) => h (ξ i - ζ j))).submatrix Fin.rev Fin.rev := this
  rw [h2, Matrix.submatrix_apply, hr]
  rfl

end SkewRibbonRecognition
