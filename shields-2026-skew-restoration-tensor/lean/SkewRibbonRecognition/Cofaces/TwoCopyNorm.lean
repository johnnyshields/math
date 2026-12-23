-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyNorm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyNorm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyNorm.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyPort
import SkewRibbonRecognition.Cofaces.TransposeChild
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Cofaces.OrdinaryMarkStarZ
import SkewRibbonRecognition.Endpoints.LeftCoframeBridge

/-!
# The normalizers of the bordered two-copy matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("`(v₀)_0 = 1/g_t`,
`(w₀)_{2r+v} = 1/g_t^*`"): the left coframe is the right coframe of the half-turn
(`leftVecOf_eq_coframeVec_rotate`), and over `Frac Λ` the right coframe is `cofaceG`
(`coframeVec_frac_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix

theorem coframeVec_frac_eq {n : ℕ} (P : Profile n) (j : Fin n) :
    coframeVecOf fracLetters (betaDiagramOf P) j = cofaceG P j := by
  unfold coframeVecOf cofaceG
  rw [properMatrix_frac_eq, topVec_frac_eq]
  rfl

theorem leftVecOf_eq_coframeVec_rotate {L : Type*} [Field L] {n : ℕ} (h : ℕ → L) (P : Profile n)
    (hu : IsUnit (properMatrixOf h (betaDiagramOf P)).det) (i : Fin n) :
    leftVecOf h (betaDiagramOf P) i = coframeVecOf h (betaDiagramOf P.rotate) (Fin.rev i) := by
  have hu' : IsUnit (properMatrixOf h (betaDiagramOf P.rotate)).det := by
    rw [properDet_rotate]; exact hu
  set K := betaDiagramOf P with hK
  set c := leftVecOf h K with hc
  have hcT : c ᵥ* properMatrixOf h K = -topRowOf h K := leftVecOf_vecMul h K hu
  have key : properMatrixOf h (betaDiagramOf P.rotate) *ᵥ (fun j => c (Fin.rev j)) =
      -topVecOf h (betaDiagramOf P.rotate) := by
    ext i
    have e := congrFun hcT (Fin.rev i)
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at e
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, topVec_rotate, properMatrix_rotate,
      Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [← e, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    ring
  have hg : coframeVecOf h (betaDiagramOf P.rotate) = fun j => c (Fin.rev j) :=
    mulVec_injective_of_isUnit hu'
      ((properMatrix_mulVec_coframeVecOf h _ (isUnit_iff_ne_zero.mp hu')).trans key.symm)
  rw [hg]
  simp [hc]

end SkewRibbonRecognition
