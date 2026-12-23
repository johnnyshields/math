-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/LeftCoframeBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/LeftCoframeBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/LeftCoframeBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CapLeftCoframe
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# The two left coframes agree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The left coframe `leftCoframeOf` of the splice library, defined by the left proper system
`c T = -(top row)`, is the right coframe of the rotation, which is how the comparison layer defines
`leftCoframe`.  The proper matrix of the rotation is the transpose of the proper matrix, read in
reversed order, and its top column is the top row.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Polynomial
open scoped Matrix

variable {L : Type*} [Field L] {n : ℕ} (h : ℕ → L) (P : Profile n)

theorem properMatrix_rotate :
    properMatrixOf h (betaDiagramOf P.rotate) =
      ((properMatrixOf h (betaDiagramOf P))ᵀ).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp only [properMatrixOf, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    betaDiagramOf, Profile.xi_rotate, Profile.zeta_rotate, Fin.revPerm_apply, Fin.rev_succ,
    Fin.rev_castSucc]
  congr 1; ring

theorem properDet_rotate :
    (properMatrixOf h (betaDiagramOf P.rotate)).det = (properMatrixOf h (betaDiagramOf P)).det := by
  rw [properMatrix_rotate, Matrix.det_submatrix_equiv_self Fin.revPerm, Matrix.det_transpose]

theorem topVec_rotate (i : Fin n) :
    topVecOf h (betaDiagramOf P.rotate) i = topRowOf h (betaDiagramOf P) (Fin.rev i) := by
  simp only [topVecOf, topRowOf, betaDiagramOf, Profile.xi_rotate, Profile.zeta_rotate,
    Fin.rev_last, Fin.rev_succ]
  congr 1; ring

/-- **`leftCoframe` of the comparison layer is `leftCoframeOf` of the splice library.** -/
theorem leftCoframe_eq_leftCoframeOf
    (hu : IsUnit (properMatrixOf h (betaDiagramOf P)).det) :
    leftCoframe h P = leftCoframeOf h (betaDiagramOf P) := by
  have hu' : IsUnit (properMatrixOf h (betaDiagramOf P.rotate)).det := by
    rw [properDet_rotate]; exact hu
  set K := betaDiagramOf P with hK
  set c := leftVecOf h K with hc
  have hcT : c ᵥ* properMatrixOf h K = -topRowOf h K := leftVecOf_vecMul h K hu
  -- the reversed vector solves the proper system of the rotation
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
  have hcol : ∀ j : Fin n, colPos (betaDiagramOf P.rotate) j = leftExp K (Fin.rev j) := by
    intro j
    unfold colPos leftExp
    simp only [betaDiagramOf, Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_last, hK]
    simp
  have hsum : ∑ j, C (c (Fin.rev j)) * X ^ colPos (betaDiagramOf P.rotate) j =
      ∑ k, C (c k) * X ^ leftExp K k := by
    rw [← Equiv.sum_comp Fin.revPerm (fun k => C (c k) * X ^ leftExp K k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.revPerm_apply, hcol j]
  rw [leftCoframe, coframeOf, leftCoframeOf, capPoly, hg, hsum]

end SkewRibbonRecognition.Endpoints
