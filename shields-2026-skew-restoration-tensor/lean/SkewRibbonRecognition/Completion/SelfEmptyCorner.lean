-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyCorner.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyLow
import SkewRibbonRecognition.Cofaces.ChartLettersOrd
import SkewRibbonRecognition.Completion.EndpointRecovery

/-!
# The low block of a connected diagram has nonzero determinant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": "the low
matrix `K(0)` is a feasible weak Jacobi--Trudi matrix ... hence it is nonzero".  For a connected
diagram `J` with beta lists `ξ, ζ` the matrix `(h_{ξ_{a+1} - ζ_b})` is the minor of the corner
cofactor, nonzero by `endpointCorner_ne_zero` (`low_det_ne_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

theorem low_det_ne_zero {J : Diagram} (hJ : IsConnectedSkew J) :
    (Matrix.of fun a b : Fin (cellProfile J).1 =>
      hΛK ((cellProfile J).2.xi a.succ - (cellProfile J).2.zeta b.castSucc)).det ≠ 0 := by
  have h1 := EndpointRec.endpointCorner_ne_zero hJ
  rw [EndpointRec.endpointCorner_eq hJ] at h1
  rw [EndpointPoly.adj_last_zero] at h1
  have h2 : (jtMatrix ((cellProfile J).2.xi ∘ Fin.succ) ((cellProfile J).2.zeta ∘ Fin.castSucc)).det
      ≠ 0 := fun h0 => h1 (by rw [h0, mul_zero])
  intro h0
  apply h2
  apply (IsFractionRing.injective Lambda (FractionRing Lambda))
  rw [map_zero, RingHom.map_det]
  rw [← h0]
  congr 1

end SkewRibbonRecognition
