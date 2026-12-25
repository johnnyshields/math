/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CornerSkewBridge.lean (cited tensor)
import SkewRibbonPeriod.Aligned.FreshPrimitive

/-!
# The proof-parameterized skew Schur function against the skew-gluing one

Supports `shields-2026-skew-restoration-tensor.tex` (`thm:divisor`): on a skew diagram the
proof-parameterized product `CornerGluing.cellSchur D hD` equals the skew Schur function
`SkewGluing.cellSchur D`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing

/-- On every skew diagram the proof-parameterized product of connected components equals the skew
Schur function. -/
theorem cellSchur_eq_skew (D : Diagram) (hD : CornerGluing.IsSkew D) :
    CornerGluing.cellSchur D hD = SkewGluing.cellSchur D :=
  (SkewRibbonPeriod.skewCellSchur_eq_corner hD).symm

end SkewRestorationTensor
