/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Necessity
import SkewExistenceAyb.Classification.Count
import SkewExistenceAyb.Classification.TwoCorners

/-!
# `thm:connected`, assembled

Both parts of the connected classification, from `thm:first-mark` and the two companion results:
the prescribed marked fiber theorem and the tensor corollary.
-/

namespace SkewExistenceAyb.Classification

/-- **`thm:connected`**, both parts. -/
theorem connectedStatement_of (hFM : FirstMarkStatement) (hPF : PrescribedFiberStatement)
    (hfree : MinimalChartDivisorFreeStatement) (hcount : FiberCountStatement) :
    ConnectedStatement :=
  ⟨connectedPresentation_of hFM hPF, connectedCount_of hFM hfree hcount⟩

end SkewExistenceAyb.Classification
