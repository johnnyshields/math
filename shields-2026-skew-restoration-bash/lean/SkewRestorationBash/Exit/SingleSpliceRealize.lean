/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize
import SkewRestorationBash.Exit.SingleSamePrefix

/-!
# The splice of two connected boards is realized by a connected skew diagram

A connected normalized splice board is again a connected board, so it is realized by a connected
skew diagram with the same physical coframe and span.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCoframeRigidity
open SkewCofactorIndependence (BetaDiagram)

/-- The `00`-splice board `K ⋆ B` (in the sibling convention `splice B K`) is realized by a
connected skew diagram with the same physical coframe and span. -/
theorem splice_realized {k b : ℕ} (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1))
    (hK : IsNorm K) (hB : IsNorm B) (hKc : K.Connected) (hBc : B.Connected) :
    ∃ V : Diagram, IsConnectedSkew V ∧
      cellPhysicalCoframe V = physicalCoframe (splice B K hB hK) ∧
      SkewGluing.span V = SkewCoframeRigidity.Coframe.span (splice B K hB hK) :=
  betaDiagram_realized (splice B K hB hK) (splice_connected B K hB hK hBc hKc)

end SkewRestorationBash
