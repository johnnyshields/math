-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkRewire.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkRewire.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkRewire.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedColumnLinkNeutral
import SkewRibbonRecognition.Completion.ZeroReaderProofs

/-!
# The mixed zero readers without a separate column hypothesis

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`: the response identities
at a landing, with the column link replaced by the two interface propositions of
`NeutralInterfaces`.

* `mixedZeroReadersCore_of'`.

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- **`ph:mixed-native`, `ph:zero-matrix`, at a mixed finer**, from the response identities other
than the column link, `CofaceDecomp` and `CohMixedPointMarkOnly`. -/
theorem mixedZeroReadersCore_of' (h : LandingFirstResponseIdentities) (hCD : CofaceDecomp)
    (hMO : CohMixedPointMarkOnly) : MixedZeroReadersCore :=
  mixedZeroReadersCore_of { h with mixedColumn := mixedColumnLink_of_interfaces hCD hMO }

end SkewRibbonRecognition
