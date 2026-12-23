-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SameMark.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SameMark.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SameMark.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Faithful.Faithful

/-!
# Same-mark injectivity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The aligned finish" (`sec:children`,
`ge:remark:same-mark`).

Two connected outers composed through the same legal marked inner have equal Schur functions
whenever the two whole parents do, also after a fixed carried involution on the outers or on the
mark.  The argument is the faithfulness of the modified composition map proved in the
ribbon-period package: the images of the generators are triangular in fresh pivots, so the
normalizers are scalars over the pivots, and primitivity and positivity fix the scalar to `1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`ge:remark:same-mark`.**  Equality of the whole Schur functions of two compositions through
the same legal marked inner gives equality of the outer functions. -/
theorem same_mark_injective {ω : MarkedInner} (hω : ω.IsLegal) {A A' : Diagram}
    (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (h : cellSchur (ω.compose A) = cellSchur (ω.compose A')) : cellSchur A = cellSchur A' :=
  SkewRibbonPeriod.faithful hω hA hA' h

/-- The same, with the outers carried through one antitransposition. -/
theorem same_mark_injective_carried_outer {ω : MarkedInner} (hω : ω.IsLegal) {A A' : Diagram}
    (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (h : cellSchur (ω.compose (antitranspose A)) = cellSchur (ω.compose (antitranspose A'))) :
    cellSchur A = cellSchur A' :=
  SkewRibbonPeriod.faithful_carried_outer hω hA hA' h

/-- The same, composed through the antitransposed mark. -/
theorem same_mark_injective_carried_mark {ω : MarkedInner} (hω : ω.IsLegal) {A A' : Diagram}
    (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (h : cellSchur (ω.anti.compose A) = cellSchur (ω.anti.compose A')) :
    cellSchur A = cellSchur A' :=
  SkewRibbonPeriod.faithful_carried_mark hω hA hA' h

end SkewRibbonRecognition
