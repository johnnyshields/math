/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.RestorationAssemblyR2
import SkewRestorationTensor.RestorationAssemblyN1

/-!
# `thm:restoration` with the ribbon branch produced and the literal-inner inputs

Formalizes `thm:restoration` (`sec:transfer`): `restoration_of_cell_inputs` of `RestorationAssemblyN1`
with the interface `RibbonSpanningHeadInclusions` discharged by `ribbonSpanningHeadInclusions_proved`.
The inputs left are `LemCellMark`, `NonribbonPrivateReturn` and `NonribbonNative`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- **`thm:restoration`** with the ribbon branch produced: the inputs left are `LemCellMark`, the
private return and the native slots. -/
theorem restoration_of_cell_inputs_proved (hcell : LemCellMark) {p : ℕ}
    (hret : NonribbonPrivateReturn p (LiteralInnerRel p)) (hnat : NonribbonNative p)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (hch : χ.IsChartOf F) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    RestorationConclusion F χ p H :=
  restoration_of_cell_inputs ribbonSpanningHeadInclusions_proved hcell hret hnat hχ hp hch hH hS

end SkewRestorationTensor
