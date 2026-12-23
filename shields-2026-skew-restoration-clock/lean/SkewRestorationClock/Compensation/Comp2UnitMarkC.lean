/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.ThinChart215
import SkewRestorationClock.Compensation.Comp2UnitBits

/-!
# A legal width-one mark with a thin head whose unit entries differ

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`, a single unit signature) at the mark `markC` (pitch `2`, width `1`, attachment
case `c`, inner `(2, 2)/(1)`, `W = {(1, 0)}`, `v = (-1, 1)`) over the outer `outer215 = (4, 3)/(1)`
of `chart215` (span `5`, thin heads `1` and `4`).

`markC` is legal.  For the composite `c = markC ∘ outer215` of span `11`, at the thin head `j = 1`
(window `2`) the plain window has the column flag `{0}` and the row flag `{0}`, the turned window
has `{1}` and `{1}`: both source corners are zero and the unit entries of the two readings differ
(`markC_unit_disagree`); likewise at `j = 4` (window `8`).  So `UnitBitCond` fails there, and the
thin head is a single unit signature (`d = 0`), outside the zero-row case.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino

/-- A legal mark of pitch `2`, width `1`, case `c`. -/
def markC : MarkedInner := ⟨skewOf [2, 2] [1], {(1, 0)}, (-1, 1), .c⟩

theorem markC_legal : markC.IsLegal ∧ markC.width = 1 ∧ markC.period = 2 := by
  decide +kernel

theorem markC_span : span (markC.compose outer215) = 11 := by decide +kernel

/-- The window flags and the unit entries at the thin heads `1` and `4` (windows `2` and `8`): at
each the plain window has `C = I = {0}` and the turned window `C = I = {1}`, and the unit entries
`X_s = 1`, `Y_{11 - s} = 0` differ. -/
theorem markC_unit_disagree :
    let c := markC.compose outer215
    ((wordY c 2 = 1 ∧ wordY c 3 = 0 ∧ wordX c 2 = 1 ∧ wordX c 3 = 0 ∧
        wordX c 9 = 0 ∧ wordX c 8 = 1 ∧ wordY c 9 = 0 ∧ wordY c 8 = 1) ∧
      (wordX c 2 = 1 ∧ wordY c (11 - 2) = 0)) ∧
    ((wordY c 8 = 1 ∧ wordY c 9 = 0 ∧ wordX c 8 = 1 ∧ wordX c 9 = 0 ∧
        wordX c 3 = 0 ∧ wordX c 2 = 1 ∧ wordY c 3 = 0 ∧ wordY c 2 = 1) ∧
      (wordX c 8 = 1 ∧ wordY c (11 - 8) = 0)) := by
  decide +kernel

/-- **The seat-`1` row flags of the source at the windows `2`, `8` and at the initial window agree**
(the source taken as its own mate): `X_3 = X_1 = 0`, `X_9 = X_1 = 0` for the plain reading and
`Y_8 = Y_2 = Y_{10} = 1` for the turned reading. -/
theorem markC_flags_stationary :
    let c := markC.compose outer215
    (wordX c 3 = 0 ∧ wordX c 9 = 0 ∧ wordX c 1 = 0) ∧
      (wordY c 8 = 1 ∧ wordY c 2 = 1 ∧ wordY c 10 = 1) := by
  decide +kernel

end SkewRestorationClock.Compensation
