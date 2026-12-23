/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairInputsFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairCutsFree

/-!
# `lem:native-pair`: the residual inputs as one theorem

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`).

`nativePairResidue_of_inputs_final`: `Cell.NativePairResidue` from exactly two named inputs.

* `MateMarkChoice` (`lem:fixed-mark`): a Schur mate of a chart source has the windows of the mark or
  of the half-turned mark.
* `CoveredTurnedDev` (the covered head is native; `eq:cell-blocks` and the terminal-head rows): the
  row-deleted deviation of the turned reading vanishes at a covered head.

`CoveredTurnedDev` gives `CoveredOppositeDevAll` (`coveredOppositeDevAll_of_turned`), which gives the
nonzero-corner clause `CoveredOppositeDev` consumed by `nativePairResidue_of_choice`.  The product
condition for two spanning readings, the sentence-two and sentence-three theorems of a chart source
are theorems (`twoSpanningProd`, `native_pair_sentence_two`, `lem_native_pair_chart_exact`).

`freeHeadDevFree_of_inputs_final` adds `FreeZeroCornerDev` and gives `FreeHeadDevFree`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

/-- **`lem:native-pair` on a chart source, with its two residual inputs named.** -/
theorem nativePairResidue_of_inputs_final (hMC : MateMarkChoice) (hT : CoveredTurnedDev) :
    Cell.NativePairResidue :=
  nativePairResidue_of_choice_all hMC (coveredOppositeDevAll_of_turned hT)

/-- **`FreeHeadDevFree` from the fixed-mark choice, the covered head, and the free head with both
corners zero.** -/
theorem freeHeadDevFree_of_inputs_final (hMC : MateMarkChoice) (hT : CoveredTurnedDev)
    (hZ : SkewRestorationClock.Grid.FreeZeroCornerDev) :
    SkewRestorationClock.Grid.FreeHeadDevFree :=
  SkewRestorationClock.Grid.freeHeadDevFree_of_cases (nativePairResidue_of_inputs_final hMC hT) hZ

end SkewRestorationClock.Compensation
