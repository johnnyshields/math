/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/SelFromWords.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.PrivateBitsChain
import SkewRestorationClock.Probes.PrivateRuns

/-!
# The window selections of the mate and of the trial from the words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "The trial through
`K` therefore has precisely the same whole large blocks as `H`."

`TrialWindowWords PH CT IT a len`: on the window `[a, a + len]` the selection `(CT, IT)` of the trial
board is read off the words of the mate `PH`: a position is a selected column exactly when the mate's
`Y` word is `1` there, a selected row exactly when its `X` word is `1`.  `hsel_of_trialWords` is then the
equality of the window selections of the mate's proper board and of the trial
(`hsel` of `Probes.lemPrivateReturn_final`).
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino

variable {n : ℕ}

/-- The selection `(CT, IT)` of the trial on the window `[a, a + len]` is read off the words of the mate. -/
def TrialWindowWords (PH : Profile n) (CT IT : Finset (Fin (Prof.span PH + 1))) (a len : ℕ)
    (hw : a + (len + 1) ≤ Prof.span PH + 1) : Prop :=
  ∀ j : Fin (len + 1),
    (winEmb a len hw j ∈ CT ↔ wordY PH.cells (a + (j : ℕ)) = 1) ∧
      (winEmb a len hw j ∈ IT ↔ wordX PH.cells (a + (j : ℕ)) = 1)

/-- **The window selections of the mate's proper board and of the trial agree** when the trial's
selection on the window is read off the mate's words. -/
theorem hsel_of_trialWords (PH : Profile n) {CT IT : Finset (Fin (Prof.span PH + 1))} {a len : ℕ}
    (hw : a + (len + 1) ≤ Prof.span PH + 1) (ha : 0 < a) (hs : a + len < Prof.span PH)
    (h : TrialWindowWords PH CT IT a len hw) :
    winSel a len hw (Finset.univ.image (Prof.properCol PH)) = winSel a len hw CT ∧
      winSel a len hw (Finset.univ.image (Prof.properRow PH)) = winSel a len hw IT := by
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol PH hw j (by omega), (h j).1]
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properRow PH hw j (by have := j.2; omega), (h j).2]

/-- **`PrivateWindowWords` by transfer**: if the words of `B` on the private window `I_i` are those of a
diagram `D` at the offset `o` (`hB`), and those of `D` at the private phases from `o` are those of `K`
(`hD`), then `I_i` carries the words of `K`.  Instances: `hcov` (`D` the occurrence cell, `o = (i - a) p`)
and `hstart` (`D` the window cell of the run start). -/
theorem privateWindowWords_of_transfer {B D K : Diagram} {p w i o : ℕ}
    (hB : ∀ r, w < r → r < p →
      wordX B (i * p + r) = wordX D (o + r) ∧ wordY B (i * p + r) = wordY D (o + r))
    (hD : ∀ r, w < r → r < p →
      wordX D (o + r) = wordX K r ∧ wordY D (o + r) = wordY K r) :
    PrivateWindowWords B K p w i := by
  intro r hr1 hr2
  exact ⟨(hB r hr1 hr2).1.trans (hD r hr1 hr2).1, (hB r hr1 hr2).2.trans (hD r hr1 hr2).2⟩

end SkewRestorationClock.Grid
