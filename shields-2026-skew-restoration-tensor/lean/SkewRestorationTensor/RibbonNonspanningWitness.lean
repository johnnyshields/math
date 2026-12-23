/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.RibbonNonspanning
import SkewRestorationClock.Operators.Tied2InstZeroWit

/-!
# Non-vacuity of the nonspanning hypotheses

Witness for `ribbon_mate_two_slots_of_nonspanning` (`lem:ribbon`, no head spans): the outer domino
on the legal inner `zeroMark` of period `2` and width `1`, with parent a column of five cells and
`M = 2`.  Every hypothesis, including `hns` at every presentation of the parent and of the mate
(here the parent itself), is produced from the chart: the single internal head has a cut in both
readings, so both corners vanish.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino

/-- At the column chart, `NoSpanMate` holds at every presentation of the parent. -/
theorem zeroChart_hns :
    ∀ {r : ℕ} (PF PH : Profile (r + 1)) (v v' : ℤ × ℤ), zeroChart.parent = translate v PF.cells →
      zeroChart.parent = translate v' PH.cells → ∀ hm : Prof.span PH = Prof.span PF,
        NoSpanMate PF PH hm 2 zeroChart.ω.width (span zeroChart.D) := by
  intro r PF PH v v' hF hH hm
  have key : ∀ {s : ℕ} (P : Profile (s + 1)) (u : ℤ × ℤ), zeroChart.parent = translate u P.cells →
      (⟨s + 1, P⟩ : AnyProfile) = ⟨4, zeroProfile⟩ := fun P u h =>
    (cellProfile_of_eq_translate h).symm.trans
      (cellProfile_of_eq_translate zeroChart_parent)
  have e1 := key PF v hF
  have e2 := key PH v' hH
  obtain ⟨h1, h1'⟩ := Sigma.mk.inj e1
  obtain ⟨h2, h2'⟩ := Sigma.mk.inj e2
  obtain rfl : r = 3 := by omega
  have hPF : PF = zeroProfile := eq_of_heq h1'
  have hPH : PH = zeroProfile := eq_of_heq h2'
  subst hPF hPH
  obtain ⟨-, hw, -, -⟩ := zeroChart_numbers
  have hspan : span zeroChart.D = 2 := zeroChart_numbers.1
  intro t h1 h2
  rw [hw]
  have : t = 1 := by omega
  subst this
  exact zero_nosp 1 rfl

/-- **The hypotheses of `ribbon_mate_two_slots_of_nonspanning` are satisfiable together**: the
column chart, with its parent as its own mate. -/
theorem nonspanning_witness : (diagramVariesSet zeroChart.parent 2).card ≤ 2 := by
  have hχ : zeroChart.IsProperLegal := zeroChart_isProperLegalOfPitch.1
  have hF : IsConnectedSkew zeroChart.parent :=
    hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨hspan, hw, hper, -⟩ := zeroChart_numbers
  refine ribbon_mate_two_slots_of_nonspanning hF hF rfl hχ zeroChart_isChartOf
    (by simpa using hper) (fun j hj => zeroChart_isRibbon.2 j hj) (by omega) ?_
  intro r PF PH v v' hF' hH' hm
  exact zeroChart_hns PF PH v v' hF' hH' hm

end SkewRestorationTensor
