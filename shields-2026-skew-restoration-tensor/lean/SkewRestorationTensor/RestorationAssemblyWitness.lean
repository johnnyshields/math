/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.RestorationAssembly
import SkewRestorationTensor.RibbonNonspanningWitness

/-!
# A witness for the assembly

The column chart `zeroChart` (outer domino, inner a column of three cells, pitch `2`, width `1`,
parent a column of five cells) is a proper chart whose hypotheses all hold, so `RestorationAt` is
not vacuous.  Its inner is a line, so the line branch of the induction closes it with none of the
nonribbon inputs; it is also a ribbon chart with no spanning internal head
(`nonspanning_witness`), so the ribbon branch needs no instance of `RibbonSpanningHeadInclusions`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators

/-- The column chart restores on its parent as its own mate, by the line-inner branch. -/
theorem zeroChart_restoration : RestorationConclusion zeroChart.parent zeroChart 2 zeroChart.parent := by
  have hχ : zeroChart.IsProperLegal := zeroChart_isProperLegalOfPitch.1
  have hF : IsConnectedSkew zeroChart.parent := isConnectedSkew_of_chart hχ zeroChart_isChartOf
  obtain ⟨-, -, hper, -⟩ := zeroChart_numbers
  exact restore_of_column_inner hχ (by simpa using hper) zeroChart_isChartOf
    ⟨4, by decide +kernel⟩ hF rfl

/-- `RestorationAt` has an instance: the column chart at pitch `2`, parent area `5`. -/
theorem restorationAt_instance :
    ∃ (F : Diagram) (χ : Chart), χ.IsProperLegal ∧ χ.period = 2 ∧ χ.IsChartOf F ∧ F.card = 5 ∧
      RestorationConclusion F χ 2 F :=
  ⟨zeroChart.parent, zeroChart, zeroChart_isProperLegalOfPitch.1,
    by simpa using zeroChart_numbers.2.2.1, zeroChart_isChartOf, by decide +kernel,
    zeroChart_restoration⟩

end SkewRestorationTensor
