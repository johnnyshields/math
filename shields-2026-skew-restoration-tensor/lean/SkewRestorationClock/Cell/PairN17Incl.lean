/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairN17Incl.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN17
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The source inclusions at the internal windows of the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:include`).

The mate `n17Mate` and the partner `n17Partner` are, up to translation, the parents of the proper
legal charts `(n17OuterM, pairMark)` and `(n17OuterP, pairMark)` of pitch `3` (`pairMark_legal`,
connected ribbon outers of `5` cells).  `chart_source_incl` therefore gives the inclusions `InclAt`
at every internal window `t = 3 j`, `1 ≤ j < 5`, for every selection of the proper board of either
profile, in particular at the first internal window `t = p = 3`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip

/-- The chart of the mate. -/
def n17ChartM : Chart := ⟨n17OuterM, pairMark⟩

/-- The chart of the partner. -/
def n17ChartP : Chart := ⟨n17OuterP, pairMark⟩

theorem n17ChartM_proper : IsProperLegalOfPitch n17ChartM 3 :=
  ⟨⟨n17OuterM_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    show pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem n17ChartP_proper : IsProperLegalOfPitch n17ChartP 3 :=
  ⟨⟨n17OuterP_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    show pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem n17Mate_chartOf : n17ChartM.IsChartOf n17Mate.cells :=
  ⟨(4, 6), by unfold n17ChartM Chart.parent; decide +kernel⟩

theorem n17Partner_chartOf : n17ChartP.IsChartOf n17Partner.cells :=
  ⟨(4, 6), by unfold n17ChartP Chart.parent; decide +kernel⟩

/-- **The source inclusions at the internal windows of the mate.** -/
theorem n17Mate_incl :
    ∀ CF IF : Finset (Fin (Prof.span n17Mate + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (Prof.properPaddedInverse n17Mate)
        CF IF →
      ∀ t, (∃ j, 1 ≤ j ∧ j < span n17OuterM ∧ t = j * 3) →
        ∀ hws : t + (2 + 1) ≤ Prof.span n17Mate + 1, InclAt CF IF t 2 hws :=
  chart_source_incl n17ChartM_proper n17Mate_chartOf n17Mate 0 (by rw [translate_zero])

/-- **The source inclusions at the internal windows of the partner.** -/
theorem n17Partner_incl :
    ∀ CF IF : Finset (Fin (Prof.span n17Partner + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Partner) jtSeries)
        (Prof.properPaddedInverse n17Partner) CF IF →
      ∀ t, (∃ j, 1 ≤ j ∧ j < span n17OuterP ∧ t = j * 3) →
        ∀ hws : t + (2 + 1) ≤ Prof.span n17Partner + 1, InclAt CF IF t 2 hws :=
  chart_source_incl n17ChartP_proper n17Partner_chartOf n17Partner 0 (by rw [translate_zero])

end SkewRestorationClock.Cell
