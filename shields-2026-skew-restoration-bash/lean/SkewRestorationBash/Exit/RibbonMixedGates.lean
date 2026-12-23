/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedTurn

/-!
# The two open inputs of the mixed exit, as statements

The mixed exit needs the directed marked windows of the mate and the stationary private
windows.  Neither is established here.  `MixedMarkedReturnGate` and `MixedPrivateStationaryGate`
state them in the exact shape the chart assembly consumes, and `ribbon_mixed_exit_of_gates`
shows that these two statements suffice.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The returned marked flags and phases of the mate, for a mixed source on a ribbon outer:
some reading of `H` carries a flag profile of the source width whose directed windows are
the case-(d) windows at the source period and span. -/
def MixedMarkedReturnGate : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    ∃ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t ∧ t < s ∧ s ≤ (χ.ω.width : ℤ) ∧
      MixedMarkedFlagProfile X Y χ.ω.width ∧ s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D) s t X Y live

/-- Stationarity of the strict private windows of the mate, in the reading and with the
marked windows supplied by `MixedMarkedReturnGate`. -/
def MixedPrivateStationaryGate : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    ∀ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D) s t X Y live →
      MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D)

/-- The two gates give the mixed chart exit. -/
theorem ribbon_mixed_exit_of_gates (hM : MixedMarkedReturnGate)
    (hP : MixedPrivateStationaryGate) : RibbonMixedChartExit := by
  intro F H χ hχ hH hs hI hmix
  obtain ⟨turn, s, t, X, Y, live, ht, hts, hsw, hMark, hsY, htY, hMarks⟩ :=
    hM F H χ hχ hH hs hI hmix
  exact ribbon_mixed_chart_of_returns hχ hI hH hs turn ht hts hsw hMark hsY htY hMarks
    (hP F H χ hχ hH hs hI hmix turn s t X Y live hMarks)

end SkewRestorationBash
