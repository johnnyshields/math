/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedCovered

/-!
# The mixed exit on a chart shape, from its marked return and its balanced stationarity

`ribbon_mixed_exit_of_shape` is the assembly of `ribbon_mixed_exit_covered_c` for an arbitrary
predicate `P` on charts: the data of `MixedMarkedReturnGate` on the charts satisfying `P`
(`MixedShapeReturn P`) and the balanced branch of the private stationarity on them
(`MixedShapeBalanced P`) give the chart exit on them.  The asymmetric branch is
`mixed_private_stationary_of_asymmetric_seats`.

The live shapes are the target statements for the live site of a mixed (c) source at any contact
position and for any zero board: `MixedLiveShape` (at least one live interior step) and
`MixedAllLiveShape` (every interior step live).  `MixedLiveReturn` and `MixedLiveBalanced` are the
two statements whose proof remains.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The marked return data for the charts of a shape. -/
def MixedShapeReturn (P : Chart → Prop) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    P χ →
    ∃ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t ∧ t < s ∧ s ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s t X Y live

/-- The balanced branch of the private stationarity for the charts of a shape. -/
def MixedShapeBalanced (P : Chart → Prop) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    P χ →
    ∀ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D) s t X Y live →
      (∀ v : ℕ, 0 < v → v < span χ.D → live (v : ℤ) = live ((span χ.D - v : ℕ) : ℤ)) →
      MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D)

/-- **The mixed exit on the charts of a shape.** -/
theorem ribbon_mixed_exit_of_shape {P : Chart → Prop} (hR : MixedShapeReturn P)
    (hB : MixedShapeBalanced P) {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hmix : RibbonMixedCase χ) (hP : P χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨turn, s, t, X, Y, live, ht, hts, hsw, hMark, hsY, htY, hMarks⟩ :=
    hR F H χ hχ hH hs hI hmix hP
  refine ribbon_mixed_chart_of_returns hχ hI hH hs turn ht hts hsw hMark hsY htY hMarks ?_
  by_cases hbal : ∀ v : ℕ, 0 < v → v < span χ.D →
      live (v : ℤ) = live ((span χ.D - v : ℕ) : ℤ)
  · exact hB F H χ hχ hH hs hI hmix hP turn s t X Y live hMarks hbal
  · push Not at hbal
    obtain ⟨v, hv, hvM, hAs⟩ := hbal
    exact mixed_private_stationary_of_asymmetric_seats hχ hI hmix hH hs turn ht hts hsw hMark
      hsY htY hMarks hv hvM hAs

/-- **A live shape of a case-(c) chart**: three or more grids and at least one live interior step.
No condition on the phases or on the zero board is imposed: the live site is treated at any contact
position and for any zero board. -/
def MixedLiveShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 3 ≤ span χ.D ∧
    (∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true)

/-- **The all-live shape**: every interior step is live. -/
def MixedAllLiveShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 3 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)

theorem MixedAllLiveShape.live {χ : Chart} (h : MixedAllLiveShape χ) : MixedLiveShape χ := by
  obtain ⟨hc, h3, hall⟩ := h
  have h1 : 1 < span χ.D := by omega
  exact ⟨hc, h3, ⟨1, one_pos, h1, hall 1 one_pos h1⟩⟩

/-- The marked return on the live shapes (statement; not proved here). -/
def MixedLiveReturn : Prop := MixedShapeReturn MixedLiveShape

/-- The balanced private stationarity on the live shapes (statement; not proved here). -/
def MixedLiveBalanced : Prop := MixedShapeBalanced MixedLiveShape

/-- **The mixed live-site exit**, target statement: a case-(c) chart of a live shape has a chart
exit. -/
def MixedLiveSiteChartExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    MixedLiveShape χ → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The live-site exit from its two named statements. -/
theorem mixedLiveSiteChartExit_of_returns (hR : MixedLiveReturn) (hB : MixedLiveBalanced) :
    MixedLiveSiteChartExit :=
  fun _ _ _ hχ hH hs hI hmix hP => ribbon_mixed_exit_of_shape hR hB hχ hH hs hI hmix hP

end SkewRestorationBash
