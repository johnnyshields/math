/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.EmptyTopology
import SkewRestorationBash.MixedCalibratedChart

/-!
# The mixed calibrated case of the positive-width ribbon exit

A source-minimal chart whose outer is a ribbon and whose mark has positive width has
attachment case `a`, `b`, `c` or `d`.  The two ordinary cases are the no-tail and one-tail
exits; the mixed case, `c` or `d`, is `RibbonMixedCase`.  This file fixes the case predicate,
proves that the three cases cover `χ.ω.W.Nonempty`, and assembles the chart of the specified
mate from the two returned inputs of the prescribed-fiber producer, without the joint package.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The mixed calibrated case: positive-width mark of attachment case `c` or `d`. -/
def RibbonMixedCase (χ : Chart) : Prop :=
  χ.ω.W.Nonempty ∧ (χ.ω.case = .c ∨ χ.ω.case = .d)

/-- The ordinary case: positive-width mark of attachment case `a` or `b`. -/
def RibbonOrdinaryCase (χ : Chart) : Prop :=
  χ.ω.W.Nonempty ∧ (χ.ω.case = .a ∨ χ.ω.case = .b)

/-- The mixed-case chart obligation. -/
def RibbonMixedChartExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- A positive-width mark is ordinary or mixed. -/
theorem ribbon_positive_width_cases (χ : Chart) (hW : χ.ω.W.Nonempty) :
    RibbonOrdinaryCase χ ∨ RibbonMixedCase χ := by
  cases h : χ.ω.case
  · exact Or.inl ⟨hW, Or.inl h⟩
  · exact Or.inl ⟨hW, Or.inr h⟩
  · exact Or.inr ⟨hW, Or.inl h⟩
  · exact Or.inr ⟨hW, Or.inr h⟩

/-- The positive-width exit follows from an ordinary exit and the mixed exit. -/
theorem ribbonPositiveWidth_of_cases
    (hord : ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonOrdinaryCase χ →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H)
    (hmix : RibbonMixedChartExit) : RibbonPositiveWidthChartExit := by
  intro F H χ hχ hH hs hI hW
  rcases ribbon_positive_width_cases χ hW with h | h
  · exact hord F H χ hχ hH hs hI h
  · exact hmix F H χ hχ hH hs hI h

/-- The chart obligation holds when the mate is the source itself, so it is not vacuous. -/
theorem ribbon_mixed_exit_self {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf F :=
  ⟨χ, hχ.1, hχ.2.1⟩

/-- The mixed chart of the specified mate from the two returned inputs: the directed marked
windows and the stationary private windows on the reading `mixedCalibratedRead H turn`.
The producer's joint package and area are not needed for the chart itself. -/
theorem ribbon_mixed_chart_of_returns {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hRibbon : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (turn : Bool) {s t : ℤ} {X Y : Finset ℤ} {live : ℤ → Bool}
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ χ.ω.width)
    (hMark : MixedMarkedFlagProfile X Y χ.ω.width) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hMarks : MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
      (span χ.D) s t X Y live)
    (hPrivate : MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
      (span χ.D)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hpCast := hχ.1.2.2.2.period_toNat_cast
  have hp : 2 ≤ χ.ω.period := by
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpCast] at h
    exact_mod_cast h
  have hm := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  obtain ⟨hN, hCuts, hCutsRot⟩ := mixed_calibrated_original_grid hχ hRibbon hp hH hwhole
  cases turn
  · obtain ⟨U, V, hSq, hU, hV, hWeak, hWords⟩ :=
      mixed_private_profiles_of_stationary hH hwp hm hN hCuts hPrivate
    obtain ⟨ψ, hProper, hChart, -⟩ :=
      mixed_calibrated_d_chart hH hwp hm hN hCuts ht hts hs hMark hsFresh htMem
        hSq hU hV hWeak hMarks hWords
    exact ⟨ψ, hProper, hChart⟩
  · have hNRot : (span (rotate H) : ℤ) = (span χ.D : ℤ) * χ.ω.period.toNat + χ.ω.width := by
      rwa [span_rotate]
    obtain ⟨U, V, hSq, hU, hV, hWeak, hWords⟩ :=
      mixed_private_profiles_of_stationary (isConnectedSkew_rotate hH) hwp hm hNRot hCutsRot
        hPrivate
    obtain ⟨ψ, hProper, hChart, -⟩ :=
      mixed_calibrated_c_chart hH hwp hm hN hCutsRot ht hts hs hMark hsFresh htMem
        hSq hU hV hWeak hMarks hWords
    exact ⟨ψ, hProper, hChart⟩

end SkewRestorationBash
