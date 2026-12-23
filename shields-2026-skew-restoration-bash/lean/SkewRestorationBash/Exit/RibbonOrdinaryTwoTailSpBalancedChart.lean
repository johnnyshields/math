/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedPinWords
import SkewRestorationBash.Exit.RibbonOrdinaryBalancedChart

/-!
# The balanced spanning two-tail chart from the private stationarity

In the balanced sector with a spanning zero board, the cap calibration at a pin that is live in both
readings and the pin words of every interior pin leave the private stationarity of the mate as the
only input of the chart.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- **The chart of the mate of a balanced source with a spanning zero board, from the private
stationarity of the mate.**  Intermediate form, not the delivered closer: `hpriv` is the single
named input, and it is stated on `H`, `p` and `w` alone. -/
theorem tts_balanced_chart_of_private {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hj₀M : j₀ < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j₀ = true)
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  obtain ⟨-, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hα : noTailTopEval χ.ω.width (X - C (ttAlpha χ.ω.W χ.ω.width)) =
      noTailPanelMonic (cellProfile χ.ω.W).2 := ttAlpha_spec hWc hw0 rfl
  have hlt₀ : ordinarySourceLiveBit (rotate χ.D) j₀ = true := (hna j₀ hj₀ hj₀M).symm.trans hlf
  obtain ⟨U, hU, hUw, -, x, y, hx0, hxw, hy0, hyw, hcal, -⟩ :=
    tts_balanced_calibration hχ hW hHH hI hH hs hph hTT hNF hNH (ttAlpha χ.ω.W χ.ω.width) hα
      hj₀ hj₀M hlf hlt₀
  exact ordinary_chart_of_calibration_pin_private hχ hW hI hH hs
    ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hcal⟩
    (tts_balanced_pin_words hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf) hpriv

end SkewRestorationBash
