/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastChart
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpBalancedChart
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymChain4
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpDirectAll
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailAssembly

/-!
# The two-tail exit with a spanning zero board, all three branches

With a spanning zero board of the mark the source falls into exactly one of three cases.

* **Asymmetric**: some interior pin has different coarse bits in the two readings.  The exit is
  unconditional (`tts_pin_words_all` with the private stationarity of the asymmetric pair).
* **Balanced with a live pin**: the bits agree at every pin and some pin is live.  The exit is
  `tts_balanced_chart_of_private`, with the private stationarity of the mate.
* **Balanced with no live pin**: the bits agree and every interior pin is zero in both readings.
  The exit is `tts_allEast_chart_of_private`, with the same private stationarity.

The only premise beyond the entrance data is the private stationarity of the mate, and it is
needed in the two balanced branches only.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The two-tail exit with a spanning zero board.**  The private stationarity of the mate is
assumed in the balanced case only. -/
theorem tts_spanning_sector_chart {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hpriv : ¬ OneTailAsymmetric χ →
      OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  by_cases hAsym : OneTailAsymmetric χ
  · obtain ⟨j, hj, hjM, hAs⟩ := hAsym
    exact tts_ordinary_one_tail_chart_of_pin_words_nonempty hχ hW hHH hI hH hs hph hTT hTT.1 hj
      hjM hAs (tts_pin_words_all hχ hW hHH hI hH hs hph hTT hF hNF hNH hj hjM hAs)
  · have hpr := hpriv hAsym
    have hna : ∀ j : ℕ, 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
      intro j hj hjM
      by_contra h
      exact hAsym ⟨j, hj, hjM, h⟩
    by_cases hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D j = true
    · obtain ⟨j₀, hj₀, hj₀M, hlf⟩ := hlive
      exact tts_balanced_chart_of_private hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf hpr
    · have hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false := by
        intro j hj hjM
        cases h : ordinarySourceLiveBit χ.D j
        · rfl
        · exact absurd ⟨j, hj, hjM, h⟩ hlive
      have hz1 : ∀ j : ℕ, 0 < j → j < span χ.D →
          ordinarySourceLiveBit (rotate χ.D) j = false := fun j hj hjM =>
        (hna j hj hjM).symm.trans (hz0 j hj hjM)
      exact tts_allEast_chart_of_private hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hpr

end SkewRestorationBash
