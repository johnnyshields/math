/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteFinal
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailLiveSiteExit
import SkewRestorationBash.Exit.TwoTailLiveSiteCaps
import SkewRestorationBash.Exit.LiveSiteChart
import SkewRestorationBash.Exit.OneTailBalancedPinWords

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveSiteFinal.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The chart of the mate of a nonasymmetric source with a live site

Assembly of the balanced live-site exit at one tail: `tt_live_site_exit_core` supplies the readings,
the mate bands in the form `Z − bit • pole ± X` and the vanishing northeast defect `X`;
`tt_calibrated_caps_of_mate_flags` supplies the calibrated words and excludes the spanning zero choice
from the omitted-row flags; `balanced_pin_words_calibrated` returns the pin words; and
`ordinary_one_tail_chart_of_calibrated_private` returns the chart.

**Conditional on the private stationarity** `hpriv : OrdinaryPrivateStationary H p w`, which is the
two-window cutoff of `rs:two-window-cutoff` and is not yet proved in the balanced case.  This is an
intermediate form and not the delivered closer.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Final

/-- **The chart of the mate at a balanced live site, conditional on private stationarity.**
For a two-tail ordinary source with phases `(s₀, t)`, `s₀ < w`, `0 < t`, whose native zero board does
not span (`TwoTailSector`), reflected coarse steps that agree, and a live
interior step, the specified mate has a proper legal chart, given the private stationarity of the
mate.  The spanning disjunct of the mate's calibrated slot is excluded by the sector; the pin words come
from `balanced_pin_words_calibrated`. -/
theorem tt_ordinary_one_tail_chart_of_balanced_live_site {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile χ.ω.W).2)
    {j₀ : ℕ} (hj₀ : 0 < j₀) (hjM₀ : j₀ < span χ.D)
    (hlf₀ : ordinarySourceLiveBit χ.D j₀ = true)
    (hna : ∀ j, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  obtain ⟨U, hU, hUw, a, b, hwords₀, hax, hbY, hOB, hOC, hUm, hdis⟩ := tt_live_site_exit_core hχ hW
    hHH hI hH hs hph hTT hshort hNF hNH α hα hj₀ hjM₀ hlf₀ hna hd₀ hd₁
  obtain ⟨-, -, hx0, hxw, hy0, hyw, hZero, hfirst, hlast⟩ := tt_calibrated_caps_of_mate_flags hχ hW
    hHH hI hH hs hph hTT hshort hNF hNH α hα hd₀ hd₁ U hU hUw a b hOB hOC hUm
  rcases hdis with hsp | ⟨Ra, Rb, Sa, Sb, X, r, hbands, hup, -, -, -, -, -, -, hcap, hV, hZr, hZc, -, -⟩
  · exact absurd hsp hZero
  have hpins := balanced_pin_words_calibrated hχ hW hI hH hs hNF hNH U hU hUw a b Ra Rb X hj₀
    hjM₀ hlf₀ hwords₀ hax hbY hV hZr hZc hd₀ hcap (fun k hk hkM => (hbands k hk hkM).1) hup
    hfirst hlast
  exact ordinary_one_tail_chart_of_calibrated_private hχ hW hI hH hs hU hUw hx0 hxw hy0 hyw
    ⟨hfirst, hlast⟩ hpins hpriv

end Final

end SkewRestorationBash
