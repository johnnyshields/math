/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChart
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChain4
import SkewRestorationBash.Exit.LiveSiteExit

/-!
# The chart of the mate at a balanced live site

The balanced analog of `ordinary_one_tail_chart_of_pin_words_nonempty` and
`ordinary_one_tail_chart_of_asymmetric_nonempty`.

The asymmetric statements carry the asymmetric pair `hAs` through three inputs: the calibrated caps
(`ordinary_one_tail_calibrated_original_caps`), the private stationarity
(`ordinary_private_stationary_of_asymmetric`) and, in the second statement, the derivation of the
vanishing northeast defect from the known-site zero defect, the weak lift, the remote return and
the calibrated native edge frames (`hKnown`, `hWeakOfKnown`, `hFrames`, `hCornerLink`, `hSrc` and
the outgoing row `R`).

Here the calibrated caps are an input (`calibrated_caps_of_mate_flags` supplies them from the flags
of the mate alone), the private stationarity is an input (`hpriv`), and the vanishing northeast
defect of the mate is not derived from any of the weak-lift or frame data: the nonspanning
consumer `live_site_upper_zero` returns it, with the mate bands in the form
`Z - bit • pole ± X`, and it is consumed by `hWords`.  None of `hKnown`, `hWeakOfKnown`, `hFrames`,
`hCornerLink`, `hSrc` or the outgoing row is a hypothesis.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

section Chart

/-- **The chart of the mate from calibrated caps, the pin words and the private stationarity.**
The pin words are the only place the defect enters. -/
theorem ordinary_one_tail_chart_of_calibrated_private {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width) {x y : ℤ}
    (hx0 : 0 < x) (hxw : x ≤ χ.ω.width) (hy0 : 0 ≤ y) (hyw : y < χ.ω.width)
    (hcal : OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (hpins : ∀ (U' : Diagram) (x' y' : ℤ), IsConnectedSkew U' → span U' = χ.ω.width →
      OrdinaryCapCalibratedWords H U' (span χ.D) χ.ω.period.toNat χ.ω.width x' y' →
      OrdinaryPinWords H U' (span χ.D) χ.ω.period.toNat χ.ω.width x' y')
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  obtain ⟨η, hη, hηH, -, hWeq, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN
    hUw hc hx0 hxw hy0 hyw hcal.1 hcal.2 (hpins U x y hU hUw hcal) hpriv
  refine ⟨η, hη, hηH, ?_⟩
  rw [hWeq]
  exact hU.2.1.image _

end Chart

end SkewRestorationBash
