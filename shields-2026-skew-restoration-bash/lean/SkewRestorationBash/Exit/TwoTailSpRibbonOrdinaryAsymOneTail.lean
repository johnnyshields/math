/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChart

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymOneTail.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The ordinary one-tail chart from an asymmetric pair

In the lower-tail ordinary case with an asymmetric reflected pair, the cap-calibration producer
and the original grid return everything the chart needs except two statements about the
specified mate: the word at each interior pin, and stationarity of the private residues.  The
chart follows from exactly those two.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- Lower-tail ordinary case with an asymmetric reflected pair: the proper legal chart of the
specified mate follows from the interior pin words and the private stationarity, which are
quantified over the overlap and slots that the cap calibration returns. -/
theorem tts_ordinary_one_tail_chart_of_pin_and_private_words {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hpins : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (hprivate : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  have hcap := tt_calibrated_original_caps_spanning hχ hW hHH hI hH hEq hph hshort hTT.2.1 (spZ_spec χ.ω s t hTT.2.2).1 (spZ_spec χ.ω s t hTT.2.2).2.1 (spZ_spec χ.ω s t hTT.2.2).2.2.1 (spZ_spec χ.ω s t hTT.2.2).2.2.2 hj hjM hAs
  dsimp only at hcap
  obtain ⟨-, -, U, hU, hUw, a, b, -, -, -, -, hx0, hxw, hy0, hyw, hlo, hhi⟩ := hcap
  obtain ⟨η, hη, hηH, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN hUw hc
    hx0 hxw hy0 hyw hlo hhi (hpins U _ _ hU hUw ⟨hlo, hhi⟩) hprivate
  exact ⟨η, hη, hηH⟩

end SkewRestorationBash
