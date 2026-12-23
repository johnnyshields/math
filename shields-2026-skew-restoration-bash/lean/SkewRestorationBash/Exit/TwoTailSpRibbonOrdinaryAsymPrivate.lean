/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPrivate
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymOneTail
import SkewRestorationBash.OrdinaryAsymmetricOriginalPrivate

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymPrivate.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# Private stationarity of the specified mate at an asymmetric pair

If some reflected pair of coarse source steps differs, every private block of the unchanged mate
repeats the first private block.  This is the stationarity statement the chart assembly needs,
for a legal ordinary mark with any phases.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- Lower-tail ordinary case with an asymmetric reflected pair: the proper legal chart of the
specified mate follows from the interior pin words alone. -/
theorem tts_ordinary_one_tail_chart_of_pin_words {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hTT : TwoTailSectorSp χ.ω s t)
    (hshort : s < χ.ω.widthZ) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (hpins : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  tts_ordinary_one_tail_chart_of_pin_and_private_words hχ hW hHH hI hH hEq hph hTT hshort hj hjM hAs
    hpins (ordinary_private_stationary_of_asymmetric hχ hW hHH hI hH hEq hj hjM hAs)

end SkewRestorationBash
