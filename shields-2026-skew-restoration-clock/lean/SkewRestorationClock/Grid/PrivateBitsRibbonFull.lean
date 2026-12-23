/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PrivateBitsRibbon
import SkewRestorationClock.Ribbon.Homog.Hrank
import SkewRestorationClock.Ribbon.SortedPairing
import SkewRestorationClock.Ribbon.WeakHeight

/-!
# The private bits for a ribbon outer, without the rank hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`: "every private interval has its prescribed bits from `K`") for a ribbon
outer.  `privateBits_ribbon_full` is `privateBits_ribbon` with its rank hypothesis `hrank`
discharged by `Ribbon.Homog.chart_private_rank` (the end ranks of the first and last private
windows agree: "the last private square is the turn of the opposite first one").  The remaining
input is the first private interval of the mate (`FirstPrivateIsK`, supplied by
`firstPrivateIsK_of_windowsAgree`): the sorted pairing of the source board exists
(`exists_sorted_pairing`) and is weak (`padded_col_le_row`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The private bits for a ribbon outer.** -/
theorem privateBits_ribbon_full {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (K : Diagram) (hfirst : FirstPrivateIsK PH p χ.ω.width K) :
    PrivateBitsFromK p χ.ω.width (M' + 1) PH.cells K := by
  have hB := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hB)
  have hweak := padded_col_le_row hB e he
  exact privateBits_ribbon hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak
    (Homog.chart_private_rank hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak) K hfirst

end SkewRestorationClock.Grid
