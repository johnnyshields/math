/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/TiedRankDischarge.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedChartRank
import SkewRestorationClock.Ribbon.Homog.UnitMiddle

/-!
# `lem:tied` on a ribbon chart without a rank input

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The first and last middle determinants and ranks agree."

`lem_tied_chart_of_counts` is `lem_tied_chart_rank` with the equality of the end ranks of the mate's
middle windows derived (`tied_middle_rank`) from the equal counts of every prime and of the units.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- **`lem:tied`, the three intervals, with no rank input.**  `lem_tied_chart_rank` with the end ranks
of the middle windows discharged by `tied_middle_rank` (equal counts of every prime and of the
units). -/
theorem lem_tied_chart_of_counts {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    -- the tied signatures of the mate
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH ∧
        NoStart (winSel (t * p) d (by omega) CH) (winSel (t * p) d (by omega) IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH' ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH' ∧
        NoStart (winSel (t * p) d (by omega) CH') (winSel (t * p) d (by omega) IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    -- the trailing interval
    (hTrail : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (∀ x : Fin (χ.ω.width + 1), χ.ω.width - d ≤ (x : ℕ) → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), χ.ω.width - d ≤ (x : ℕ) →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨eF, heF⟩ := exists_sorted_pairing
    (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
  have hweakF := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) eF heF
  exact lem_tied_chart hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hwfull hspanp
    hspanm hassoc
    (lem_tied_hDelta hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hwfull hspanp
      hspanm eF heF hweakF
        (tied_middle_rank hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hwfull hspanp
          hspanm eF heF hweakF)) hTrail

end SkewRestorationClock.Operators
