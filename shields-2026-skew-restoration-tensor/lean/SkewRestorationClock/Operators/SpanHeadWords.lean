/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadWords.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsSrcIncl
import SkewRestorationClock.Operators.SpanHeadSource
import SkewRestorationClock.Operators.ChartVaries
import SkewRestorationClock.Operators.SpanHeadDich

/-!
# `lem:span-head` on a chart with the source inclusions derived

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`lem_span_head_main_src_words` is `lem_span_head_main_src` with the inclusions `hsrcIncl` of the
source selections derived from the words of the source (`hsrcIncl_of_slotWords`): the named inputs
are that `t` is an internal block.  The two mate heads may carry the same color or different
colors (`lem_span_head_main_src_dich`).  The at-most-two-varying input is `varies_le_two_of_chartOf`
(`ChartVaries`), and the spanning pattern of the source heads is derived from the corners
(`HeadsSrcCorner`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`lem:span-head`** on a chart with the plus head of the mate spanning, the source residue and
the source inclusions derived. -/
theorem lem_span_head_main_src_words {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1) (ht1 : 1 ≤ t)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH')) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hN : Prof.span PF = span χ.D * p + w := by
    have h1 := Prof.span_cells (P := PF)
    have h2 : SkewGluing.span F = Prof.span PF := by
      rw [hFeq, SkewGluing.span_translate]; exact h1
    omega
  have hN' : SkewGluing.span PF.cells = span χ.D * p + w := by
    rw [Prof.span_cells]; exact hN
  have hVF := varies_le_two_of_chartOf hchart hF' PF.isConnectedSkew_cells v hFeq
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies PF.isConnectedSkew_cells hp hM (by omega) hN' hVF
  exact lem_span_head_main_src_dich hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw hspanp hspanm
    (hsrcIncl_of_slotWords PF hSW (by omega) hN ht1 ht hw)

/-- **`lem:span-head`** on a chart with only the minus head of the mate spanning, the source
residue and the source inclusions derived. -/
theorem lem_span_head_main_minus_src_words {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1) (ht1 : 1 ≤ t)
    (hnonp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∉ winSel (t * p) w hw CH)
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' ∧ Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH')) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hN : Prof.span PF = span χ.D * p + w := by
    have h1 := Prof.span_cells (P := PF)
    have h2 : SkewGluing.span F = Prof.span PF := by
      rw [hFeq, SkewGluing.span_translate]; exact h1
    omega
  have hN' : SkewGluing.span PF.cells = span χ.D * p + w := by
    rw [Prof.span_cells]; exact hN
  have hVF := varies_le_two_of_chartOf hchart hF' PF.isConnectedSkew_cells v hFeq
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies PF.isConnectedSkew_cells hp hM (by omega) hN' hVF
  exact lem_span_head_main_minus_src hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw hnonp hspanm
    (hsrcIncl_of_slotWords PF hSW (by omega) hN ht1 ht hw)

end SkewRestorationClock.Operators
