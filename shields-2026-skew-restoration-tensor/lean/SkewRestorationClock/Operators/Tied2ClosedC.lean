/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ClosedC.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Chart
import SkewRestorationClock.Operators.Tied2HTrailC
import SkewRestorationClock.Operators.Tied2CornerEq
import SkewRestorationClock.Operators.Tied2Facts
import SkewRestorationClock.Operators.Tied2Sel
import SkewRestorationClock.Operators.TiedIncl
import SkewRestorationClock.Operators.TiedCross
import SkewRestorationClock.Operators.Tied2CornerSpan
import SkewRestorationClock.Operators.Tied2Conj

/-!
# `lem:tied` on a ribbon chart without the trailing input

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Combining the three intervals proves the inclusion."

`lem_tied_chart_closed_corner` is `lem_tied_chart_all` with the trailing-interval input `hTrail` replaced
by `tied_hTrail_corner` (the terminal interval by reflection of the leading interval of the head
`M - t`).  The word facts, the equal source windows at the heads `M - t` and `M`, the first-row
inclusions of `lem:include` and the nonzero corners of the mate at the head `M - t` are derived from the
chart.  The leading colors at the head `M - t` are those at the head `t`: the mate corners at `t` are
equal by `hassoc` (`mate_corner_eq_of_assoc`) and stay equal at `M - t` because the source windows agree
(`mate_corner_eq_transfer`); the conjugate colors follow by `chi_conj_eq_of_chi_eq`.  The hypotheses are
those of `lem_tied_chart_all` without `hTrail`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`lem:tied` for every width `w ≥ 2d + 1`.**  The case `w = 2d + 1` is
`lem_tied_chart_empty_middle`; the case `w ≥ 2d + 2` is `lem_tied_chart_of_counts`. -/
theorem lem_tied_chart_closed_corner {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : 2 * d + 1 ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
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
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding)   := by
  have hdw : d + 1 ≤ χ.ω.width := by omega
  obtain ⟨hspanP, h1, h2, hall, hneutral, hLM, hL0⟩ := tied_chart_facts hchart hF' hD PF PH v hFeq hS
    hm ht1 ht hd0 hw' hnosp hcutM
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hp1 : 1 ≤ p := by omega
  have hB := PF.isConnectedSkew_cells
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  set s := span χ.D - t with hsdef
  have hs1 : 1 ≤ s := by omega
  have hsM : s < span χ.D := by omega
  have hst : s + t = span χ.D := by omega
  have hMp : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hws : s * p + (d + 1) ≤ Prof.span PF + 1 := by have := hMp s hsM.le; omega
  have hwM : span χ.D * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hwt : t * p + (d + 1) ≤ Prof.span PF + 1 := by have := hMp t ht.le; omega
  -- source windows
  have hSel : ∀ j j', 1 ≤ j → j ≤ span χ.D → 1 ≤ j' → j' ≤ span χ.D →
      ∀ (hwj : j * p + (d + 1) ≤ Prof.span PF + 1) (hwj' : j' * p + (d + 1) ≤ Prof.span PF + 1)
        (CF IF : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (j * p) d hwj CF = winSel (j' * p) d hwj' CF ∧
        winSel (j * p) d hwj IF = winSel (j' * p) d hwj' IF ∧
        winSel (j * p) d hwj (CF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (j * p) d hwj (IF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (IF.map Fin.revPerm.toEmbedding) := by
    intro j j' hj hjM hj' hjM' hwj hwj' CF IF hF
    obtain ⟨hC, hI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    exact lead_sel_eq PF hspanP (by omega) hj hjM hj' hjM' hneutral hLM hL0 hp1 hwj hwj' CF IF hC hI
  -- the nonzero corners of the mate at the head `t`
  have wct := winCuts_lead PF PH hS hm hp1 hspanP hdw ht1 ht.le h1 h2 hall
  have wcs := winCuts_lead PF PH hS hm hp1 hspanP hdw hs1 hsM.le h1 h2 hall
  have wc0 := winCuts_init PF PH hS hm hspanP hdw hall
  have wc0' : WinCuts PF PH hm (0 * p) (d + 1) := by simpa using wc0
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span PF PH hS hm hd0 hwt wct hspanp hspanm
  -- the conjugate diagrams are not degenerate: the source has no cut inside the leading window
  obtain ⟨eF, heF⟩ := exists_sorted_pairing
    (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
  have hweakF := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) eF heF
  obtain ⟨hcP, -⟩ := source_cross_pos p PF PH hS t hm wct wc0' hd0 hwt hspanp hspanm eF heF hweakF
  obtain ⟨hconjF, hconjH⟩ := conjN_pos_of_cross PF PH hS hm (q := t * p + 1) (by omega)
    (by omega) eF heF hweakF (hcP _ (by omega) (by omega))
  obtain ⟨hcs, hcsm⟩ := corner_ne_zero_terminal PF PH hS hm (p := p) (M := s) (s := t) hd0 hwt hws
    wct wcs wc0' hct hctm
    (fun CF IF hF => hSel t s ht1 ht.le hs1 hsM.le hwt hws CF IF hF)
  -- the first-row inclusions at the head `s`
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM (by omega) hN'
    (varies_le_two_of_chartOf hchart hF' hB v hFeq)
  have hIncl := hsrcIncl_short PF hSW (by omega) hspanP (by omega : d ≤ χ.ω.width) hs1 hsM hws
  have wcM := winCuts_lead PF PH hS hm hp1 hspanP hdw (show 1 ≤ span χ.D by omega) le_rfl h1 h2 hall
  have hcct := mate_corner_eq_of_assoc PF PH hS hm hd0 hwt wct hct hctm hassoc
  have hcor := mate_corner_eq_transfer PF PH hS hm hd0 hwt hws wct wcs wc0
    (fun CF IF hF => hSel t s ht1 ht.le hs1 hsM.le hwt hws CF IF hF) hcct
  have hTr := tied_hTrail_corner PF PH hS (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (s := s)
    (t := t) (by omega) hspanP hd0 hdw hs1 hsM hst hwfull hm wcs wcM wc0 hconjF hconjH hws hwM hcs
    hcsm hcor
    (fun CF IF hF => hSel s (span χ.D) hs1 hsM.le (by omega) le_rfl hws hwM CF IF hF) hIncl
  exact lem_tied_chart_all hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hwfull hspanp
    hspanm hassoc hTr

end SkewRestorationClock.Operators
