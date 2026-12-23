/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedNrMain.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedNrChart
import SkewRestorationClock.Operators.Tied2SigDerive
import SkewRestorationClock.Operators.Tied2RowsInit

/-!
# The tied case at the first internal head of a nonribbon chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "If both top signatures coincide at positive span, use the shorter pole argument of
`lem:tied` at just the initial, first internal, last internal and terminal sites.  The first and
reflected last internal heads are free; the required subcuts transfer at those sites. [...] The
inclusion now follows on the entire head."

`incl_tied_chart`: on a chart source `PF` and a Schur mate `PH`, with the cuts of the source board in
both readings at the ends of the windows of the initial and first internal heads (`p`, `p + w + 1`,
`w + 1`) and after the leading component `[0, d]` of the first internal head, the nonzero equal corners
of the two source reads there, the agreement of the source heads `M - 1` and `1`, and `eq:free-first`,
`Incl w p` holds for every padded inverse `(CH, IH)` of the mate board.  The outer is not assumed to be a
ribbon and no mate head other than the first is assumed nonspanning.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **The initial inclusion at the first internal head of a nonribbon chart source, tied case.** -/
theorem incl_tied_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {d : ℕ} (hd0 : 0 < d)
    (hsep : 2 * d + 1 ≤ χ.ω.width)
    (hcp : IsCut (Prof.properPaddedInverse PF) p ∧ IsCut (antiT (Prof.properPaddedInverse PF)) p)
    (hcpw : IsCut (Prof.properPaddedInverse PF) (p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (p + (χ.ω.width + 1)))
    (hcw : IsCut (Prof.properPaddedInverse PF) (χ.ω.width + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (χ.ω.width + 1))
    (hcd : IsCut (Prof.properPaddedInverse PF) (p + (d + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (p + (d + 1)))
    (hlast : headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D - 1) =
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1)
    (hsa : blk (Prof.properPaddedInverse PF) (1 * p) (1 * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (1 * p) (1 * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (1 * p) (1 * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (1 * p) (1 * p) (d + 1) 0 (Fin.last d))
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (hfree : ∀ x, rhoRow χ.ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH)
        jtSeries) ⬝ᵥ x = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p
          (χ.ω.width + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
          (span χ.D * p) (span χ.D * p) (χ.ω.width + 1) *ᵥ x)
    (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1) (hws : p + (χ.ω.width + 1) ≤ Prof.span PF + 1) :
    Incl χ.ω.width p hw0 hws CH IH := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hspan : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hp1 : 1 ≤ p := by omega
  have hMp : p ≤ span χ.D * p := Nat.le_mul_of_pos_left p (by omega)
  have hMp2 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hcp' := heights_of_cut4 PF (q := p) hp1 (by omega) hcp.1 hcp.2
  have hcpw' := heights_of_cut4 PF (q := p + (χ.ω.width + 1)) (by omega) (by omega) hcpw.1 hcpw.2
  have hcw' := heights_of_cut4 PF (q := χ.ω.width + 1) (by omega) (by omega) hcw.1 hcw.2
  have hcd' := heights_of_cut4 PF (q := p + (d + 1)) (by omega) (by omega) hcd.1 hcd.2
  obtain ⟨hSTW, hTH⟩ := tiedWordsLoc_of_chart hchart hF' PF v hFeq hd0 hsep
    (by simpa using hcp')
    (by rw [show p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega] at hcpw'
        rw [show Prof.span PF - (p + (χ.ω.width + 1)) = Prof.span PF - (p + χ.ω.width + 1) by omega]
          at hcpw'
        exact hcpw')
    (by rw [show χ.ω.width + 1 - 1 = χ.ω.width by omega] at hcw'; exact hcw')
    (by rw [show p + (d + 1) - 1 = p + d by omega] at hcd'
        rw [show Prof.span PF - (p + (d + 1)) = Prof.span PF - (p + d + 1) by omega] at hcd'
        exact hcd')
    hlast
  have hws1 : 1 * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  have wc1 : WinCuts PF PH hm (1 * p) (1 * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.p1
    · rw [show Prof.span PF - 1 * p = span χ.D * p + χ.ω.width - p by omega]; exact hTH.p2
    · rw [show 1 * p + (d + 1) - 1 = p + d by omega]; exact hTH.pd
    · rw [show Prof.span PF - (1 * p + (d + 1)) = span χ.D * p + χ.ω.width - (p + d + 1) by omega]
      exact hTH.pd'
  obtain ⟨hct, hctm, hcct⟩ := tied_mate_corners PF PH hS hm hd0 hws1 wc1 hsa hsb hcolor
  have hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws1 CH ∧ Fin.last d ∈ winSel (1 * p) d hws1 IH ∧
        NoStart (winSel (1 * p) d hws1 CH) (winSel (1 * p) d hws1 IH) :=
    tied_hspan_of_corner PF PH hm hd0 hws1 wc1.2.1 wc1.2.2.1 hct
  have hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws1 CH' ∧ Fin.last d ∈ winSel (1 * p) d hws1 IH' ∧
        NoStart (winSel (1 * p) d hws1 CH') (winSel (1 * p) d hws1 IH') :=
    tied_hspan_of_corner_minus PF PH hm hd0 hws1 wc1.2.2.2.1 wc1.2.2.2.2 hctm
  obtain ⟨hconjF, hconjH⟩ := conj_of_signature PF PH hS hp1 hsep hspan hd0 (by omega) hm hTH hws1
    hspanp hspanm
  exact incl_tied_words_loc PF PH hS hp1 hsep hspan hd0 (by omega) hm hSTW hTH hconjF hconjH hws1
    hspanp hspanm hcct hH h0 hlastH hfree

end SkewRestorationClock.Cell
