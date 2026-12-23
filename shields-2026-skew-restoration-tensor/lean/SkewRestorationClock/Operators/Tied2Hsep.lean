/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Hsep.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CornerEq
import SkewRestorationClock.Operators.Tied2Facts
import SkewRestorationClock.Operators.TiedWindow
import SkewRestorationClock.Operators.TiedNeutral
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.Tied2CornerSpan
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.TiedWords

/-!
# The end components of a tied head are separate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`, so
`2 d < w`."

`tied_hsep`: for a tied head `t` with the largest signature of span `d ≤ w` in both readings, `2 d + 1 ≤ w`.
The source board has a cut after `t p + w - d - 1` (the cut before the trailing component, from the
reflected mate cut and the equal internal heads); if `2 d ≥ w`, this cut lies inside the leading window
`[t p, t p + d]`, whose source corner is nonzero because the mate corners are (the corners of the mate
blocks are, as a pair, those of the source blocks); a cut inside a window kills the corner.  For `d = w`
the window is the whole head, whose mate corners vanish by `hnosp`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- A cut of a matrix strictly inside a window kills the corner of its diagonal block. -/
theorem blk_corner_zero_of_cut {m : ℕ} {K : Type*} [Field K]
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {a d q : ℕ} (hq : IsCut L q) (h1 : a < q)
    (h2 : q ≤ a + d) : blk L a a (d + 1) 0 (Fin.last d) = 0 := by
  simp only [blk, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_last]
  exact hq a (a + d) h1 h2

/-- **The corners of the source blocks and of the mate blocks agree as a pair.**  The statement of
`source_mate_corner_data_win` without the cut data at the initial head. -/
theorem source_mate_corner_pair (p : ℕ) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ)
    (hm : Prof.span PH = Prof.span PF) {w : ℕ}
    (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1) :
    let a := blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let b := blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let c := blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let d := blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
      (Fin.last w)
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro a b c d
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, -⟩ := board_antiT hH h0H hlH
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hUF : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)
  have hUF' : constantCoeff (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)
  have hUH : constantCoeff (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUH' : constantCoeff (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hH2.row_eq_zero 0 h0H2)
  have hcorner := congrFun (congrFun hsum 0) (Fin.last w)
  simp only [Matrix.add_apply] at hcorner
  rw [kOp_corner _ _ _ hUF hUF', kOp_corner _ _ _ hUF' hUF, kOp_corner _ _ _ hUH hUH',
    kOp_corner _ _ _ hUH' hUH] at hcorner
  have sqa := corner_sq hw0 (isPaddedInverse_blk hF hw cF cF') Dr hDr
  have sqb := corner_sq hw0 (isPaddedInverse_blk hF2 hw cFa cFa') Dr hDr
  have sqc := corner_sq hw0 (isPaddedInverse_blk hH hw cH cH') Dr hDr
  have sqd := corner_sq hw0 (isPaddedInverse_blk hH2 hw cHa cHa') Dr hDr
  exact corner_pair_eq Dr sqa sqb sqc sqd hcorner

/-- **The end components of a tied head are separate.** -/
theorem tied_hsep {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hspanp : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH IH : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH' IH' : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH')) :
    2 * d + 1 ≤ χ.ω.width := by
  by_contra hcon
  have hw2 : χ.ω.width ≤ 2 * d := by omega
  have hw0 : 0 < χ.ω.width := by omega
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF'
    exact isConnectedSkew_translate t (hchart.1.2.2.2.isConnectedSkew_compose hchart.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hchart.1 hF' hchart.2 rfl hp hM hwp hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have h1 : ∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1 := by
    intro j hj
    obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      nlinarith), ← e1]
    exact hD.2 j hj
  have h2 : ∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1 := by
    intro j hj
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  have hpos : ∀ k, k < span χ.D * p + χ.ω.width →
      0 < wordHeight (wordX PF.cells) (wordY PF.cells) k :=
    fun k hk => hcw.height_pos k (by rw [hN']; exact hk)
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have hMt : (t + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht
  have hMt1 : (t + 1) * p = t * p + p := by ring
  have hbound : t * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  -- the heights at the head `t` from the cuts of the mate
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by omega) hcutM.1 hcutM.2
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at htd1
  rw [show Prof.span PF - (t * p + (d + 1)) =
    span χ.D * p + χ.ω.width - (t * p + d + 1) by rw [hspanP]; omega] at htd2
  have hpos1 : 1 ≤ t * p := Nat.mul_pos ht1 (by omega)
  have wct : WinCuts PF PH hm (t * p) (t * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨hpos1, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · have := h2 (t - 1) (by omega)
      have e : (t - 1 + 1) * p = t * p := by congr 1; omega
      rwa [e] at this
    · have hMi : span χ.D * p = t * p + (span χ.D - t) * p := by
        rw [← add_mul]; congr 1; omega
      have e : Prof.span PF - t * p = (span χ.D - t) * p + χ.ω.width := by omega
      rw [e]; exact h1 (span χ.D - t) (by omega)
    · simpa [Nat.add_assoc] using htd1
    · have : Prof.span PF - (t * p + (d + 1)) = Prof.span PF - (t * p + d + 1) := by omega
      rw [this, hspanP]; exact htd2
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span PF PH hS hm hd0 hbound wct (hspanp hbound)
    (hspanm hbound)
  rcases Nat.eq_or_lt_of_le hdle with hdeq | hdlt
  · subst hdeq
    exact hct (hnosp t ht1 ht).1
  · have hdw : d + 1 ≤ χ.ω.width := hdlt
    obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
      (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin
      hneutral h2 htd1 htd2
    obtain ⟨a1, a2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
      (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := span χ.D - t) (by omega) hdw
      (by omega) (by omega) hbin hneutral h2 hlead htrail
    have hMi : (span χ.D - t) * p + t * p = span χ.D * p := by
      rw [← Nat.add_mul]; congr 1; omega
    have e2 : span χ.D * p + χ.ω.width - ((span χ.D - t) * p + d + 1) =
        t * p + (χ.ω.width - d) - 1 := by omega
    rw [e2] at a2
    have hcF := four_cuts_of_heights PF PH hS hm (q := t * p + (χ.ω.width - d)) (by omega)
      (by omega) a2
      (by rw [show Prof.span PF - (t * p + (χ.ω.width - d)) = (span χ.D - t) * p + d by omega]; exact a1)
    have hz := blk_corner_zero_of_cut (Prof.properPaddedInverse PF) hcF.1.1 (a := t * p) (d := d)
      (q := t * p + (χ.ω.width - d)) (by omega) (by omega)
    have hpair := source_mate_corner_pair p PF PH hS t hm wct hd0 hbound
    rcases hpair with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hct (by rw [← k1]; exact hz)
    · exact hctm (by rw [← k1]; exact hz)

end SkewRestorationClock.Operators
