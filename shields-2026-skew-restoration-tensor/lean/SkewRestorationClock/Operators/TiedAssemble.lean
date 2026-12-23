/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedAssemble.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TiedLeading
import SkewRestorationClock.Operators.TiedWords
import SkewRestorationClock.Operators.TiedEnds
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.TiedNeutral
import SkewRestorationClock.Operators.SpanHeadWords
import SkewRestorationClock.Ribbon.ChartHeads

/-!
# `lem:tied` on the leading interval of a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`).

`lem_tied_leading_chart`: for a proper legal chart with ribbon outer of length `M`, an internal head
`t`, and `d` with `d + 1 ≤ w`, the selected columns of both mate heads on the leading window
`[t p, t p + d]` are selected columns of the initial window, and likewise for the reflected reading.
The inputs that are not derived are the paper's statements about the mate signatures and about the
source neutral head:

* `hneutral`, `hlead`, `htrail`, `hI`, `hT`: all internal heads are one neutral choice, whose head
  `1` has the separate components `[0, d]`, `[w - d, w]`; the initial and terminal heads have the cuts
  after the leading component and before the terminal component (`tied_heights_internal`,
  `tied_leading_cuts`).  `lem_tied_leading_chart_ends` drops `hI`, `hT`: they follow from the neutral
  head and the positivity of the heights (`tied_ends`), and `hneutral`: it follows from the vanishing of
  the corners of the mate heads at every internal index, that is, from "no internal head spans"
  (`hnosp`, `source_heads_eq_of_nospan`);
* `hspanp`, `hspanm`, `hassoc`: both mate heads span the leading window with no start inside, in
  associate colors (the tied signatures);
The first row of the sum of the two source `𝒦`-blocks has at most a simple pole at every pole
coordinate of the top letter of the window, which is derived (`first_row_sum_simplePole`).

The two last-column statements of `lem:include`, which compare the leading interval with the terminal
interval and fail for `d < w`, are not used (`lem_tied_win_src`, `hsrcIncl_short`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`lem:tied`, the leading interval of a ribbon chart.** -/
theorem lem_tied_leading_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdw : d + 1 ≤ χ.ω.width)
    -- the source neutral head
    (hneutral : ∀ j, 1 ≤ j → j < span χ.D →
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j =
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1)
    (hlead : heightB PF.cells (p + d) = 1)
    (htrail : heightB PF.cells (p + (χ.ω.width - d - 1)) = 1)
    -- the initial and terminal heads
    (hI : heightB PF.cells d = 1)
    (hT : heightB PF.cells (Prof.span PF - (d + 1)) = 1)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    -- the tied signatures of the mate
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw CH →
        ∃ h : d + 1 ≤ Prof.span PF + 1, winEmb 0 d (by omega) x ∈ CH) ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : d + 1 ≤ Prof.span PF + 1,
          winEmb 0 d (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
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
  -- the heights of the internal heads
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  obtain ⟨htd1, htd2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells) (M := span χ.D)
    (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin hneutral h2 hlead htrail
  have htd : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + d + 1)) = 1 := by
    refine ⟨htd1, ?_⟩
    rw [hspanP]; exact htd2
  obtain ⟨hc, hc0⟩ := tied_leading_cuts PF PH hS hm (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (t := t) (by omega) hspanP hdw ht h1 h2 htd ⟨hI, hT⟩
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM (by omega) hN'
    (varies_le_two_of_chartOf hchart hF' hB v hFeq)
  exact lem_tied_win_src p PF PH hS t hm hc hc0 hd0 hw hspanp hspanm hassoc
    (hsrcIncl_short PF hSW (by omega) hspanP (by omega) ht1 ht hw)

/-- **`lem:tied`, the leading interval of a ribbon chart, with the cuts of the initial and terminal
heads derived** from the neutral head (`tied_ends`): `lem_tied_leading_chart` without `hI`, `hT`. -/
theorem lem_tied_leading_chart_ends {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdw : d + 1 ≤ χ.ω.width)
    -- no internal head of the mate spans
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    -- the source neutral head
    (hlead : heightB PF.cells (p + d) = 1)
    (htrail : heightB PF.cells (p + (χ.ω.width - d - 1)) = 1)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    -- the tied signatures of the mate
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw CH →
        ∃ h : d + 1 ≤ Prof.span PF + 1, winEmb 0 d (by omega) x ∈ CH) ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : d + 1 ≤ Prof.span PF + 1,
          winEmb 0 d (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm (by omega) hnosp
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
  -- the heights of the internal heads
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  obtain ⟨htd1, htd2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells) (M := span χ.D)
    (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin hneutral h2 hlead htrail
  have htd : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + d + 1)) = 1 := by
    refine ⟨htd1, ?_⟩
    rw [hspanP]; exact htd2
  obtain ⟨cs, s, t', R₀, C₀, -, -, -, hmix, -, -, -, hh0, hhM, hhint⟩ :=
    chart_heads hchart hF' hD PF v hFeq
  have hpos : ∀ k, k < span χ.D * p + χ.ω.width →
      0 < wordHeight (wordX PF.cells) (wordY PF.cells) k :=
    fun k hk => hcw.height_pos k (by rw [hN']; exact hk)
  obtain ⟨hI, hT'⟩ := tied_ends (wordX PF.cells) (wordY PF.cells) (M := span χ.D) (p := p)
    (w := χ.ω.width) (d := d) cs s t' R₀ C₀ hmix (by omega) hdw hM hbin hpos h2 hh0 hhM
    (hhint 1 le_rfl (by omega)) hlead htrail
  have hT : heightB PF.cells (Prof.span PF - (d + 1)) = 1 := by
    rw [hspanP]; exact hT'
  obtain ⟨hc, hc0⟩ := tied_leading_cuts PF PH hS hm (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (t := t) (by omega) hspanP hdw ht h1 h2 htd ⟨hI, hT⟩
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM (by omega) hN'
    (varies_le_two_of_chartOf hchart hF' hB v hFeq)
  exact lem_tied_win_src p PF PH hS t hm hc hc0 hd0 hw hspanp hspanm hassoc
    (hsrcIncl_short PF hSW (by omega) hspanP (by omega) ht1 ht hw)

end SkewRestorationClock.Operators
