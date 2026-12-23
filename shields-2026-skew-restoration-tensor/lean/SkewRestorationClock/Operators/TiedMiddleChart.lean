/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedMiddleChart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.TiedMiddleCuts
import SkewRestorationClock.Operators.TiedEndsFull
import SkewRestorationClock.Operators.TiedMiddleSource

/-!
# The middle interval of `lem:tied` on a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the middle is stationary from 0 to `M` ... The first and last middle
determinants and ranks agree.  Apply `lem:stationary` with the whole driver to this subinterval."

`lem_tied_middle_chart`: for a proper legal chart with ribbon outer, an internal head `t`, `d > 0` with
`2 d + 2 ≤ w`, no spanning mate head and the cuts of the mate after the leading component, the heights
of the source at both ends of the middle of every head `0 ≤ i ≤ M` are `1` (`tied_heights_internal`,
`tied_ends_full`), hence the source has the chain cuts around the middle windows
(`chainCuts_of_heights`), and `tied_middle_flags` gives the equality of the selections of the middle
windows of the mate at the head `t` and the head `0`, in both readings.  The inputs that are not derived
are the paper's: the equality of the end traces of the mate's middle windows (`hΔ`, the end
determinants and ranks).  The stationarity of the source middle blocks across the heads is derived: the
lists of the initial, neutral and terminal heads differ in one slot position each, `a ≤ d` and
`a' ≥ w - d` (`tied_ends_full`), so the middle window selections agree, hence the blocks of the
projection (`blk_projOp_eq_of_winSel`), in both readings (`winSel_rev_stat`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The middle windows of the mate at the head `t` and the head `0` have the same selections.** -/
theorem lem_tied_middle_chart {F : Diagram} {χ : Chart} {p : ℕ}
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
    -- the end determinants and ranks of the mate's middle windows agree
    (hΔ : ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + span χ.D * p) (d + 1 + span χ.D * p) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
            (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1)))
    (hwi : d + 1 + t * p + (w' + 1) ≤ Prof.span PF + 1) (hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (winSel (d + 1 + t * p) w' hwi CH = winSel (d + 1) w' hw0 CH ∧
        winSel (d + 1 + t * p) w' hwi IH = winSel (d + 1) w' hw0 IH) ∧
      (winSel (d + 1 + t * p) w' hwi (IH.map Fin.revPerm.toEmbedding) =
          winSel (d + 1) w' hw0 (IH.map Fin.revPerm.toEmbedding) ∧
        winSel (d + 1 + t * p) w' hwi (CH.map Fin.revPerm.toEmbedding) =
          winSel (d + 1) w' hw0 (CH.map Fin.revPerm.toEmbedding)) := by
  have hdw : d + 1 ≤ χ.ω.width := by omega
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
  -- the heights at the head `t` from the cuts of the mate
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by
      have : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
      omega) hcutM.1 hcutM.2
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at htd1
  rw [show Prof.span PF - (t * p + (d + 1)) =
    span χ.D * p + χ.ω.width - (t * p + d + 1) by rw [hspanP]; omega] at htd2
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin
    hneutral h2 htd1 htd2
  obtain ⟨cs, s, t', R₀, C₀, -, -, -, hmix, -, -, -, hh0, hhM, hhint⟩ :=
    chart_heads hchart hF' hD PF v hFeq
  obtain ⟨hI, hT, hI2, hT2, hL0, hLM⟩ := tied_ends_full (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) cs s t' R₀ C₀ hmix (by omega) hdw
    (by omega) hM hbin hpos h2 hh0 hhM (hhint 1 le_rfl (by omega)) hlead htrail
  -- the heights at both ends of the middle of every head
  have hall : ∀ i ≤ span χ.D, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (χ.ω.width - d - 1)) = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨by rw [zero_mul, zero_add]; exact hI, by rw [zero_mul, zero_add]; exact hI2⟩
    · by_cases hiM : i = span χ.D
      · subst hiM
        refine ⟨hT2, ?_⟩
        have := hT
        rwa [show span χ.D * p + χ.ω.width - (d + 1) = span χ.D * p + (χ.ω.width - d - 1) by
          omega] at this
      · have hiM' : i < span χ.D := by omega
        obtain ⟨a1, -⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := i) (by omega) hdw hi0 hiM'
          hbin hneutral h2 hlead htrail
        obtain ⟨-, a2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := span χ.D - i) (by omega) hdw
          (by omega) (by omega) hbin hneutral h2 hlead htrail
        refine ⟨a1, ?_⟩
        have e : span χ.D * p + χ.ω.width - ((span χ.D - i) * p + d + 1) =
            i * p + (χ.ω.width - d - 1) := by
          have : (span χ.D - i) * p + i * p = span χ.D * p := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rwa [e] at a2
  obtain ⟨cp, cm⟩ := chainCuts_of_heights PF (M := span χ.D) (p := p) (w := χ.ω.width) (d := d)
    (by omega) hspanP (by omega) (by omega) hall (by simpa using h2 0 (by omega))
    (h1 (span χ.D - 1) (by omega))
  have e : χ.ω.width - 2 * d - 1 = w' + 1 := by omega
  rw [e] at cp cm
  -- the boards of the two profiles
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hposs : 0 < SkewGluing.span PF.cells := by
    have h := span_eq_of_isConnectedSkew hB
    have h2 := minContent_le (maxContent_mem hB.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hposs⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  -- the stationarity of the source middle blocks across the heads
  obtain ⟨hCFe, hIFe⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have hlist : ∀ i ≤ span χ.D, ∀ r, d + 1 ≤ r → r ≤ χ.ω.width - d - 1 →
      ((r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i).1 ↔
          r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).1) ∧
        (r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i).2 ↔
          r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2)) := by
    intro i hi r hr1 hr2
    obtain ⟨a0, a1⟩ := hL0 r hr1
    obtain ⟨b0, b1⟩ := hLM r hr2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · by_cases hiM : i = span χ.D
      · subst hiM; exact ⟨b0.trans a0.symm, b1.trans a1.symm⟩
      · rw [hneutral i hi0 (by omega)]; exact ⟨a0.symm, a1.symm⟩
  have hspanw : Prof.span PF = span χ.D * p + χ.ω.width := hspanP
  have hplusSel : ∀ i ≤ span χ.D, ∀ (hw1 : d + 1 + i * p + (w' + 1) ≤ Prof.span PF + 1)
      (hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1),
      winSel (d + 1 + i * p) w' hw1 CF = winSel (d + 1) w' hw0 CF ∧
        winSel (d + 1 + i * p) w' hw1 IF = winSel (d + 1) w' hw0 IF := by
    intro i hi hw1 hw0
    have hip : i * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi
    rw [hCFe, hIFe]
    constructor
    · ext x
      rw [mem_winSel_cols PF hw1 x, mem_winSel_cols PF hw0 x]
      have hr := (hlist i hi (d + 1 + x) (by omega) (by omega)).2
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
      have e1 : d + 1 + i * p + (x : ℕ) = i * p + (d + 1 + x) := by ring
      rw [e1]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
      · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
    · ext x
      rw [mem_winSel_rows PF hw1 x, mem_winSel_rows PF hw0 x]
      have hr := (hlist i hi (d + 1 + x) (by omega) (by omega)).1
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
      have e1 : d + 1 + i * p + (x : ℕ) = i * p + (d + 1 + x) := by ring
      rw [e1]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
      · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
  have hcutsAll := middle_isCuts_of_heights PF (M := span χ.D) (p := p) (w := χ.ω.width) (d := d)
    hspanP (by omega) hall
  have e : χ.ω.width - 2 * d - 1 = w' + 1 := by omega
  have hcutsAll' : ∀ i ≤ span χ.D, (IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p + (w' + 1))) ∧
      (IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p + (w' + 1))) := by
    intro i hi; have := hcutsAll i hi; rwa [e] at this
  have hc0 := hcutsAll' 0 (Nat.zero_le _)
  simp only [zero_mul, add_zero] at hc0
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  have stp : ∀ i ≤ span χ.D, blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        (d + 1 + i * p) (d + 1 + i * p) (w' + 1) =
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (d + 1) (d + 1) (w' + 1) := by
    intro i hi
    have hip : i * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi
    have hw1 : d + 1 + i * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
    have hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1 := by omega
    obtain ⟨s1, s2⟩ := hplusSel i hi hw1 hw0
    exact blk_projOp_eq_of_winSel hF hw1 hw0 (hcutsAll' i hi).1.1 (hcutsAll' i hi).1.2 hc0.1.1
      hc0.1.2 s1 s2
  have stm : ∀ i ≤ span χ.D,
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (d + 1 + i * p) (d + 1 + i * p) (w' + 1) =
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (d + 1) (d + 1)
        (w' + 1) := by
    intro i hi
    have hip : i * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi
    have hw1 : d + 1 + i * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
    have hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1 := by omega
    have r1 := winSel_rev_stat (m := Prof.span PF) (M := span χ.D) (p := p) (w := χ.ω.width)
      (d := d) (w' := w') hspanP hw' IF (fun j hj hwj hw0' => (hplusSel j hj hwj hw0').2) i hi hw1 hw0
    have r2 := winSel_rev_stat (m := Prof.span PF) (M := span χ.D) (p := p) (w := χ.ω.width)
      (d := d) (w' := w') hspanP hw' CF (fun j hj hwj hw0' => (hplusSel j hj hwj hw0').1) i hi hw1 hw0
    exact blk_projOp_eq_of_winSel hF2 hw1 hw0 (hcutsAll' i hi).2.1 (hcutsAll' i hi).2.2 hc0.2.1
      hc0.2.2 r1 r2
  have hMp : p ≤ span χ.D * p := Nat.le_mul_of_pos_left p (by omega)
  have key := tied_middle_flags hF hH h0F h0H hlF hlH hχ (s := p) (w := w') (a := d + 1)
    (M := span χ.D) (by omega) (by omega) (by omega) cp cm stp stm hΔ
  exact ⟨CH, IH, hH, key t ht.le hwi hw0⟩

end SkewRestorationClock.Operators
