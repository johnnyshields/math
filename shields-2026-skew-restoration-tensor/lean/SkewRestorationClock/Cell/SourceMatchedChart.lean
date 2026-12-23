/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceMatchedChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadSumsEnd
import SkewRestorationClock.Cell.SourceMatched

/-!
# `SourceHeadSumsM` for a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).  The caps of the source at the head `p` use `H_D(1) = 1`
only (`chart_P1_cuts_nohh`, `chart_source_caps_AB`, `source_child_cap_start`); the cap at `M' p` uses
`H_D(M' - 1) = 1`.  `sourceHeadSumsM_of_chart_source` gives the three shapes of `SourceHeadSumsM`
from the guard `O₁.a 1 = O₂.a 1 → H_D(1) = 1` and from the span of the last border of the source,
`span P₁ - O₁.a r != O₂.e 0` when `H_D(M' - 1) != 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial
  SkewRestorationClock.Compensation

/-- **The cuts of the board of a chart source from `H_D(1) = 1`.** -/
theorem chart_P1_cuts_nohh {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M') (hw : w < p) (hh1 : heightB χ.D 1 = 1) :
    Prof.span P₁ = (M' + 1) * p + w ∧ IsCut (Prof.properPaddedInverse P₁) (w + 1) ∧
      IsCut (Prof.properPaddedInverse P₁) p ∧ IsCut (Prof.properPaddedInverse P₁) (p + (w + 1)) ∧
      IsCut (Prof.properPaddedInverse P₁) (M' * p + (w + 1)) ∧
      IsCut (Prof.properPaddedInverse P₁) ((M' + 1) * p) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw hN
  have a0 := hfacts 0 (by omega)
  have a1 := hfacts 1 (by omega)
  have a3 := hfacts M' (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D M' = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM, Nat.add_sub_cancel] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hM'p : 1 ≤ M' * p := Nat.mul_pos (by omega) (by omega)
  have hw0 : heightB P₁.cells w = 1 := by
    have := a0.1.symm.trans z1; simpa using this
  have hp1 : heightB P₁.cells (p - 1) = 1 := by
    have h0 : heightB P₁.cells (0 * p + w) = 1 := a0.1.symm.trans z1
    have h1 := a0.2.1.symm.trans h0
    rwa [show (0 + 1) * p - 1 = p - 1 by omega] at h1
  have hhc1 : heightB P₁.cells (p + w) = 1 := by
    have := a1.1.symm.trans hh1
    rwa [one_mul] at this
  have hhc3 : heightB P₁.cells (M' * p + w) = 1 := a3.1.symm.trans z2
  have hMm : heightB P₁.cells ((M' + 1) * p - 1) = 1 := a3.2.1.symm.trans hhc3
  refine ⟨hspan, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCut_properPadded P₁ (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hw0)
  · exact isCut_properPadded P₁ (by omega) (by omega) hp1
  · exact isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show p + (w + 1) - 1 = p + w by omega]; exact hhc1)
  · exact isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show M' * p + (w + 1) - 1 = M' * p + w by omega]; exact hhc3)
  · exact isCut_properPadded P₁ (by omega) (by omega) hMm


/-- **Caps A and B of the parent at `p`, from `H_D(1) = 1` alone.**  The head at `p` agrees off the
first row with the initial head; the turned initial head agrees with the adjoint of the head at
`p`. -/
theorem chart_source_caps_AB {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M') (hw : w < p)
    (hh1 : heightB χ.D 1 = 1) :
    InitialCap
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
          (w + 1)) ∧
      InitialCap
        (Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
          (w + 1))
        (adj (gram w (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
            (w + 1))) := by
  obtain ⟨hspan, cw, cp, cpw, caw, cb⟩ := chart_P1_cuts_nohh hχ hch hper hwid hM hM1 hw hh1
  have hL := Prof.isPaddedInverse_properPaddedInverse P₁
  have h0 := Prof.properPadded_zero_notMem P₁
  have hl := Prof.properPadded_last_notMem P₁
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hl
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hpw : p + (w + 1) + M' * p = Prof.span P₁ + 1 := by rw [hspan, hMp]; omega
  have hw₀ : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hwp : p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hwM : M' * p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have cw' : IsCut (Prof.properPaddedInverse P₁) (0 + (w + 1)) := by simpa using cw
  have hinc := chart_P1_incl hχ hch hper hwid
  have i1 := hinc p ⟨1, le_rfl, by omega, (one_mul p).symm⟩ hwp
  have i2 := hinc (M' * p) ⟨M', hM1, by omega, rfl⟩ hwM
  refine ⟨?_, ?_⟩
  · exact initialCap_of_incl hL h0 hL h0 hwp hw₀ hw₀ cp cpw cw' (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) i1.1 i1.2.1
  · have k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) (M' * p) :=
      Cell.isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - M' * p = p + (w + 1) by omega]; exact cpw)
    have k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (M' * p + (w + 1)) :=
      Cell.isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - (M' * p + (w + 1)) = p by omega]; exact cp)
    have k0 : IsCut (antiT (Prof.properPaddedInverse P₁)) (0 + (w + 1)) :=
      Cell.isCut_antiT_of _ (by
        rw [show Prof.span P₁ + 1 - (0 + (w + 1)) = (M' + 1) * p by omega]; exact cb)
    rw [← blk_antiT_adj_profile P₁ hpw cp cpw k1 k2]
    exact initialCap_of_incl hL' h0' hL' h0' hwM hw₀ hw₀ k1 k2 k0 (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) i2.2.2.1 i2.2.2.2

/-- **The cap of the source head at `p` against the initial head of the first cell, from `H_D(1) = 1` alone.** -/
theorem source_child_cap_start {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    {LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CS IS : Finset (Fin (s + 1))}
    (h : IsChildBoard St.O₁.mate 0 LS CS IS) (cS1 : IsCut LS (w + 1)) :
    InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
          (w + 1)) := by
  obtain ⟨hspan, cw, cp, cpw, caw, cb⟩ := chart_P1_cuts_nohh hχ hch hper hwid hM hM1 hw hh1
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := u) hu
  have hsp : Prof.span P₁ = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM] at this; exact this
  obtain ⟨i, hi, hi1, -⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by rw [hs, hwid]; ring) St.O₁ 1 le_rfl St.O₁.r_pos
  obtain ⟨-, hiM, -⟩ := source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := 0)
    St.O₁.r_pos hi
  have hwords := source_head_words hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hi
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hip : i * p + w < Prof.span P₁ := by
    have : (i + 1) * p ≤ M' * p := Nat.mul_le_mul_right p hiM
    have e : (i + 1) * p = i * p + p := by ring
    rw [hspan]; omega
  have hpos : 1 ≤ St.O₁.a 1 := by rw [hi]; exact Nat.mul_pos hi1 (by omega)
  obtain ⟨lowC, lowI⟩ := low_sel_of_words St.O₁ St.O₁.r_pos (by omega) hpos
    (by rw [hi]; exact hip) hwords h
  have hL := Prof.isPaddedInverse_properPaddedInverse P₁
  have h0 := Prof.properPadded_zero_notMem P₁
  have hY := h.1
  have h0Y : (0 : Fin (s + 1)) ∉ CS := (ischild_zero_last St.O₁.mate St.O₁.r_pos h).1
  have hinc := chart_P1_incl hχ ⟨u, hu⟩ hper hwid
  have hwp : p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hw₀ : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hw₂ : 0 + (w + 1) ≤ s + 1 := by omega
  have i1 := hinc p ⟨1, le_rfl, by omega, (one_mul p).symm⟩ hwp
  have cS : IsCut LS (0 + (w + 1)) := by simpa using cS1
  exact initialCap_of_incl hL h0 hY h0Y hwp hw₂ hw₀ cp cpw cS lowC lowI i1.1 i1.2.1


/-- **`SourceHeadSumsM` for the source of a proper legal chart and a Schur mate.** -/
theorem sourceHeadSumsM_of_chart_source {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hguard : St.O₁.a 1 = St.O₂.a 1 → heightB χ.D 1 = 1)
    (hnext : heightB χ.D (M' - 1) ≠ 1 → Prof.span P₁ - St.O₁.a St.O₁.r ≠ St.O₂.mate.e 0) :
    SourceHeadSumsM St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)) := by
  classical
  have hsw : p + w = s := hs.symm
  obtain ⟨hspF, -, hM2, hp2, hwp0⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨⟨cM, cMT⟩, ⟨cF1, cF1T⟩, -, -⟩ :=
    chart_source_end_cuts_of_lt hS hχ hch hper hwid hp2 hM1 hw hN
  have hspan2 : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hpM : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have cFR : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p) :=
    isCut_of_antiT _ (by omega) (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ + 1 - p) = p by
      omega])
  have hps : p ≤ s := by omega
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := hch.choose)
    hch.choose_spec
  have hWAall := Probes.windows_of_chart_source St hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw
    hps hN hLH (t := 1) le_rfl (by rw [hwid]; omega)
  have hWA : WindowsAgree p (compProfile (St.O₂.flags.comp 0 St.O₂.r_pos)).cells P₂.cells := by
    have := hWAall 1 St.O₂.r_pos
    simpa only [Setting.cellOf, St.O₂.r_pos, dite_true] using this
  have hchart := hch
  have hwp : w < p := hw
  have hpaired := chart_hpaired_free hS hχ hch hper hwid hM hM1 hw St hs
  have hr : 0 < St.O₂.r := St.O₂.r_pos
  have hps : p ≤ s := by omega
  have hwP : w ≤ Prof.span P₂ := by
    have := (posComp_b (St.O₂.flags.comp 0 hr)).1
    have h1 := (rows_lt_span P₂ (by simpa [profRows] using this)).le
    have := St.O₂.e_eq 0 hr
    omega
  have hcomp : IsPosComp (profRows P₂, profCols P₂) (St.O₂.a 1) (St.O₂.e 0) :=
    St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  have hbP : St.O₂.e 0 ≤ Prof.span P₂ := by
    have := (posComp_b hcomp).1
    exact (rows_lt_span P₂ (by simpa [profRows] using this)).le
  have hpP : p ≤ Prof.span P₂ := by omega
  have hbal : Bal (profRows P₂) (profCols P₂) p := Windows.bal_of_isCut_profile P₂ cF1
  have hH : heightB P₂.cells w = 1 := heightB_of_isCut P₂ (by omega) cM
  obtain ⟨hF, hL⟩ := mate_words_of_windowsAgree P₂ hcomp St.hp (by omega) hpP hWA
  obtain ⟨LY, CY, IY, hY, hCs, hIs⟩ :=
    child_board_sel St.O₂.mate St.hs hr St.hd (St.O₂.mate_occ_eq hr)
  have hch : IsChildBoard St.O₂.mate 0 LY CY IY := ⟨hY, hCs, hIs⟩
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate hr hch
  have hE : EndSelAgree (compProfile (St.O₂.flags.comp 0 hr)) P₂ (p - 1) :=
    endSelAgree_comp_of_words P₂ hcomp (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (fun k h1 h2 => hF k h1 (by omega)) (fun k h1 h2 => hL k h1 (by omega))
  have cY1 : IsCut LY (w + 1) :=
    childBoard_isCut_wp1_of_endSel St.O₂ hr hwp hps hpP hH hE hch
  have cY2 : IsCut LY p := childBoard_isCut_p_of_endSel St.O₂ hr (by omega) hps hpP hbal hE hch
  obtain ⟨hini, hgram, hini2, hterm, hterm2⟩ :=
    terminal_blocks_of_mate_words St.O₂ hr hsw hwp hpP hH hbal hF hL cM cMT hch
  have hWag := hWag_of_endSel St.O₂ hr hsw hwp hpP hH hbal hE cM cMT hch
  have hL₂ := Prof.isPaddedInverse_properPaddedInverse P₂
  have h0₂ := Prof.properPadded_zero_notMem P₂
  have hl₂ := Prof.properPadded_last_notMem P₂
  have hW0 := constantCoeff_boardW_ne_zero hL₂ h0₂ hl₂
  have dL : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ - w) :=
    isCut_of_antiT _ (by omega) (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ - w) = w + 1 by
      omega])
  have dT : IsCut (antiT (Prof.properPaddedInverse P₂)) (Prof.span P₂ - w) :=
    isCut_antiT_of _ (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ - w) = w + 1 by omega])
  obtain ⟨d2, d1⟩ := board_turn_blocks (a := Prof.span P₂ - w) (by omega) hL₂ h0₂ hl₂ cM cMT dL dT
  have hG := isUnit_det_gram (w := w) hW0
  have hGs := gram_symm (w := w) (K := LambdaField)
    (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
  have hpair : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        (Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x) := by
    intro x hx
    have h := hpaired x hx
    rw [adj_sub, d2, adj_adj hG hGs] at h
    rw [d2, d1]
    convert h using 2
    abel
  obtain ⟨E, hEA1, hET1, hEA2, hET2⟩ :=
    exists_endHeads_of_board (a := Prof.span P₂ - w) (by omega) hL₂ h0₂ hl₂ cM cMT dL dT hpair
  -- the source side
  have hs0 : 0 < s := by omega
  obtain ⟨LS, CS, IS, hY0, hC0, hI0⟩ := child_board_sel St.O₁.mate St.hs St.O₁.r_pos St.hd
    (St.O₁.mate_occ_eq St.O₁.r_pos)
  have hchS : IsChildBoard St.O₁.mate 0 LS CS IS := ⟨hY0, hC0, hI0⟩
  have hLS : ∀ (k : ℕ) (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), k < St.O₁.r → IsChildBoard St.O₁.mate k L C I → L = LS :=
    fun k L C I hk h => source_children_eq hχ hchart hper hwid hM hM1 hw St hs k 0 L LS C I CS IS
      hk St.O₁.r_pos h hchS
  obtain ⟨cS1, cS2⟩ := source_cell_cuts hχ hchart hper hwid hM hM1 hw St hs St.O₁.r_pos hchS
  have hχc := chi_child_eq St hs0 St.O₁.r_pos hr hchS hch
  obtain ⟨-, hlS⟩ := ischild_zero_last St.O₁.mate St.O₁.r_pos hchS
  have hgramS : ∀ i, i ≤ w → coeff i (boardW s LS jtSeries) =
      coeff i (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := fun i hi =>
    (cell_gram_common hY0 hY hlS hlY hχc i (by omega)).trans (hgram i hi)
  have hgramP : ∀ i, i ≤ w → coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁)
      jtSeries) = coeff i (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
    intro i hi
    have hcast := castBoard_padded P₂ hspan2
    obtain ⟨-, hlC⟩ := n17_cast_sel P₂ hspan2 hcast
    have := cell_gram_common (Prof.isPaddedInverse_properPaddedInverse P₁) hcast
      (Prof.properPadded_last_notMem P₁) hlC (chi_of_profile_pair P₁ P₂ hS hspan2) i (by omega)
    rw [this, boardW_castBoard_span]
  rw [← hET1, ← hET2]
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have hh1 := hguard hg
    obtain ⟨capA, capB⟩ := chart_source_caps_AB hχ hchart hper hwid hM hM1 hw hh1
    have capI := source_child_cap_start hχ hchart hper hwid hM hM1 hw hh1 St hs hchS cS1
    rw [gram_congr hgramP] at capB
    exact sourceHeadSums_first_of_caps St hsw hW0 E hspan2 (by omega) hEA1 hEA2 capA capB
      (fun LS' CS' IS' h' => by
        have := hLS 0 LS' CS' IS' St.O₁.r_pos h'; subst this; exact capI)
      (fun LS' CS' IS' h' => by
        have := hLS 0 LS' CS' IS' St.O₁.r_pos h'; subst this; exact ⟨cS1, cS2, hgramS⟩) hg
  · intro B₁ hpt hps' hB x hx
    rw [hET1, hET2, hterm, hterm2]
    exact sourceHeadSums_interior_of_equal_cells St hsw hch hLS cS1 cS2 cY1 cY2 hχc B₁ hpt hps' hB
      x hx
  · intro B₁ hpt hps' hBL hB hext x hx
    by_cases hh : heightB χ.D (M' - 1) = 1
    · obtain ⟨hspanP, -, ca, caw, -⟩ := chart_P1_end_cuts hχ hchart hper hwid hM hM1 hw hh
      have capEnd := source_child_cap_end hχ hchart hper hwid hM hM1 hw hh St hs hchS cS1
      have hMp : (M' + 1) * p = M' * p + p := by ring
      have k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p :=
        Cell.isCut_antiT_of _ (by
          rw [show Prof.span P₁ + 1 - p = M' * p + (w + 1) by omega]; exact caw)
      have k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)) :=
        Cell.isCut_antiT_of _ (by
          rw [show Prof.span P₁ + 1 - (p + (w + 1)) = M' * p by omega]; exact ca)
      have hmwa : M' * p + (w + 1) + p = Prof.span P₁ + 1 := by rw [hspanP]; ring
      rw [hET1, hET2, hterm, hterm2]
      exact sourceHeadSums_last_of_cap St hsw hch hLS cS1 cS2 cY1 cY2 hχc hgram hmwa ca caw k1 k2
        hgramP capEnd B₁ hpt hps' hBL hB x hx
    · exact absurd hext (hnext hh)

end SkewRestorationClock.Cell
