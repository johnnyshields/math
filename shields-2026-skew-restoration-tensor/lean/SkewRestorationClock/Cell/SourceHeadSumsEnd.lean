/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeadSumsEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadSumsAssembly
import SkewRestorationClock.Cell.FreeFirstBorderData

/-!
# `SourceHeadSums` for a chart source with the height `H_D(1) = 1` only where the first openings agree

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).  The first shape of `SourceHeadSums` concerns the first source
border and is guarded by `O₁.a 1 = O₂.a 1`; its caps at the head `p` of the source use the cut of the
source board at `p + w + 1`, i.e. `H_D(1) = 1`.  The interior shape uses the cells alone and the last
shape the end cut `M' p` (`H_D(M' - 1) = 1`).

* `chart_P1_end_cuts`: the cuts of the source board at `w + 1`, `M' p`, `M' p + w + 1`,
  `(M' + 1) p`, from `H_D(M' - 1) = 1` alone.
* `source_child_cap_end`: the cap of the head of the source at `M' p` against the initial head of
  the first cell.
* `sourceHeadSums_of_chart_source_weak`: all three shapes from `H_D(M' - 1) = 1` and
  `H_D(1) = 1` when the first openings of the source and of the mate agree.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix
  PowerSeries MvPolynomial

/-- **The end cuts of the board of a chart source**, from `H_D(M' - 1) = 1`. -/
theorem chart_P1_end_cuts {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M') (hw : w < p)
    (hh : heightB χ.D (M' - 1) = 1) :
    Prof.span P₁ = (M' + 1) * p + w ∧ IsCut (Prof.properPaddedInverse P₁) (w + 1) ∧
      IsCut (Prof.properPaddedInverse P₁) (M' * p) ∧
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
  have a2 := hfacts (M' - 1) (by omega)
  have a3 := hfacts M' (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D M' = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM, Nat.add_sub_cancel] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hM'p : 1 ≤ M' * p := Nat.mul_pos (by omega) (by omega)
  have hw0 : heightB P₁.cells w = 1 := by
    have := a0.1.symm.trans z1; simpa using this
  have hhc2 : heightB P₁.cells (M' * p - 1) = 1 := by
    have h1 := a2.2.1.symm.trans (a2.1.symm.trans hh)
    rwa [show (M' - 1 + 1) * p - 1 = M' * p - 1 by rw [Nat.sub_add_cancel hM1]] at h1
  have hhc3 : heightB P₁.cells (M' * p + w) = 1 := a3.1.symm.trans z2
  have hMm : heightB P₁.cells ((M' + 1) * p - 1) = 1 := a3.2.1.symm.trans hhc3
  refine ⟨hspan, ?_, ?_, ?_, ?_⟩
  · exact isCut_properPadded P₁ (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hw0)
  · exact isCut_properPadded P₁ hM'p (by omega) hhc2
  · exact isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show M' * p + (w + 1) - 1 = M' * p + w by omega]; exact hhc3)
  · exact isCut_properPadded P₁ (by omega) (by omega) hMm

/-- **The cap of the source head at `M' p` against the initial head of the first cell.** -/
theorem source_child_cap_end {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    {LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CS IS : Finset (Fin (s + 1))}
    (h : IsChildBoard St.O₁.mate 0 LS CS IS) (cS1 : IsCut LS (w + 1)) :
      InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) (M' * p)
          (M' * p) (w + 1)) := by
  obtain ⟨hspan, cw, ca, caw, cb⟩ := chart_P1_end_cuts hχ hch hper hwid hM hM1 hw hh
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
  have hMp1 : M' * p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hwp : p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hw₀ : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hw₂ : 0 + (w + 1) ≤ s + 1 := by omega
  have i1 := hinc p ⟨1, le_rfl, by omega, (one_mul p).symm⟩ hwp
  have i2 := hinc (M' * p) ⟨M', hM1, by omega, rfl⟩ hMp1
  have cS : IsCut LS (0 + (w + 1)) := by simpa using cS1
  exact initialCap_of_incl hL h0 hY h0Y hMp1 hw₂ hw₀ ca caw cS lowC lowI i2.1 i2.2.1

/-- **`SourceHeadSums` for the source of a proper legal chart and a Schur mate.** -/
theorem sourceHeadSums_of_chart_source_weak {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hguard : St.O₁.a 1 = St.O₂.a 1 → heightB χ.D 1 = 1) :
    SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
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
  obtain ⟨hspanP, -, ca, caw, -⟩ := chart_P1_end_cuts hχ hchart hper hwid hM hM1 hw hh
  have hgramP : ∀ i, i ≤ w → coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁)
      jtSeries) = coeff i (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
    intro i hi
    have hcast := castBoard_padded P₂ hspan2
    obtain ⟨-, hlC⟩ := n17_cast_sel P₂ hspan2 hcast
    have := cell_gram_common (Prof.isPaddedInverse_properPaddedInverse P₁) hcast
      (Prof.properPadded_last_notMem P₁) hlC (chi_of_profile_pair P₁ P₂ hS hspan2) i (by omega)
    rw [this, boardW_castBoard_span]
  have capEnd := source_child_cap_end hχ hchart hper hwid hM hM1 hw hh St hs hchS cS1
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p :=
    Cell.isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - p = M' * p + (w + 1) by omega]; exact caw)
  have k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)) :=
    Cell.isCut_antiT_of _ (by
      rw [show Prof.span P₁ + 1 - (p + (w + 1)) = M' * p by omega]; exact ca)
  have hmwa : M' * p + (w + 1) + p = Prof.span P₁ + 1 := by rw [hspanP]; ring
  rw [← hET1, ← hET2]
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have hh1 := hguard hg
    obtain ⟨capA, capB, -⟩ := chart_source_caps hχ hchart hper hwid hM hM1 hw hh1 hh
    obtain ⟨capI, -⟩ := source_child_caps hχ hchart hper hwid hM hM1 hw hh1 hh St hs hchS cS1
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
  · intro B₁ hpt hps' hBL hB x hx
    rw [hET1, hET2, hterm, hterm2]
    exact sourceHeadSums_last_of_cap St hsw hch hLS cS1 cS2 cY1 cY2 hχc hgram hmwa ca caw k1 k2
      hgramP capEnd B₁ hpt hps' hBL hB x hx

end SkewRestorationClock.Cell
