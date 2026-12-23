/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeadSumsAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceCellCapsChart
import SkewRestorationClock.Cell.SourceHeadSumsChart
import SkewRestorationClock.Cell.FreeFirstSetting
import SkewRestorationClock.Cell.FreeFirstChart
import SkewRestorationClock.Cell.TwoStartsKBoard
import SkewRestorationClock.Cell.TwoStartsKEnd

/-!
# `SourceHeadSums` for a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

* `chi_child_eq`: the terminal values of any two cell boards of occurrences of the same prime `f`
  agree (`chi_value_window`: `s / ∂_s s` does not see the sign of the Schur function).
* `sourceHeadSums_of_chart_source`: the three shapes of `SourceHeadSums` for the source of a proper
  legal chart and a Schur mate, with no input beyond the heights `H_D(1) = H_D(M' - 1) = 1` and the
  `Setting`: the cells of the source are equal (`source_children_eq`), the parent caps are
  `lem:include` at the internal windows (`chart_source_caps`, `source_child_caps`), the terminal sum
  is common (`cell_terminal_sum_common`) and the first shape uses the paired end equality of the
  mate (`chart_hpaired`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial

private theorem ratio_unit (ε ε' : ℤˣ) (f : Lambda) (i : ℕ+) :
    algebraMap Lambda LambdaField (((ε : ℤ) : Lambda) * f) /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv i (((ε : ℤ) : Lambda) * f)) =
      algebraMap Lambda LambdaField (((ε' : ℤ) : Lambda) * f) /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv i (((ε' : ℤ) : Lambda) * f)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp [map_neg, neg_div_neg_eq]

/-- **The terminal values of two cell boards of occurrences of the same prime agree.** -/
theorem chi_child_eq {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (St : Setting p w s f P₁ P₂) (hs0 : 0 < s) {kS kY : ℕ} (hkS : kS < St.O₁.r)
    (hkY : kY < St.O₂.r)
    {LS LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CS IS CY IY : Finset (Fin (s + 1))}
    (hS : IsChildBoard St.O₁.mate kS LS CS IS) (hY : IsChildBoard St.O₂.mate kY LY CY IY) :
    coeff s (valueV s LS jtSeries) = coeff s (valueV s LY jtSeries) := by
  obtain ⟨hsS, hLS⟩ := childBoard_eq_cell St.O₁ hkS hS
  obtain ⟨hsY, hLY⟩ := childBoard_eq_cell St.O₂ hkY hY
  obtain ⟨ε₁, h₁⟩ := compProfile_schur_occ St.O₁ hkS
  obtain ⟨ε₂, h₂⟩ := compProfile_schur_occ St.O₂ hkY
  rw [hLS, hLY, chi_value_window _ hsS hs0, chi_value_window _ hsY hs0, h₁, h₂]
  exact ratio_unit ε₁ ε₂ f _

/-- **`SourceHeadSums` for the source of a proper legal chart and a Schur mate.** -/
theorem sourceHeadSums_of_chart_source {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w) :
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
  obtain ⟨⟨cM, cMT⟩, cF1, cF1T, cF2⟩ := chart_mate_cuts hS hχ hch hper hwid hM hM1 hw hh1 hh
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
  have hpaired := chart_hpaired hS hχ hch hper hwid hM hM1 hw hh1 hh St hs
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
  obtain ⟨hspanP, -, cp, cpw, ca, caw, -⟩ := chart_P1_cuts hχ hchart hper hwid hM hM1 hw hh1 hh
  have hgramP : ∀ i, i ≤ w → coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁)
      jtSeries) = coeff i (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
    intro i hi
    have hcast := castBoard_padded P₂ hspan2
    obtain ⟨-, hlC⟩ := n17_cast_sel P₂ hspan2 hcast
    have := cell_gram_common (Prof.isPaddedInverse_properPaddedInverse P₁) hcast
      (Prof.properPadded_last_notMem P₁) hlC (chi_of_profile_pair P₁ P₂ hS hspan2) i (by omega)
    rw [this, boardW_castBoard_span]
  obtain ⟨capA, capB, -⟩ := chart_source_caps hχ hchart hper hwid hM hM1 hw hh1 hh
  obtain ⟨capI, capEnd⟩ := source_child_caps hχ hchart hper hwid hM hM1 hw hh1 hh St hs hchS cS1
  rw [gram_congr hgramP] at capB
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p :=
    Cell.isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - p = M' * p + (w + 1) by omega]; exact caw)
  have k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)) :=
    Cell.isCut_antiT_of _ (by
      rw [show Prof.span P₁ + 1 - (p + (w + 1)) = M' * p by omega]; exact ca)
  have hmwa : M' * p + (w + 1) + p = Prof.span P₁ + 1 := by rw [hspanP]; ring
  rw [← hET1, ← hET2]
  refine ⟨?_, ?_, ?_⟩
  · exact sourceHeadSums_first_of_caps St hsw hW0 E hspan2 (by omega) hEA1 hEA2 capA capB
      (fun LS' CS' IS' h' => by
        have := hLS 0 LS' CS' IS' St.O₁.r_pos h'; subst this; exact capI)
      (fun LS' CS' IS' h' => by
        have := hLS 0 LS' CS' IS' St.O₁.r_pos h'; subst this; exact ⟨cS1, cS2, hgramS⟩)
  · intro B₁ hpt hps' hB x hx
    rw [hET1, hET2, hterm, hterm2]
    exact sourceHeadSums_interior_of_equal_cells St hsw hch hLS cS1 cS2 cY1 cY2 hχc B₁ hpt hps' hB
      x hx
  · intro B₁ hpt hps' hBL hB x hx
    rw [hET1, hET2, hterm, hterm2]
    exact sourceHeadSums_last_of_cap St hsw hch hLS cS1 cS2 cY1 cY2 hχc hgram hmwa ca caw k1 k2
      hgramP capEnd B₁ hpt hps' hBL hB x hx

end SkewRestorationClock.Cell
