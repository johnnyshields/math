/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstBorderData.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstChartPaired
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Cell.FreeStopFreeFirst

/-!
# `eq:free-first` at a chart source from the border data and the end cut of the free head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "In any read with first internal head free,
`B_1^σ|_{R_0} = T_σ|_{R_0}`."

* `chart_hpaired_free`: the paired end equality of the mate board for a chart source uses only the
  cuts of the mate at `w + 1` and `p` (`chart_source_end_cuts_of_lt`), not the heights
  `H_D(1) = H_D(M' - 1) = 1`.
* `freeFirst_of_border_data`: `eq:free-first` on the mate's board for a free first head, with the
  end cut `p + w + 1` of the head and `SourceHeadSums` (the head-sum identities of the source
  borders) as the only inputs; no height condition on the outer.  It is the plus read of the
  one-start case (`hFreeP`); `freeFirst_of_border_data_turn` is the same for the half-turn.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The paired end equality of the mate board for a chart source, from the end cuts alone** (no height condition on the outer). -/
theorem chart_hpaired_free {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)) -
        adj (gram w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
          (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have hspan2 : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  obtain ⟨⟨cM, cMT⟩, ⟨cF1, -⟩, -, -⟩ :=
    chart_source_end_cuts_of_lt hS hχ hch hper hwid hp2 hM1 hw hN
  have hps : p ≤ s := by omega
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := hch.choose)
    hch.choose_spec
  have hWAall := Probes.windows_of_chart_source St hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw
    hps hN hLH (t := 1) le_rfl (by rw [hwid]; omega)
  have hr : 0 < St.O₂.r := St.O₂.r_pos
  have hWA : WindowsAgree p (compProfile (St.O₂.flags.comp 0 hr)).cells P₂.cells := by
    have := hWAall 1 hr
    simpa only [Setting.cellOf, hr, dite_true] using this
  have hcomp : IsPosComp (profRows P₂, profCols P₂) (St.O₂.a 1) (St.O₂.e 0) :=
    St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  have hbP : St.O₂.e 0 ≤ Prof.span P₂ := by
    have := (posComp_b hcomp).1
    exact (rows_lt_span P₂ (by simpa [profRows] using this)).le
  have hpP : p ≤ Prof.span P₂ := by omega
  have hwP : w ≤ Prof.span P₂ := by omega
  have hbal : Bal (profRows P₂) (profCols P₂) p := Windows.bal_of_isCut_profile P₂ cF1
  have hH : heightB P₂.cells w = 1 := heightB_of_isCut P₂ (by omega) cM
  obtain ⟨hF, hL⟩ := mate_words_of_windowsAgree P₂ hcomp (by omega) (by omega) hpP hWA
  obtain ⟨LY, CY, IY, hY, hCs, hIs⟩ :=
    child_board_sel St.O₂.mate St.hs hr St.hd (St.O₂.mate_occ_eq hr)
  have hchY : IsChildBoard St.O₂.mate 0 LY CY IY := ⟨hY, hCs, hIs⟩
  have hE : EndSelAgree (compProfile (St.O₂.flags.comp 0 hr)) P₂ (p - 1) :=
    endSelAgree_comp_of_words P₂ hcomp (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (fun k h1 h2 => hF k h1 (by omega)) (fun k h1 h2 => hL k h1 (by omega))
  have cY1 : IsCut LY (w + 1) :=
    childBoard_isCut_wp1_of_endSel St.O₂ hr hw (by omega) hpP hH hE hchY
  have cY2 : IsCut LY p := childBoard_isCut_p_of_endSel St.O₂ hr (by omega) (by omega) hpP hbal hE hchY
  obtain ⟨hini, -, -, hterm, -⟩ :=
    terminal_blocks_of_mate_words St.O₂ hr hs.symm hw hpP hH hbal hF hL cM cMT hchY
  have hWag := hWag_of_endSel St.O₂ hr hs.symm hw hpP hH hbal hE cM cMT hchY
  -- the cell profile `K` and its board
  have hspK : Prof.span (compProfile (St.O₂.flags.comp 0 hr)) = s := by
    rw [span_compProfile]
    show St.O₂.e 0 - St.O₂.a 1 = s
    omega
  obtain ⟨hs', hLY⟩ := childBoard_eq_cell St.O₂ hr hchY
  have c1K : IsCut (Prof.properPaddedInverse (compProfile (St.O₂.flags.comp 0 hr))) (w + 1) := by
    have := cY1
    rw [hLY] at this
    exact (Cell.isCut_cast hs' _ _).1 this
  have c2K : IsCut (Prof.properPaddedInverse (compProfile (St.O₂.flags.comp 0 hr))) p := by
    have := cY2
    rw [hLY] at this
    exact (Cell.isCut_cast hs' _ _).1 this
  obtain ⟨CH, IH, hH', h0H, hlastH⟩ := isPaddedInverse_cast P₂ (Prof.span P₁) hspan2
  have cM' : IsCut (hspan2 ▸ Prof.properPaddedInverse P₂ :
      Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField) (w + 1) :=
    (Cell.isCut_cast hspan2 _ _).2 cM
  have cMT' : IsCut (antiT (hspan2 ▸ Prof.properPaddedInverse P₂ :
      Matrix (Fin (Prof.span P₁ + 1)) (Fin (Prof.span P₁ + 1)) LambdaField)) (w + 1) := by
    rw [Strip.antiT_cast hspan2 (Prof.properPaddedInverse P₂)]
    exact (Cell.isCut_cast hspan2 _ _).2 cMT
  have hbm : (M' + 1) * p + w = Prof.span P₂ := by omega
  obtain ⟨hiniW, htermW⟩ := hini_hterm_of_windowsAgree P₂ (compProfile (St.O₂.flags.comp 0 hr)) hw
    (by have := Nat.mul_le_mul_right p (show 1 ≤ M' + 1 by omega); omega) hbm
    (by rw [hspK]; omega) hWA
  have hWsrc : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) =
        coeff i (boardW (Prof.span (compProfile (St.O₂.flags.comp 0 hr)))
          (Prof.properPaddedInverse (compProfile (St.O₂.flags.comp 0 hr))) jtSeries) := by
    obtain ⟨hm', hWc⟩ := Domino.hW_of_schur_eq P₁ P₂ hS
    intro i hi
    have h1 : coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) =
        coeff i (boardW (Prof.span P₁) (castBoard P₂ hm') jtSeries) := hWc i (by omega)
    exact h1.trans ((congrArg (coeff i) (boardW_castBoard P₂ hm')).trans (hWag i hi).symm)
  have hK := paired_cell_of_chart_source (F := P₁.cells) ⟨hχ, hper⟩ hch hwid P₁ (Nat.succ_pos r) 0
    SkewGluing.translate_zero.symm P₂ (compProfile (St.O₂.flags.comp 0 hr)) hspan2 hS
    (by rw [hspK]; omega) hH' h0H hlastH c1K c2K cM' cMT' hiniW (by rw [hM]; exact htermW) hWsrc
  have hA : Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
      (w + 1) = headA (Prof.span (compProfile (St.O₂.flags.comp 0 hr))) w
        (Prof.properPaddedInverse (compProfile (St.O₂.flags.comp 0 hr))) jtSeries := by
    rw [hini, hLY]; exact Strip.blk_projOp_cast hs' _ 0 w
  have hT : Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) = headT
        (Prof.span (compProfile (St.O₂.flags.comp 0 hr))) w p
        (Prof.properPaddedInverse (compProfile (St.O₂.flags.comp 0 hr))) jtSeries := by
    rw [hterm, hLY]; exact Strip.blk_projOp_cast hs' _ p w
  have hg := gram_congr (fun n hn => hWag n hn)
  have hρ := rhoRow_congr (fun i hi => hWag i hi)
  intro x hx
  rw [← hρ] at hx
  have := hK x hx
  rw [hA, hT, ← hg]
  exact this


/-- **`eq:free-first` on the mate's board for a free first head, from the border data.**  The inputs
beyond the chart and the `Setting` are the end cut `cF2` of the free head and `SourceHeadSums`. -/
theorem freeFirst_of_border_data {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (cF2 : IsCut (Prof.properPaddedInverse P₂) (p + (w + 1)))
    (hsrcSums : SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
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
  have hmatch := St.matchingC
  have hr := St.O₂.r_pos
  have hcomp := St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  obtain ⟨q, hq⟩ : ∃ q, St.O₂.a 1 = q * p := by
    obtain ⟨q, hq'⟩ := Int.natCast_dvd_natCast.mp (hmatch.2.2 1 hr)
    exact ⟨q, by rw [hq', mul_comm]⟩
  have hlc : LargeComp P₂ p w q 1 := by
    refine ⟨St.O₂.a 1, St.O₂.e 0, hcomp, by omega, hq, ?_⟩
    rw [he]; nlinarith
  have hq2 := largeComp_opening_ge_two rfl hfree hlc
  have hsa : s < St.O₂.a 1 := by rw [hq]; nlinarith
  exact freeFirst_of_setting St hs.symm hw hsa hWA cM cMT cF1 cFR cF2
    (chart_hpaired_free hS hχ hch hper hwid hM hM1 hw St hs) hsrcSums

/-- **The minus read: `eq:free-first` on the half-turn**, the plus read of the half-turned profiles
with the half-turned chart. -/
theorem freeFirst_of_border_data_turn {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (cF2 : IsCut (Prof.properPaddedInverse P₂.rotate) (p + (w + 1)))
    (hsrcSums : SourceHeadSums St
      (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
      (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂.rotate)
          (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
        jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  exact freeFirst_of_border_data (χ := χ.rotate) (M' := M')
    (by rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS) hχ.rotate hch' hper
    ((MarkedInner.width_rotate χ.ω).trans hwid) hspD hM1 hw St hs hfree cF2 hsrcSums

/-- **The minus read on the board `antiT (properPaddedInverse P₂)`**, at the windows `p` and
`span P₂ - w`: the form of `hFreeT` of `prop_admission_cell_free`.  The end cut of the free head of
the half-turn is the cut of the board of the mate at `span P₂ + 1 - (p + w + 1)`. -/
theorem freeFirst_of_border_data_antiT {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (cF2 : IsCut (antiT (Prof.properPaddedInverse P₂)) (p + (w + 1)))
    (hsrcSums : SourceHeadSums St
      (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
      (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂.rotate)
          (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  have hrot : ∀ a, Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
      jtSeries) a a (w + 1) = Operators.blk (projOp (Prof.span P₂)
        (antiT (Prof.properPaddedInverse P₂)) jtSeries) a a (w + 1) := by
    intro a
    have h := Strip.blk_projOp_cast (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate) a w
    rw [Operators.properPaddedInverse_rotate P₂] at h
    exact h.symm
  have hW2 : boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries =
      boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries := by
    rw [← boardW_cast_eq (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate),
      Operators.properPaddedInverse_rotate P₂, boardW_antiT_board]
  have hcR : IsCut (Prof.properPaddedInverse P₂.rotate) (p + (w + 1)) := by
    have h := Operators.properPaddedInverse_rotate P₂
    have e := Domino.span_rotate_eq P₂
    rw [← h] at cF2
    exact (Cell.isCut_cast e _ _).1 cF2
  intro x hx
  rw [← hW2] at hx
  have := freeFirst_of_border_data_turn hS hχ hch hper hwid hM hM1 hw St hs hfree hcR hsrcSums x hx
  rw [hrot, hrot, Domino.span_rotate_eq P₂] at this
  exact this

end SkewRestorationClock.Cell
