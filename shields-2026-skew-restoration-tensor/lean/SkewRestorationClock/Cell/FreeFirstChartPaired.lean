/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstChartPaired.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstChart
import SkewRestorationClock.Cell.PairedChartSource
import SkewRestorationClock.Cell.FreeStopAdmitInst

/-!
# The paired end equality of the mate for a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»: "They
agree with the corresponding proper heads of `K` by the two windows. [...] Apply the paired end
equalities to obtain `π(Δ_+ + Δ_-)|_{R_0} = 0`."

`chart_hpaired`: for a proper legal chart source and a `Setting` of a cell prime of the mate, the
paired end equality of the mate board (the hypothesis `hpaired` of `freeFirst_of_setting`) is
`paired_cell_of_chart_source` for the cell profile of the first occurrence, transported to the
mate's blocks by the windows of `lem:windows` (`terminal_blocks_of_mate_words`).  The series `W` of
the source, of the mate and of the cell agree through degree `w` (`hW_of_schur_eq`,
`hWag_of_endSel`).

`freeFirst_chart_source_paired`, `freeFirst_chart_source_turn_paired`: `freeFirst_chart_source` and
`freeFirst_chart_source_turn` without the hypothesis `hpaired`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The paired end equality of the mate board for a chart source.** -/
theorem chart_hpaired {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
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
  obtain ⟨⟨cM, cMT⟩, cF1, -, -⟩ := chart_mate_cuts hS hχ hch hper hwid hM hM1 hw hh1 hh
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

/-- **`eq:free-first` at a chart source, the plus read, without the paired-equality hypothesis.** -/
theorem freeFirst_chart_source_paired {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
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
  exact freeFirst_chart_source hS hχ hch hper hwid hM hM1 hw hh1 hh St hs hfree
    (chart_hpaired hS hχ hch hper hwid hM hM1 hw hh1 hh St hs) hsrcSums

/-- **The same, the minus read.** -/
theorem freeFirst_chart_source_turn_paired {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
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
  have hD : IsConnectedSkew χ.D := hχ.1
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  refine freeFirst_chart_source_paired (χ := χ.rotate) (M' := M') (by rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS)
    hχ.rotate hch' hper ((MarkedInner.width_rotate χ.ω).trans hwid) hspD hM1 hw ?_ ?_ St hs hfree
    hsrcSums
  · show heightB (SkewGluing.rotate χ.D) 1 = 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - 1 = M' - 1 by omega]
    exact hh
  · show heightB (SkewGluing.rotate χ.D) (M' - 1) = 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - (M' - 1) = 1 by omega]
    exact hh1


end SkewRestorationClock.Cell
