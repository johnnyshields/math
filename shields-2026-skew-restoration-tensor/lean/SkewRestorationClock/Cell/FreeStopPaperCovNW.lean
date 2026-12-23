/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopPaperCovNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.FreeStopPaperCov
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.FreeStopPaperCovFirst

/-!
# `lem:free-stop` at a start with the free heads given by `FreeHeadCuts`

`lem_free_stop_paper_cov_first`: `lem_free_stop_paper_cells` with the heights of the outer replaced by the
two cuts of the free heads (`FreeHeadCuts` of the mate board for an abstract cover `cov`) and the
freeness of the heads before the stop and of the heads `0`, `M` (`lem:cell-blocks`: "Free heads have
their two actual cuts").

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows PowerSeries Matrix

/-- **`lem:free-stop` at a chart source, stop at a start, with the signature as the hypothesis.** -/
theorem lem_free_stop_paper_cov_nw {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    {cov : ℕ → Prop} (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M cov)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ cov i ∧ ¬ cov (M - i)) (f0 : ¬ cov 0) (fM : ¬ cov M)
    (hsp : Prof.span P₁ = M * p + w) (hb : b + w = Prof.span P₁)
    (hp : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1)))
        *ᵥ x))
    (hlo : ∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d)
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hfreeP : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b (w + 1) *ᵥ
          x)
    (hreadP : IsCut (castBoard P₂ hspan) (k * p + (w + 1)) ∨
      CellStartY p w (k * p) (castBoard P₂ hspan))
    (hreadT : IsCut (antiT (castBoard P₂ hspan)) (k * p + (w + 1)) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)))
    (hstart : CellStartY p w (k * p) (castBoard P₂ hspan) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan))) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  classical
  obtain ⟨hspF, -, hM2', hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  subst hwid hM
  set w : ℕ := χ.ω.width with hwdef
  set M : ℕ := span χ.D with hMdef
  have hD : ∀ j, 1 ≤ j → j < k → ∃ D : EnterBoardData (Prof.span P₁) w (j * p),
      D.LF = Prof.properPaddedInverse P₁ ∧ D.LH = castBoard P₂ hspan := fun j h1 h2 =>
    enterBoardData_of_chart_at (F := P₁.cells) ⟨hχ, hper⟩ hch P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS hspan hfc h1 (by omega) f0
      (hfree j h1 h2).1 (hfree j h1 h2).2 fM
  choose Dj hDF hDH using hD
  have hDF1 := hDF 1 le_rfl hk2
  have hDH1 := hDH 1 le_rfl hk2
  have hbM : b = M * p := by omega
  have cb : IsCut (castBoard P₂ hspan) b := by
    rw [hbM]; exact (hfc M le_rfl fM).1
  -- the first-row signature facts
  have hsig : ∀ j (h1 : 1 ≤ j) (h2 : j < k), FirstRowSigAt (castBoard P₂ hspan) w (j * p) d
      (by have := (hlo j h1 h2).2.1; omega) := fun j h1 h2 => by
    have hl := hlo j h1 h2
    rw [← hDF j h1 h2] at hl
    have := firstRowSigAt_of_largestOnce (Dj j h1 h2) hl
    rw [hDH j h1 h2] at this
    exact this
  have hrz : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0 := fun j h1 h2 i hi => by
    rw [Matrix.sub_apply, (hsig j h1 h2).1 i hi, sub_self]
  have hrd : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨d, by omega⟩ ≠ 0 := by
    have := (hsig 1 le_rfl (by omega)).2
    rw [Matrix.sub_apply]
    exact sub_ne_zero.mpr (by simpa using this)
  -- the initial heads
  -- the corners
  obtain ⟨CH, IH, hHp, h0H, hlH⟩ := Compensation.isPaddedInverse_cast P₂ (Prof.span P₁) hspan
  have hTP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) 0
      (Fin.last w) = 0 := terminal_corner_zero hHp hlH hb
  have hTM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b
      (w + 1) 0 (Fin.last w) = 0 := terminal_corner_zero_turn hHp h0H hb
  -- the stop at the start
  have hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p)
        (k * p) (w + 1)) = 0 := by
    have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
    have hH1 := (Dj 1 le_rfl hk2).hH
    have h0H1 := (Dj 1 le_rfl hk2).h0H
    have hz : ∀ j, Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1) 0 j = 0 := fun j => by
      have := proj_blk_first_row_zero hH1 h0H1 hw0 (Dj 1 le_rfl hk2).cH0 j
      rw [hDH1] at this; exact this
    rcases hstart with hP | hT
    · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1, -⟩ := hP
      exact stop_of_start_plain R hg hcA
        (by have := (Dj 1 le_rfl hk2).cH0; rw [hDH1] at this; exact this) hC hI hs1 hz
    · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1, -⟩ := hT
      obtain ⟨sP, sM⟩ := chart_source_rows_initial ⟨hχ, hper⟩ hch P₁ 0
        (SkewGluing.translate_zero).symm (j := k) (by omega) hkM
      have hF1 := (Dj 1 le_rfl hk2).hF
      have h0F1 := (Dj 1 le_rfl hk2).h0F
      have hlF1 := (Dj 1 le_rfl hk2).hlastF
      have hlH1 := (Dj 1 le_rfl hk2).hlastH
      have hχ1 := (Dj 1 le_rfl hk2).hχ
      obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH1 h0H1 hlH1
      have hzT : ∀ j, Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries)
          0 0 (w + 1) 0 j = 0 := fun j => by
        have := proj_blk_first_row_zero hH' h0H' hw0 (Dj 1 le_rfl hk2).cK0 j
        rw [hDH1] at this; exact this
      rw [hDF1] at hF1
      rw [hDH1] at hH1
      rw [hDF1, hDH1] at hχ1
      exact stop_of_start_turned_nw hF1 hH1 h0F1 h0H1 hlF1 hlH1 hχ1 sP sM R hg hcA
        (by have := (Dj 1 le_rfl hk2).cK0; rw [hDH1] at this; exact this) hC hI hs1 hz hzT
  -- the rows beyond the windows and the head data at the stopping window
  obtain ⟨rF, rG⟩ := chart_source_noLaterRows ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm (j := k) hkM
  have hrowH : NoLaterRows (Prof.span P₁) w (k * p) (castBoard P₂ hspan) := by
    rcases hreadP with h | h
    · exact noLaterRows_of_cut h
    · exact noLaterRows_of_cellStartY h
  have hrowK : NoLaterRows (Prof.span P₁) w (k * p) (antiT (castBoard P₂ hspan)) := by
    rcases hreadT with h | h
    · exact noLaterRows_of_cut h
    · exact noLaterRows_of_cellStartY h
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  obtain ⟨sP, sM⟩ := chart_source_rows_initial ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm (j := k) (by omega) hkM
  have hF1 := (Dj 1 le_rfl hk2).hF
  have hH1 := (Dj 1 le_rfl hk2).hH
  have hχ1 := (Dj 1 le_rfl hk2).hχ
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH1 (Dj 1 le_rfl hk2).h0H (Dj 1 le_rfl hk2).hlastH
  have hz : ∀ j, Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
      (w + 1) 0 j = 0 := fun j => by
    have := proj_blk_first_row_zero hH1 (Dj 1 le_rfl hk2).h0H hw0 (Dj 1 le_rfl hk2).cH0 j
    rw [hDH1] at this; exact this
  have hzT : ∀ j, Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries)
      0 0 (w + 1) 0 j = 0 := fun j => by
    have := proj_blk_first_row_zero hH' h0H' hw0 (Dj 1 le_rfl hk2).cK0 j
    rw [hDH1] at this; exact this
  rw [hDF1] at hF1
  rw [hDH1] at hH1
  rw [hDF1, hDH1] at hχ1
  have hzF : ∀ j, Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0
      (w + 1) 0 j = 0 := fun j => by
    have := proj_blk_first_row_zero (Dj 1 le_rfl hk2).hF (Dj 1 le_rfl hk2).h0F hw0
      (Dj 1 le_rfl hk2).cF0 j
    rw [hDF1] at this; exact this
  have hzFT : ∀ j, Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries)
      0 0 (w + 1) 0 j = 0 := fun j => by
    obtain ⟨hF', h0F', -⟩ := board_antiT (Dj 1 le_rfl hk2).hF (Dj 1 le_rfl hk2).h0F
      (Dj 1 le_rfl hk2).hlastF
    have := proj_blk_first_row_zero hF' h0F' hw0 (Dj 1 le_rfl hk2).cG0 j
    rw [hDF1] at this; exact this
  obtain ⟨hsrcK, hmK⟩ := hsrc_hm_at_window_nw hF1 hH1 (Dj 1 le_rfl hk2).h0F (Dj 1 le_rfl hk2).h0H
    (Dj 1 le_rfl hk2).hlastF (Dj 1 le_rfl hk2).hlastH hχ1 hz hzT hzF hzFT
    sP sM
  exact lem_free_stop_chart_start_ref hS hχ hch hper rfl rfl hspan hfc hcd hc hk2 hp1 hkM hfree f0 fM
    hsp hb cb hp hrz hrd hfreeP hfreeM (hnsP.trans hTP.symm)
    (hnsM.trans hTM.symm) rF rG hrowH hrowK hsrcK hmK hstop


end SkewRestorationClock.Cell
