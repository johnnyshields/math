/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitSpanCov.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.UniqUnitRunCov

/-!
# `lem:free-stop` at an arbitrary stop with the signature as board facts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`):
`lem_free_stop_paper_stop0` is `lem_free_stop_paper_cov0` with the stop at `k p` given as the hypothesis
`devOf (initial head) (head at k p) = 0` instead of a cell start there.  It holds at `d = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem lem_free_stop_paper_stop0 {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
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
    (hrzj : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0)
    (hrd1 : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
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
    (hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p)
        (k * p) (w + 1)) = 0) :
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
  have hrz := hrzj
  have hrd := hrd1
  -- the initial heads
  obtain ⟨hiniP, hiniM⟩ := hini_of_window_words P₁ P₂ hspan (by omega)
    (chart_source_cut_w1 ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm).1
    (chart_source_cut_w1 ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm).2
    (by have := (Dj 1 le_rfl hk2).cH0; rw [hDH1] at this; exact this)
    (by have := (Dj 1 le_rfl hk2).cK0; rw [hDH1] at this; exact this) hwF hwL
  -- the corners
  obtain ⟨CH, IH, hHp, h0H, hlH⟩ := Compensation.isPaddedInverse_cast P₂ (Prof.span P₁) hspan
  have hTP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) 0
      (Fin.last w) = 0 := terminal_corner_zero hHp hlH hb
  have hTM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b
      (w + 1) 0 (Fin.last w) = 0 := terminal_corner_zero_turn hHp h0H hb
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
  obtain ⟨hsrcK, hmK⟩ := hsrc_hm_at_window hF1 hH1 (Dj 1 le_rfl hk2).h0F (Dj 1 le_rfl hk2).h0H
    (Dj 1 le_rfl hk2).hlastF (Dj 1 le_rfl hk2).hlastH hχ1 hz hzT hiniP hiniM
    sP sM
  exact lem_free_stop_chart_start hS hχ hch hper rfl rfl hspan hfc hcd hc hk2 hp1 hkM hfree f0 fM
    hsp hb cb hp hiniP hiniM hrz hrd hfreeP hfreeM (hnsP.trans hTP.symm)
    (hnsM.trans hTM.symm) rF rG hrowH hrowK hsrcK hmK hstop


end SkewRestorationClock.Cell
