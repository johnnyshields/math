/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitRunCovNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqUnitRunCov
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqUnitRunCovFirst

/-!
# `lem:free-stop` with the first-row signature supplied as board facts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "`r = r_1(e_d) ≠ 0`" and the first rows of the heads before the stop.

`lem_free_stop_paper_cov0_first` and `lem_free_stop_on_chart_source0_first` are `lem_free_stop_paper_cov_first` and
`lem_free_stop_on_chart_source_first` with the hypothesis `hlo` (a greatest signature of span `d > 0` at each window)
replaced by the two facts the proof uses: the first rows of the two readings of the mate at the windows `j p`,
`1 ≤ j < k`, agree above `d` (`hrzj`), and differ at `d` at the window `p` (`hrd1`).  The statements hold for
`d = 0` (units).

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem lem_free_stop_paper_cov0_nw {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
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
  have hrz := hrzj
  have hrd := hrd1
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



theorem lem_free_stop_on_chart_source0_nw {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hp : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
              (w + 1))) *ᵥ x))
    (hrzj : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0)
    (hrd1 : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hfreeP : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hmsp : 2 * p + w ≤ Prof.span P₂ := by
    have := Nat.mul_le_mul_right p hM2
    omega
  obtain ⟨⟨cw, cwT⟩, ⟨cp, cpT⟩⟩ := mate_cuts_wp (⟨hχ, hper⟩ : IsProperLegalOfPitch χ p) hch hwid P₁ P₂
    0 (SkewGluing.translate_zero).symm hS hspan.symm (by omega)
  -- a cell component starts a cell in each read
  have hcomp : ∀ a l, LargeComp P₂ p w a l → l = 1 ∧
      IsPosComp (profRows P₂, profCols P₂) (a * p) (a * p + (p + w)) :=
    fun a l h => largeComp_cell hp0 hcells h
  have startP : ∀ a, LargeComp P₂ p w a 1 → CellStartY p w (a * p) (castBoard P₂ hspan) := by
    intro a h
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlt : a * p + (p + w) ≤ Prof.span P₂ := by
      obtain ⟨A, B, hc, -, hA, hB⟩ := h
      have := rows_lt_span P₂ (posComp_b hc).1
      have e : (a + 1) * p = a * p + p := by ring
      omega
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    exact cellStartY_cast_plain P₂ hspan (cellStartY_of_posComp P₂ (by omega) hlt hpc rfl hwp cw cp
      cpT HC HI HCT HIT)
  have startT : ∀ a, LargeComp P₂ p w a 1 → a + 1 = M - k →
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    intro a h hak
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlt : a * p + (p + w) ≤ Prof.span P₂ := by
      obtain ⟨A, B, hc, -, hA, hB⟩ := h
      have := rows_lt_span P₂ (posComp_b hc).1
      have e : (a + 1) * p = a * p + p := by ring
      omega
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    have ht := cellStartY_turn_of_posComp P₂ (by omega) hlt hpc rfl hwp cwT cp cpT HC HI HCT HIT
    have e : Prof.span P₂ - (a * p + (p + w)) = k * p := by
      have : (a + 1) * p = (M - k) * p := by rw [hak]
      have h2 : (M - k) * p = M * p - k * p := Nat.sub_mul _ _ _
      have h3 := Nat.mul_le_mul_right p (show k ≤ M by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [e] at ht
    exact cellStartY_cast_turn P₂ hspan ht
  have hreadP : IsCut (castBoard P₂ hspan) (k * p + (w + 1)) ∨
      CellStartY p w (k * p) (castBoard P₂ hspan) := by
    by_cases hcov : CoverHead P₂ p w k
    · obtain ⟨l, hl⟩ := cover_plain_start hearlyP hcov
      obtain ⟨rfl, -⟩ := hcomp k l hl
      exact Or.inr (startP k hl)
    · exact Or.inl (hfc k (by omega) hcov).2
  have hreadT : IsCut (antiT (castBoard P₂ hspan)) (k * p + (w + 1)) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    by_cases hcov : CoverHead P₂ p w (M - k)
    · obtain ⟨a, l, hl, hal⟩ := cover_turn_end (by omega) hearlyT hcov
      obtain ⟨rfl, -⟩ := hcomp a l hl
      exact Or.inr (startT a hl hal)
    · refine Or.inl (isCut_antiT_of _ ?_)
      have h1 := (hfc (M - k) (by omega) hcov).1
      have h3 := Nat.mul_le_mul_right p (show k ≤ M by omega)
      rw [show Prof.span P₁ + 1 - (k * p + (w + 1)) = (M - k) * p by
        rw [hsp, Nat.sub_mul]; omega]
      exact h1
  have hstart : CellStartY p w (k * p) (castBoard P₂ hspan) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    rcases hattain with ⟨l, hl⟩ | ⟨a, l, hl, hal⟩
    · obtain ⟨rfl, -⟩ := hcomp k l hl
      exact Or.inl (startP k hl)
    · obtain ⟨rfl, -⟩ := hcomp a l hl
      exact Or.inr (startT a hl hal)
  exact lem_free_stop_paper_cov0_nw (b := M * p) hS hχ hch hper hwid hM hspan hfc hcd hc hk2 hp0 hkM
    (free_before_start hearlyP hearlyT) not_cover_zero (not_cover_top hsp₂) hsp (by omega) hp hrzj hrd1
    hnsP hnsM hfreeP hfreeM hreadP hreadT hstart


end SkewRestorationClock.Cell
