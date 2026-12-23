/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopPaperStart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopPaper
import SkewRestorationClock.Cell.FreeStopStartFinal
import SkewRestorationClock.Cell.FreeStopStartCell

/-!
# `lem:free-stop` on a chart source with the stop at a start: the paper's hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "Suppose a greatest signature before the stop occurs exactly once.  Put
`c = w - d`.  Then `[z^c] X_1 e_w = 0`", for the stop at a start `a = k ≥ 2`, "at latest at `a`, where
only the positive rows are used".

`CellStartAt`: a cell read of the board starting at `a`.
`lem_free_stop_paper_start`: for a proper legal chart source and any Schur mate, with the heads
`1, …, k - 1` free (heights of the outer), a greatest signature occurring once at each window `j p`,
`1 ≤ j < k`, the mate beginning and ending as the source, head `1` nonspanning, `eq:free-first`, the
paired end equality, and a cell starting at `k p` in the plain or in the turned read of the mate, the
conclusion `[z^c] X_1 e_w = 0` holds, from the gridded ratio of the units of mate and source below
`k p + w + 1` (`hU`, `hUT`) as the remaining inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows PowerSeries Matrix

/-- **A cell of a board starts at `a`.**  A cell read `[g, y]` of the board `L` with `g = a`, the cut of
the cell after its first window, and the first-window flags of the board. -/
def CellStartAt {m : ℕ} (p w a : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  ∃ (C I : Finset (Fin (m + 1))) (W : LambdaField⟦X⟧) (g y : Fin (m + 1))
    (_ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W),
    (g : ℕ) = a ∧ IsCut (compInv L g y) (g + (w + 1)) ∧
      (∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C)) ∧
      (∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I)) ∧ (g : ℕ) + w < m + 1

/-- **`lem:free-stop` at a chart source, stop at a start, with the signature as the hypothesis.** -/
theorem lem_free_stop_paper_start {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hM2 : 2 ≤ M) (hlow : ∀ j, j ≤ k - 1 → heightB χ.D j = 1)
    (hhigh : ∀ j, M - 1 - (k - 1) ≤ j → j < M → heightB χ.D j = 1)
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
    {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hU : ∀ n, n < k * p + w + 1 →
      coeff n (unitU (Prof.span P₁) (castBoard P₂ hspan) jtSeries) =
        coeff n (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries * gridExpand p l))
    (hUT : ∀ n, n < k * p + w + 1 →
      coeff n (unitU (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) =
        coeff n (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries *
          gridExpand p l'))
    (hstart : CellStartAt p w (k * p) (castBoard P₂ hspan) ∨
      CellStartAt p w (k * p) (antiT (castBoard P₂ hspan))) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  classical
  obtain ⟨hspF, -, hM2', hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  subst hwid hM
  set w : ℕ := χ.ω.width with hwdef
  set M : ℕ := span χ.D with hMdef
  have hfc := chart_freeHeadCuts_of_heights hS hχ hch hper rfl rfl hM2 hwp hspan hlow hhigh
  have hfree : ∀ i, 1 ≤ i → i < k →
      ¬ ¬ (i ≤ k - 1 ∨ M ≤ i + (k - 1)) ∧ ¬ ¬ (M - i ≤ k - 1 ∨ M ≤ M - i + (k - 1)) :=
    fun i h1 h2 => ⟨fun h => h (Or.inl (by omega)), fun h => h (Or.inr (by omega))⟩
  have f0 : ¬ ¬ (0 ≤ k - 1 ∨ M ≤ 0 + (k - 1)) := fun h => h (Or.inl (Nat.zero_le _))
  have fM : ¬ ¬ (M ≤ k - 1 ∨ M ≤ M + (k - 1)) := fun h => h (Or.inr (by omega))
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
    · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1⟩ := hP
      exact stop_of_start_plain R hg hcA
        (by have := (Dj 1 le_rfl hk2).cH0; rw [hDH1] at this; exact this) hC hI hs1 hz
    · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1⟩ := hT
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
      exact stop_of_start_turned hF1 hH1 h0F1 h0H1 hlF1 hlH1 hχ1 hiniP hiniM sP sM R hg hcA
        (by have := (Dj 1 le_rfl hk2).cK0; rw [hDH1] at this; exact this) hC hI hs1 hz hzT
  exact lem_free_stop_chart_heights_start_calibrated hS hχ hch hper rfl rfl hspan hcd hc hk2 hp1
    hkM hM2 hlow hhigh hsp hb cb hp hiniP hiniM hrz hrd hfreeP hfreeM (hnsP.trans hTP.symm)
    (hnsM.trans hTM.symm) hl0 hl0' hU hUT hstop

end SkewRestorationClock.Cell
