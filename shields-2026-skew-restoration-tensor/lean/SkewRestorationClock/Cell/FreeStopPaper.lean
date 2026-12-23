/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopPaper.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopChartHeights
import SkewRestorationClock.Cell.FreeStopLargest
import SkewRestorationClock.Cell.FreeStopCorner
import SkewRestorationClock.Cell.FreeStopIni

/-!
# `lem:free-stop` on the boards of a chart source with the signature as the hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "Suppose a greatest signature before the stop occurs exactly once.  Put
`c = w - d`.  Then `[z^c] X_1 e_w = 0`."

`lem_free_stop_paper` is `lem_free_stop_chart_heights` with the following inputs derived:

* `hrz`, `hrd` (the first-row signature facts): from the hypothesis `hlo`, a largest signature of
  span `d` occurring once in the source pair at each window `j p`, `1 ≤ j ≤ k`
  (`firstRowSigAt_of_largestOnce`);
* `hiniP`, `hiniM` (the initial heads of the source and of the mate): from the agreement of the
    first
  and the last `w + 1` words of the source and of the mate (`hini_of_window_words`: the mate begins
  and ends as the source does, the orientation of the paper's `K = E`);
* `hcornerP`, `hcornerM`: the corner of the first head is zero (nonspanning, `hnsP`, `hnsM`) and the
  corner of the terminal head is zero by terminal clipping (`terminal_corner_zero`);
* `cb`: the cut at the terminal window, the free-head cut of the head `M`.

Remaining inputs: the paired end equality of the mate board (`hp`), `eq:free-first` for the first
head
in both reads (`hfreeP`, `hfreeM`, `lem:cell-blocks`), and the stop (`hstop`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

theorem lem_free_stop_paper {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hM2 : 2 ≤ M) (hlow : ∀ j, j ≤ k → heightB χ.D j = 1)
    (hhigh : ∀ j, M - 1 - k ≤ j → j < M → heightB χ.D j = 1)
    (hsp : Prof.span P₁ = M * p + w) (hb : b + w = Prof.span P₁)
    (hp : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1)))
        *ᵥ x))
    (hlo : ∀ j, 1 ≤ j → j ≤ k → LargestOnceAt (Prof.properPaddedInverse P₁)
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
  have hfc := chart_freeHeadCuts_of_heights hS hχ hch hper rfl rfl hM2 hwp hspan hlow hhigh
  have hfree : ∀ i, 1 ≤ i → i ≤ k →
      ¬ ¬ (i ≤ k ∨ M ≤ i + k) ∧ ¬ ¬ (M - i ≤ k ∨ M ≤ M - i + k) :=
    fun i h1 h2 => ⟨fun h => h (Or.inl h2), fun h => h (Or.inr (by omega))⟩
  have f0 : ¬ ¬ (0 ≤ k ∨ M ≤ 0 + k) := fun h => h (Or.inl (Nat.zero_le _))
  have fM : ¬ ¬ (M ≤ k ∨ M ≤ M + k) := fun h => h (Or.inr (by omega))
  have hD : ∀ j, 1 ≤ j → j ≤ k → ∃ D : EnterBoardData (Prof.span P₁) w (j * p),
      D.LF = Prof.properPaddedInverse P₁ ∧ D.LH = castBoard P₂ hspan := fun j h1 h2 => by
    have := enterBoardData_of_chart_at (F := P₁.cells) ⟨hχ, hper⟩ hch P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS hspan hfc h1 (by omega) f0
      (hfree j h1 h2).1 (hfree j h1 h2).2 fM
    exact this
  choose Dj hDF hDH using hD
  have hbM : b = M * p := by omega
  have cb : IsCut (castBoard P₂ hspan) b := by
    rw [hbM]; exact (hfc M le_rfl fM).1
  -- the first-row signature facts
  have hsig : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ k), FirstRowSigAt (castBoard P₂ hspan) w (j * p) d
      (by have := (hlo j h1 h2).2.1; omega) := fun j h1 h2 => by
    have hl := hlo j h1 h2
    rw [← hDF j h1 h2] at hl
    have := firstRowSigAt_of_largestOnce (Dj j h1 h2) hl
    rw [hDH j h1 h2] at this
    exact this
  have hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0 := fun j h1 h2 i hi => by
    rw [Matrix.sub_apply, (hsig j h1 h2).1 i hi, sub_self]
  have hrd : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨d, by omega⟩ ≠ 0 := by
    have := (hsig 1 le_rfl hk).2
    rw [Matrix.sub_apply]
    exact sub_ne_zero.mpr (by simpa using this)
  -- the initial heads
  obtain ⟨hiniP, hiniM⟩ := hini_of_window_words P₁ P₂ hspan (by omega)
    (chart_source_cut_w1 ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm).1
    (chart_source_cut_w1 ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm).2
    (by have := (Dj 1 le_rfl hk).cH0; rw [hDH 1 le_rfl hk] at this; exact this)
    (by have := (Dj 1 le_rfl hk).cK0; rw [hDH 1 le_rfl hk] at this; exact this) hwF hwL
  -- the corners
  obtain ⟨CH, IH, hHp, h0H, hlH⟩ := Compensation.isPaddedInverse_cast P₂ (Prof.span P₁) hspan
  have hTP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) 0
      (Fin.last w) = 0 := terminal_corner_zero hHp hlH hb
  have hTM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b
      (w + 1) 0 (Fin.last w) = 0 := terminal_corner_zero_turn hHp h0H hb
  exact lem_free_stop_chart_heights hS hχ hch hper rfl rfl hspan hcd hc hk hp1 hkM hM2 hlow hhigh
    hsp hb cb hp hiniP hiniM hrz hrd hfreeP hfreeM (hnsP.trans hTP.symm) (hnsM.trans hTM.symm)
    hstop

end SkewRestorationClock.Cell
