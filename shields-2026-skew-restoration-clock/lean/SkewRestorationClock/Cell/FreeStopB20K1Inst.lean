/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopPaper
import SkewRestorationClock.Cell.FreeStopB20K1
import SkewRestorationClock.Cell.FreeStopB20Stop

/-!
# `lem:free-stop` at the `N = 20`b pair, with the stop at `k = 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`).

`b20_free_stop_paper_k1` is `lem_free_stop_paper` for the source `b20Partner` (chart `b20ChartP`,
pitch `3`, width `2`, span `6`) and the mate `b20Mate`, with the stop `k = 1`, `d = c = 1`, the
terminal window `18`: every hypothesis is discharged by a theorem about the pair (heights of the
outer at `0, 1, 4, 5`, the signature `b20_largestOnceAt`, `eq:free-first` in both reads, the nonspanning
first head, the paired end equality, the equal words at both ends of source and mate, `X_1 = 0`).  The
instance shows that the hypotheses of the lemma are jointly satisfiable on a nonribbon chart source;
the conclusion is the case `X_1 = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

theorem b20_heights_low : ∀ j, j ≤ 1 → heightB b20ChartP.D j = 1 := by
  intro j hj
  interval_cases j <;> decide +kernel

theorem b20_heights_high : ∀ j, 6 - 1 - 1 ≤ j → j < 6 → heightB b20ChartP.D j = 1 := by
  intro j h1 h2
  interval_cases j <;> decide +kernel

theorem b20_words_first : ∀ j, j ≤ 2 → wordX b20Partner.cells j = wordX b20Mate.cells j ∧
    wordY b20Partner.cells j = wordY b20Mate.cells j := by
  decide +kernel

theorem b20_words_last : ∀ j, j ≤ 2 →
    wordX b20Partner.cells (Prof.span b20Partner - j) =
      wordX b20Mate.cells (Prof.span b20Mate - j) ∧
    wordY b20Partner.cells (Prof.span b20Partner - j) =
      wordY b20Mate.cells (Prof.span b20Mate - j) := by
  decide +kernel

/-- **`lem:free-stop` at the `N = 20`b pair, stop `k = 1`.** -/
theorem b20_free_stop_paper_k1 :
    (devOf (Operators.blk (projOp (Prof.span b20Partner) (castBoard b20Mate b20Mate_span_eq)
        jtSeries) 0 0 (2 + 1))
      (Operators.blk (projOp (Prof.span b20Partner) (castBoard b20Mate b20Mate_span_eq) jtSeries)
        (1 * 3) (1 * 3) (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ = 0 := by
  have hm := b20Mate_span_eq
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  obtain ⟨D, hLF, hLH⟩ := b20_enterBoardData
  have e : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast b20Mate hm a l
  have eM : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) (antiT D.LH) jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate)
        (antiT (Prof.properPaddedInverse b20Mate)) jtSeries) a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast_turn b20Mate hm a l
  have hb : boardW (Prof.span b20Partner) D.LH jtSeries = b20W := by
    rw [hLH]; exact boardW_castBoard b20Mate hm
  have hstop : StopAt D 1 := by
    obtain ⟨Y, hY⟩ := enter_of_data D
    have hYd := enterOut_eq_devOf D hY
    have hY0 : Y = 0 := by
      ext i j
      obtain ⟨hY0, hp', -⟩ := hY
      simp only [e] at hp'
      exact b20Mate_Y_zero Y hY0 hp' i j
    unfold StopAt
    rw [← hYd]; exact hY0
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  obtain ⟨hp, -⟩ := b20_endHeadsOfData D hLH hK
  obtain ⟨tc3, -⟩ := b20Mate_turn_corners
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  have hcP : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
      jtSeries) 3 3 (2 + 1) 0 2 = 0 := by
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  have hstop' := hstop
  unfold StopAt at hstop'
  rw [hLH] at hp hstop' hb
  rw [hLH] at e eM
  exact lem_free_stop_paper (r := _) (p := 3) (w := 2) (M := 6) (k := 1) (d := 1) (c := 1)
    (b := 18) (P₁ := b20Partner) (P₂ := b20Mate) b20Schur.symm b20ChartP_proper.1
    b20Partner_chartOf b20ChartP_proper.2 b20ChartP_width' b20ChartP_span' hm (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) b20_heights_low
    (by simpa using b20_heights_high) (by rw [hsp]) (by rw [hsp]) hp
    (fun j h1 h2 => by
      have : j = 1 := by omega
      subst this
      simpa using b20_largestOnceAt)
    b20_words_first b20_words_last
    (by rw [e, show Fin.last 2 = 2 from rfl, one_mul]; exact hcP)
    (by rw [eM, show Fin.last 2 = 2 from rfl, one_mul]; exact tc3)
    (fun x hx => by rw [e, e, one_mul]; rw [hb] at hx; exact b20_hfree x hx)
    (fun x hx => by rw [eM, eM, one_mul]; rw [hb] at hx; exact b20Mate_hfree_minus x hx)
    hstop'

end SkewRestorationClock.Cell
