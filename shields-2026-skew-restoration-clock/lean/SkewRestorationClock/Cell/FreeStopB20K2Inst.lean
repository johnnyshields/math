/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopPaperCells
import SkewRestorationClock.Cell.FreeStopB20K1Inst

/-!
# `lem:free-stop` at the `N = 20`b pair, with the stop at a start (`k = 2`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, stop at a start).

`b20_free_stop_paper_k2` is `lem_free_stop_paper_cells` for the source `b20Partner` (chart `b20ChartP`)
and the mate `b20Mate`, with `k = 2`, `d = c = 1`, the terminal window `18`.  The first free head is `1`;
the head `2` is the window `6`: the plain read has the cut at `9` (the component `[9, 14]` begins there),
and the turned read starts the cell `[9, 14]` reflected to `[6, 11]`, so the stop is at a start of the
turned read.  Every hypothesis is discharged by a theorem about the pair; no unit comparison enters.
The conclusion is the case `X_1 = 0`; the instance witnesses the hypotheses of the lemma, including the
cell start, on a nonribbon chart source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

theorem CellStartY.cast {m m' p w a : ℕ} (h : m = m')
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hL : CellStartY p w a L) :
    CellStartY p w a (h ▸ L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField) := by
  subst h; exact hL

theorem antiT_castBoard_eq {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') :
    antiT (castBoard P hm') = hm' ▸ antiT (Prof.properPaddedInverse P) := by
  subst hm'; rfl

/-- **`lem:free-stop` at the `N = 20`b pair, stop `k = 1`.** -/
theorem b20_free_stop_paper_k2 :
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
  rw [hLH] at hp hb
  rw [hLH] at e eM
  -- the cell of the mate starts at `6` in the turned read
  have hc9 : IsCut (Prof.properPaddedInverse b20Mate) 9 :=
    (cuts_of_posComp b20Mate (by norm_num) (by rw [b20Mate_span]; norm_num) b20Mate_comp).1
  obtain ⟨c3, -, -, -, t3, -, -⟩ := b20Mate_cuts
  have hrev : Prof.span b20Mate - 14 = 6 := by rw [b20Mate_span]
  have hturn := cellStartY_turn_of_posComp b20Mate (g := 9) (y := 14) (p := 3) (w := 2)
    (by norm_num) (by rw [b20Mate_span]; norm_num) b20Mate_comp (by norm_num) (by norm_num) t3 c3
    t3
    (fun c h1 h2 => by rw [b20Mate_cols]; interval_cases c <;> decide)
    (fun c h2 => by rw [b20Mate_rows]; interval_cases c <;> decide)
    (fun c h1 h2 => by rw [b20Mate_span, b20Mate_rows]; interval_cases c <;> decide)
    (fun c h2 => by rw [b20Mate_span, b20Mate_cols]; interval_cases c <;> decide)
  rw [hrev] at hturn
  have hstartT : CellStartY 3 2 (2 * 3) (antiT (castBoard b20Mate hm)) := by
    rw [antiT_castBoard_eq]; exact CellStartY.cast hm hturn
  exact lem_free_stop_paper_cells (r := _) (p := 3) (w := 2) (M := 6) (k := 2) (d := 1) (c := 1)
    (b := 18) (P₁ := b20Partner) (P₂ := b20Mate) b20Schur.symm b20ChartP_proper.1
    b20Partner_chartOf b20ChartP_proper.2 b20ChartP_width' b20ChartP_span' hm (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj => b20_heights_low j (by omega))
    (fun j h1 h2 => b20_heights_high j (by omega) h2) (by rw [hsp]) (by rw [hsp]) hp
    (fun j h1 h2 => by
      have : j = 1 := by omega
      subst this
      simpa using b20_largestOnceAt)
    b20_words_first b20_words_last
    (by rw [e, show Fin.last 2 = 2 from rfl, one_mul]; exact hcP)
    (by rw [eM, show Fin.last 2 = 2 from rfl, one_mul]; exact tc3)
    (fun x hx => by rw [e, e, one_mul]; rw [hb] at hx; exact b20_hfree x hx)
    (fun x hx => by rw [eM, eM, one_mul]; rw [hb] at hx; exact b20Mate_hfree_minus x hx)
    (Or.inl (n17_cast_cut b20Mate hm hc9)) (Or.inr hstartT) (Or.inr hstartT)

end SkewRestorationClock.Cell
