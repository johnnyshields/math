/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopChartFinal
import SkewRestorationClock.Cell.CrossB20
import SkewRestorationClock.Cell.FreeStopB20K2Inst

/-!
# `lem:free-stop` at the `N = 20`b pair: the one-theorem form with every hypothesis discharged

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`).

`b20_free_stop_final` is `lem_free_stop_chart_final` for the chart `b20ChartP` of the source
`b20Partner`, the mate `b20Mate`, `K = b20Cell`, `p = 3`, `w = 2`, `M = 6`, `k = 2`, `d = c = 1`: the
window words (`hini_hterm_of_windowsAgree` with `b20Cell_windowsAgree`), the cells and flags
(`b20Mate_cells_unique`, `b20_Kwin`), the unique large component `[9, 14]` (the turned read starts it at
`6 = 2 p`), the signature (`b20_largestOnceAt`), the end words, the two corners.  The conclusion is the
case `X_1 = 0`; the instance witnesses that the hypotheses of the theorem are satisfiable on a nonribbon
chart source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

/-- **`lem:free-stop` at the `N = 20`b pair.** -/
theorem b20_free_stop_final :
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
  obtain ⟨tc3, -⟩ := b20Mate_turn_corners
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  have hcP : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
      jtSeries) 3 3 (2 + 1) 0 2 = 0 := by
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  rw [hLH] at hb
  rw [hLH] at e eM
  obtain ⟨hini, hterm⟩ := hini_hterm_of_windowsAgree b20Mate b20Cell (b := 18) (p := 3) (w := 2)
    (by norm_num) (by norm_num) (by rw [b20Mate_span]) (by rw [b20Cell_span]) b20Cell_windowsAgree
  have hLC3 : LargeComp b20Mate 3 2 3 1 := ⟨9, 14, b20Mate_comp, by norm_num, by norm_num,
    by norm_num⟩
  have hlc : ∀ a l, LargeComp b20Mate 3 2 a l → a = 3 ∧ l = 1 := by
    rintro a l ⟨A, B, hc, hl, hA, hB⟩
    have h5 := b20Mate_cells_unique A B hc hl
    have h9 := b20Mate_span5 A (by rw [← h5]; exact hc)
    omega
  exact lem_free_stop_chart_final (r := _) (kk := _) (p := 3) (w := 2) (M := 6) (k := 2) (d := 1)
    (c := 1) (P₁ := b20Partner) (P₂ := b20Mate) b20Cell b20Schur.symm b20ChartP_proper.1
    b20Partner_chartOf b20ChartP_proper.2 b20ChartP_width' b20ChartP_span' hm (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [b20Cell_span])
    (fun j hj => hini j (by omega))
    (fun c hc => by
      have := hterm (2 - c) (by omega)
      rwa [show 18 + (2 - c) = Prof.span b20Mate - c by omega,
        show 3 + (2 - c) = 3 + 2 - c by omega] at this)
    (fun A B h hl => b20Mate_cells_unique A B h (by omega)) b20_Kwin
    (fun a l h => by have := (hlc a l h).1; omega)
    (fun a l h => by have := hlc a l h; omega)
    (Or.inr ⟨3, 1, hLC3, by norm_num⟩)
    (fun j h1 h2 => by
      have : j = 1 := by omega
      subst this
      simpa using b20_largestOnceAt)
    b20_words_first b20_words_last
    (by rw [e, show Fin.last 2 = 2 from rfl, one_mul]; exact hcP)
    (by rw [eM, show Fin.last 2 = 2 from rfl, one_mul]; exact tc3)

end SkewRestorationClock.Cell
