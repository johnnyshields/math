/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.UniqAdmDerived
import SkewRestorationClock.Cell.UniqCellCountsNoWords
import SkewRestorationClock.Cell.FreeStopB20Final

/-!
# `StartCountsOff` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) at the cell `[9, 14]` of the mate of the `N = 20`b pair (`p = 3`, `w = 2`, `M = 6`,
`k = 2`, `d = c = 1`).

`b20_startCountsOff_cell_noWords`: for the board data of the first head of the pair, `StartCountsOff` holds.  It
is `startCountsOff_of_cell_noWords` with every hypothesis discharged: the setting and `lem:free-stop` as in
`b20_free_stop_final`, the first rows of the two source heads above `d`, the corner of the first head of the
mate, the empty `hlastCol` (`c = 1`) and the totals on `(0, c)`, which are empty sets.  The instance witnesses
that the hypotheses of `startCountsOff_of_cell_noWords` are satisfiable on a nonribbon chart source; the
totals hypothesis is tested only at `c = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

/-- **`StartCountsOff` at the `N = 20`b pair.** -/
theorem b20_startCountsOff_cell_noWords :
    ∃ D : EnterBoardData (Prof.span b20Partner) 2 3,
      D.LF = Prof.properPaddedInverse b20Partner ∧ D.LH = castBoard b20Mate b20Mate_span_eq ∧
      ∃ (eF : D.CF ≃ D.IF)
        (heF : ∀ c d : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
          (d : Fin (Prof.span b20Partner + 1)) →
          ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
            ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
        (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
          ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)),
        StartCountsOff D heF hwF' 1 := by
  have hm := b20Mate_span_eq
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  obtain ⟨D, hLF, hLH⟩ := b20_enterBoardData
  obtain ⟨eF, heF, hwF'⟩ := Windows.exists_sorted_weak_pairing D.hF
  refine ⟨D, hLF, hLH, eF, heF, hwF', ?_⟩
  have e : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast b20Mate hm a l
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  have hcP : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
      jtSeries) 3 3 (2 + 1) 0 2 = 0 := by
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  obtain ⟨hini, hterm⟩ := hini_hterm_of_windowsAgree b20Mate b20Cell (b := 18) (p := 3) (w := 2)
    (by norm_num) (by norm_num) (by rw [b20Mate_span]) (by rw [b20Cell_span]) b20Cell_windowsAgree
  have hLC3 : LargeComp b20Mate 3 2 3 1 := ⟨9, 14, b20Mate_comp, by norm_num, by norm_num,
    by norm_num⟩
  have hlc : ∀ a l, LargeComp b20Mate 3 2 a l → a = 3 ∧ l = 1 := by
    rintro a l ⟨A, B, hc, hl, hA, hB⟩
    have h5 := b20Mate_cells_unique A B hc hl
    have h9 := b20Mate_span5 A (by rw [← h5]; exact hc)
    omega
  exact startCountsOff_of_cell_noWords (r := _) (kk := _) (p := 3) (w := 2) (M := 6) (k := 2) (d := 1)
    (c := 1) (P₁ := b20Partner) (P₂ := b20Mate) b20Cell b20Schur.symm b20ChartP_proper.1
    b20Partner_chartOf b20ChartP_proper.2 b20ChartP_width' b20ChartP_span' hm (by norm_num)
    (by norm_num) (by rw [b20Cell_span])
    (fun j hj => hini j (by omega))
    (fun c hc => by
      have := hterm (2 - c) (by omega)
      rwa [show 18 + (2 - c) = Prof.span b20Mate - c by omega,
        show 3 + (2 - c) = 3 + 2 - c by omega] at this)
    (fun A B h hl => b20Mate_cells_unique A B h (by omega)) b20_Kwin
    (fun a l h => by have := (hlc a l h).1; omega)
    (fun a l h => by have := hlc a l h; omega)
    (Or.inr ⟨3, 1, hLC3, by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num) D hLF hLH heF hwF'
    (fun y hy => by
      have hy2 : y = Fin.last 2 := Fin.ext (by have := y.2; simp; omega)
      subst hy2
      show Operators.blk D.LF 3 3 (2 + 1) 0 (Fin.last 2) = 0
      rw [hLF]; exact b20Partner_corner_zero.1)
    (fun y hy => by
      have hy2 : y = Fin.last 2 := Fin.ext (by have := y.2; simp; omega)
      subst hy2
      show Operators.blk (antiT D.LF) 3 3 (2 + 1) 0 (Fin.last 2) = 0
      rw [hLF]; exact b20Partner_corner_zero.2)
    (by rw [e, show Fin.last 2 = 2 from rfl]; exact hcP)
    (fun x hx0 hx => by have := x.2; omega)
    (fun Y hY => by
      rw [enterOut_eq_devOf D hY, hLH]
      exact b20_free_stop_final)
    (fun e _ _ E _ _ _ => by rw [show Finset.Ioo 0 1 = (∅ : Finset ℕ) from by decide]; simp)

end SkewRestorationClock.Cell
