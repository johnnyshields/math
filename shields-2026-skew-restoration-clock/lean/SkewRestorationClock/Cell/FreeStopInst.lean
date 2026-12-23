/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopBoards
import SkewRestorationClock.Cell.AdmissionWindows
import SkewRestorationClock.Cell.B20Y
import SkewRestorationClock.Cell.B20E

/-!
# `admission_of_free_rows_eq` at the `N = 20`b mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): the two free first heads with `X_1 = 0`.  Every hypothesis of
`admission_of_free_rows_eq` is discharged at the mate of the `N = 20`b pair (cell `[9, 14]`,
`p = 3`, `w = 2`): the positive rows of the first head are the initial ones (`b20Mate_row_eq`),
`eq:free-first` (`b20_hfree`), the cuts, the windows of the cell (`b20_windows`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows

/-- **The cell of the `N = 20`b mate admits a legal mark, through the `X_1 = 0` branch.** -/
theorem b20Cell_admits_of_rows_eq : AdmitsLegalMark 3 2 b20Cell.cells := by
  obtain ⟨S, hW⟩ := b20_windows
  have hr := S.O₂.r_pos
  have hWA := hW 1 hr
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr)).cells := by
    simp [Windows.Setting.cellOf, hr]
  rw [hcell] at hWA
  have h9 : S.O₂.a 1 = 9 := by
    have hc := S.O₂.flags.comp 0 hr
    rw [S.O₂.e_eq 0 hr] at hc
    exact b20Mate_span5 _ hc
  have key : ∀ (a e : ℕ) (h : Ribbon.IsPosComp (profRows b20Mate, profCols b20Mate) a e), a = 9 →
      e = 14 → WindowsAgree 3 (compProfile h).cells b20Mate.cells →
      WindowsAgree 3 b20Cell.cells b20Mate.cells := by
    intro a e h ha he hw
    subst ha; subst he
    exact hw
  have he14 : S.O₂.e 0 = 14 := by rw [S.O₂.e_eq 0 hr, h9]
  have hWA' := key _ _ (S.O₂.flags.comp 0 hr) h9 he14 hWA
  have c3 : IsCut (Prof.properPaddedInverse b20Cell) 3 :=
    Strip.isCut_properPadded_generic b20Cell (by norm_num) (by rw [b20Cell_span]; norm_num)
      (by simpa using b20Cell_heights)
  exact admission_of_free_rows_eq b20Mate b20Cell (by rw [b20Mate_cols]; decide +kernel) (a := 3)
    (b := 18) (by norm_num) (by norm_num) (by norm_num) b20F_hbm b20F_hw0 b20F_hws
    (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using b20F_cuts.1) b20F_cuts.1
    b20F_cuts.2.1 b20F_cuts.2.2.1 b20Mate_row_eq b20_hfree b20Cell.isConnectedSkew_cells
    b20Cell_span c3 c3 hWA'

end SkewRestorationClock.Cell
