/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20FreeStop.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20Pivot
import SkewRestorationClock.Cell.B20Y
import SkewRestorationClock.Cell.FreeStopData

/-!
# The hypotheses of `lem_free_stop_data` hold at the `N = 20`b mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`).

`b20Mate_free_stop`: the run of one free head `k = 1` at the first internal head `3` of
`b20Mate` (`p = 3`, `w = 2`, `d = c = 1`) satisfies every hypothesis of `lem_free_stop_data`, with
the end heads `b20E K` of the mate: the deviation `X_1` is `0` (`b20Mate_Y_zero`), so the stop holds
at `k = 1`; the first rows of `B_1^+ - B_1^-` vanish beyond `d` (the corners `L[3, 5] = 0` of both
reads), `r = D[0, 1] ≠ 0` (`b20Mate_hrd`), `eq:free-first` holds in both reads (`b20_hfree`,
`b20Mate_hfree_minus`) with the equal corners (terminal corner zero); `eq:free-edge` is vacuous
at `k = 1`.  The hypotheses of the lemma are therefore jointly satisfiable at a held pair.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino SkewRestorationClock.Compensation
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries
  Matrix Finset MvPolynomial

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- **`lem_free_stop_data` at `b20Mate`**: every hypothesis is discharged (`k = 1`). -/
theorem b20Mate_free_stop :
    ∃ E : EndHeads LambdaField 2 b20W,
      (devOf (E.A 1) (PB 3 3 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ = 0 := by
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  have hp := b20_hpaired hK
  obtain ⟨hAm, hTm⟩ := b20Mate_end_heads hK
  obtain ⟨hhead, -⟩ := b20G_window_heads O₂ O₂.r_pos hK
  have hTp := b20G_T_plus O₂ O₂.r_pos hK
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hA1 : (b20E K hp).A 1 = PB 0 0 (2 + 1) := by simp [b20E, hhead]
  have hAm' : (b20E K hp).A (-1) = PM 0 0 (2 + 1) := by simp [b20E, hne, hAm]
  have hT1 : (b20E K hp).T 1 = PB 18 18 (2 + 1) := by simp [b20E, hTp]
  have hTm' : (b20E K hp).T (-1) = PM 18 18 (2 + 1) := by simp [b20E, hne, hTm]
  obtain ⟨Y, hY0, hpY, -, -, -⟩ := b20Mate_enter
  have hY := b20Mate_Y_zero Y hY0 hpY
  have hdev : devOf ((b20E K hp).A 1) (PB 3 3 (2 + 1)) = 0 := by
    rw [hA1]
    ext i j
    have h := congrFun (congrFun hpY i) j
    simp only [devOf, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_smul, hY i j,
      add_zero] at h ⊢
    rw [h]; simp
  obtain ⟨tc3, tc18⟩ := b20Mate_turn_corners
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  have hcP : PB 3 3 (2 + 1) 0 2 = 0 := by
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  have hcM := tc3
  refine ⟨b20E K hp, ?_⟩
  refine lem_free_stop_data (d := 1) (c := 1) (k := 1) (by norm_num) le_rfl le_rfl b20W_const
    (b20E K hp) (fun _ => PB 3 3 (2 + 1)) (fun _ => PM 3 3 (2 + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; rw [hA1]; exact b20Mate_hAp j
  · intro j; rw [hAm']; exact b20Mate_hAm j
  · intro j h1 h2 u x
    rw [hdev]
    have h0 : (PowerSeries.mk fun _ => (0 : LambdaField)) = 0 := by ext; simp
    have h1 : coeffVec 2 (0 : LambdaField⟦X⟧) = 0 := by ext i; simp [coeffVec]
    simp [act, ofVec, fapp, h0, h1]
  · intro j h1 h2 m hm
    have : m = Fin.last 2 := by ext; simp; omega
    subst this
    show PB 3 3 (2 + 1) 0 2 - PM 3 3 (2 + 1) 0 2 = 0
    rw [hcP, hcM, sub_zero]
  · exact b20Mate_hrd
  · intro x hx; rw [hT1]; exact b20_hfree x hx
  · intro x hx; rw [hTm']; exact b20Mate_hfree_minus x hx
  · rw [hT1, show Fin.last 2 = 2 from rfl, hcP]
    exact b20Mate_terminal_corner.symm
  · rw [hTm', show Fin.last 2 = 2 from rfl, tc18]; exact hcM
  · intro j h1 h2; omega
  · exact hdev

end SkewRestorationClock.Cell
