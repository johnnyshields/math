/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopB20Stop.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopPivot
import SkewRestorationClock.Cell.FreeStopEndInst
import SkewRestorationClock.Cell.B20RotHfree
import SkewRestorationClock.Cell.B20FreeStop

/-!
# `FirstRowStop` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, `prop:admission`): "If `X_1 = 0`, both first heads have the initial positive rows."

* `hrun_of_stop_one`: if `X_1 = 0` (`StopAt D 1`), the free-stop conclusion `hrun` holds for every
  stop `k`, because every deviation of `lem:enter` is `X_1 = 0`.  No variation or edge calculation is
  needed at the stop `k = 1`.
* `b20_firstRowStop`: `FirstRowStop D` for the board data `D` of the pair at the window `3`, every
  field discharged by a theorem: the first-row signature at `d = 1` (`b20_firstRowSingle`), the pivot of
  the initial heads (`pivot_of_data` with `eq:free-first` in both reads, `b20_hfree`,
  `b20Mate_hfree_minus`, equal corners), `UniqueEndDiag` (`b20_uniqueEndDiag_of_counts`), `hrun` and
  the stop `k = 1` (`b20Mate_Y_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino SkewRestorationClock.Grid
  SkewRestorationClock.Compensation PowerSeries Matrix

variable {m w s : ℕ}

/-- **At `X_1 = 0` every deviation vanishes, so `hrun` holds for every stop.** -/
theorem hrun_of_stop_one (D : EnterBoardData m w s) {c : ℕ} (hc : c < w + 1) (h1 : StopAt D 1) :
    ∀ k, 2 ≤ k → StopAt D k → ∀ Y, EnterOut m w s D.LH Y → (Y *ᵥ mono w w) ⟨c, hc⟩ = 0 := by
  intro k _ _ Y hY
  have hY0 : Y = 0 := by
    rw [enterOut_eq_devOf D hY]; unfold StopAt at h1; rw [one_mul] at h1 ⊢; exact h1
  rw [hY0]; simp

/-- **`FirstRowStop` at the `N = 20`b pair**, from theorems only. -/
theorem b20_firstRowStop (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLH : D.LH = b20LH b20Mate_span_eq) : FirstRowStop D := by
  have hm := b20Mate_span_eq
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
  obtain ⟨s', d, c, hmws, hcd, hd, h1, h2, h3, h4, hUE⟩ := b20_firstRowSingle D hLH
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  obtain ⟨hp, -⟩ := b20_endHeadsOfData D hLH hK
  have cb : IsCut D.LH 18 := by
    obtain ⟨-, -, -, c18, -⟩ := b20Mate_cuts
    rw [hLH]; exact n17_cast_cut b20Mate hm c18
  obtain ⟨tc3, tc18⟩ := b20Mate_turn_corners
  obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
  have hcP : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
      jtSeries) 3 3 (2 + 1) 0 2 = 0 := by
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  have hcP18 := b20Mate_terminal_corner
  rw [show Fin.last 2 = 2 from rfl] at hcP18
  have hd1 : d = 1 := by
    rcases (by omega : d = 1 ∨ d = 2) with h | h
    · exact h
    · subst h
      exfalso
      apply h2
      rw [e, eM]
      show Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
          3 3 (2 + 1) 0 2 = Operators.blk (projOp (Prof.span b20Mate)
          (antiT (Prof.properPaddedInverse b20Mate)) jtSeries) 3 3 (2 + 1) 0 2
      rw [hcP, tc3]
  have hc1 : c = 1 := by omega
  subst hd1 hc1
  have hrz : ∀ k : Fin (2 + 1), 1 < (k : ℕ) →
      Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 3 3 (2 + 1) 0 k -
        Operators.blk (projOp (Prof.span b20Partner) (antiT D.LH) jtSeries) 3 3 (2 + 1) 0 k = 0 :=
    fun k hk => sub_eq_zero.mpr (h1 k hk)
  obtain ⟨p0, pc⟩ := pivot_of_data D (b := 18) (d := 1) (c := 1) (by rw [b20Partner_span])
    hcd cb hp
    (fun x hx => by rw [e, e]; rw [hb] at hx; exact b20_hfree x hx)
    (fun x hx => by rw [eM, eM]; rw [hb] at hx; exact b20Mate_hfree_minus x hx)
    (by rw [e, e, show Fin.last 2 = 2 from rfl, hcP, hcP18])
    (by rw [eM, eM, show Fin.last 2 = 2 from rfl, tc3, tc18]) hrz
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
  exact ⟨1, 1, hcd, le_rfl, hd, hrz, sub_ne_zero.mpr h2, p0, pc,
    hrun_of_stop_one D (by norm_num) hstop, hUE, ⟨1, le_rfl, hstop⟩⟩

end SkewRestorationClock.Cell
