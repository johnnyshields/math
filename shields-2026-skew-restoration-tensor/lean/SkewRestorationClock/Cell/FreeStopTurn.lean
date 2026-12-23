/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopTurn.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopPole
import SkewRestorationClock.Operators.ConjWindow
import SkewRestorationClock.Operators.HeadsHalfTurn
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# The half-turn of the board data of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "Use the mate
direction owning that terminal occurrence as plus."

`EnterBoardData.turn`: the data of `lem:enter` for the turned boards `antiT LF`, `antiT LH` (selections
`IF`, `CF` reversed) at the same window.  The four cuts of a board and of its turn swap, the
inclusions `hIp`, `hCp` of the turn are the inclusions `hIm`, `hCm`, and conversely (the double
reversal is the identity), and the terminal values agree (`chi_antiT`).  `enter_of_data_turn` is
`lem:enter` for the turn.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {m w s : ℕ}

theorem map_rev_map_rev {n : ℕ} (X : Finset (Fin n)) :
    (X.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = X := by
  ext x
  simp [Finset.mem_map]

/-- **The data of `lem:enter` for the turned boards.** -/
noncomputable def EnterBoardData.turn (D : EnterBoardData m w s) : EnterBoardData m w s where
  LF := antiT D.LF
  LH := antiT D.LH
  CF := D.IF.map Fin.revPerm.toEmbedding
  IF := D.CF.map Fin.revPerm.toEmbedding
  CH := D.IH.map Fin.revPerm.toEmbedding
  IH := D.CH.map Fin.revPerm.toEmbedding
  hF := (board_antiT D.hF D.h0F D.hlastF).1
  hH := (board_antiT D.hH D.h0H D.hlastH).1
  h0F := (board_antiT D.hF D.h0F D.hlastF).2.1
  h0H := (board_antiT D.hH D.h0H D.hlastH).2.1
  hlastF := (board_antiT D.hF D.h0F D.hlastF).2.2
  hlastH := (board_antiT D.hH D.h0H D.hlastH).2.2
  hχ := by rw [chi_antiT, chi_antiT]; exact D.hχ
  hws := D.hws
  cF1 := D.cG1
  cF2 := D.cG2
  cF0 := D.cG0
  cG1 := by rw [antiT_antiT]; exact D.cF1
  cG2 := by rw [antiT_antiT]; exact D.cF2
  cG0 := by rw [antiT_antiT]; exact D.cF0
  cH1 := D.cK1
  cH2 := D.cK2
  cH0 := D.cK0
  cK1 := by rw [antiT_antiT]; exact D.cH1
  cK2 := by rw [antiT_antiT]; exact D.cH2
  cK0 := by rw [antiT_antiT]; exact D.cH0
  hIp := D.hIm
  hCp := D.hCm
  hIm := by rw [map_rev_map_rev]; exact D.hIp
  hCm := by rw [map_rev_map_rev]; exact D.hCp
  hs1 := D.hs1

/-- **`lem:enter` at the window `s` for the turned boards.** -/
theorem enter_of_data_turn (D : EnterBoardData m w s) : ∃ Y, EnterOut m w s (antiT D.LH) Y :=
  enter_of_data D.turn

/-- **The turn of a transported proper board is the transported proper board of the half-turn.** -/
theorem antiT_castBoard_rotate {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m')
    (h' : Prof.span P.rotate = m') : antiT (castBoard P h) = castBoard P.rotate h' := by
  subst h
  exact (properPaddedInverse_rotate P).symm

/-- **The turned board data of a pair of proper boards is the board data of the half-turned pair.** -/
theorem EnterBoardData.turn_boards {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (D : EnterBoardData (Prof.span PF) w s)
    (hLF : D.LF = Prof.properPaddedInverse PF) (hLH : D.LH = castBoard PH hm) :
    D.turn.LF = castBoard PF.rotate (Domino.span_rotate_eq PF) ∧
      D.turn.LH = castBoard PH.rotate ((Domino.span_rotate_eq PH).trans hm) := by
  refine ⟨?_, ?_⟩
  · show antiT D.LF = _
    rw [hLF]
    exact antiT_castBoard_rotate PF rfl (Domino.span_rotate_eq PF)
  · show antiT D.LH = _
    rw [hLH]
    exact antiT_castBoard_rotate PH hm ((Domino.span_rotate_eq PH).trans hm)

end SkewRestorationClock.Cell
