/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjFromCorner.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.Tied2Conj
import SkewRestorationClock.Operators.SpanHeadIncl

/-!
# A spanning window excludes the degenerate conjugates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): a head with a positive component from `0` to `w` has a position of
positive height inside the window.

`conj_of_corner`: if the window block of the mate board at `[a, a + w]`, `w > 0`, has a nonzero
corner, neither `PF` nor `PH` has `conjN = 0`.  A cut of the board at `a + w` makes the corner
`L_{a, a + w}` zero (`corner_zero_of_cut`); `conjN P = 0` makes every height of the word of `P`
equal to
`1` (`heightB_eq_one_of_conjN_zero`), so the boards of `P` are cut everywhere
(`mate_cuts_of_balanced`), and for `PF` the cuts of both source readings transfer to the mate
(`isCut_transfer`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem corner_zero_of_cut {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (h : IsCut L (a + w)) :
    blk L a a (w + 1) 0 (Fin.last w) = 0 := by
  rw [blk_apply_win L hw]
  have := h a (a + w) (by omega) le_rfl
  unfold Operators.ext at this
  rw [dif_pos ⟨by omega, by omega⟩] at this
  simpa [winEmb] using this

theorem conj_of_corner {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {a w : ℕ} (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ Prof.span PF + 1)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0) :
    (∃ s, conjN PF = s + 1) ∧ (∃ s, conjN PH = s + 1) := by
  have hq1 : 1 ≤ a + w := by omega
  have hq : a + w ≤ Prof.span PF := by omega
  refine ⟨?_, ?_⟩
  · cases hc : conjN PF with
    | succ s => exact ⟨s, rfl⟩
    | zero =>
      exfalso
      obtain ⟨c1, c2⟩ := mate_cuts_of_balanced PF (rfl : Prof.span PF = Prof.span PF) hq1 hq
        (heightB_eq_one_of_conjN_zero PF hc (by omega))
        (heightB_eq_one_of_conjN_zero PF hc (by omega))
      obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, -⟩ := span_head_boards PF PH hS hm
      obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
      obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
      obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
      exact hcorner (corner_zero_of_cut hw0 hw (isCut_transfer hF hH h0F h0H hlF hlH hχ c1 c2).1)
  · cases hc : conjN PH with
    | succ s => exact ⟨s, rfl⟩
    | zero =>
      exfalso
      obtain ⟨c1, -⟩ := mate_cuts_of_balanced PH hm hq1 hq
        (heightB_eq_one_of_conjN_zero PH hc (by omega))
        (heightB_eq_one_of_conjN_zero PH hc (by omega))
      exact hcorner (corner_zero_of_cut hw0 hw c1)

end SkewRestorationClock.Operators
