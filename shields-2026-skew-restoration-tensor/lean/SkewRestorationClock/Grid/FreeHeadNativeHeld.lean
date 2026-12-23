/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadNativeHeld.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadNativeFlags
import SkewRestorationClock.Grid.FreeHeadsBetweenN20
import SkewRestorationClock.Grid.FreeHeadsBetweenP4

/-!
# The native free heads at the held pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (free heads) at the free first head
of the `N = 20` pair and of the flipped `p = 4` pair: the head lists are the neutral list `Z_1` of the cap table
whose caps are the lists of the mate at `j = 0` and `j = M`.

`headLists_eq_flags`: the head lists of the closed words are read off the proper flags.  `n20_native`: cap table
`VV` with base `R = {2}`, `C = {0}`, `s = 1`, `t = 0` (as `Compensation.pair_head_lists`, for the words of the mate
profile).  `p4Flip_native`: cap table `HH` with base `R = C = {0, 1}`, `s = 0`, `t = 1`.  The conclusions
`n20_firstHeadBetween_native`, `p4Flip_firstHeadBetween_native` are `FirstHeadBetween` from
`firstHeadBetween_of_native`, with no use of `Cell.pair_hfree`, `Cell.p4_hfree`, the calibration or an initial
inclusion.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  SkewRestorationClock.Cell

/-- **The head lists of the closed words from the proper flags** (for `j p + w ≤ span`). -/
theorem headLists_eq_flags {n : ℕ} (P : Profile n) {p w j : ℕ} (h : j * p + w ≤ Prof.span P) :
    headLists (wordX P.cells) (wordY P.cells) p w j =
      ((Finset.range (w + 1)).filter fun r => j * p + r ∈ profRows P ∨ j * p + r = Prof.span P,
        (Finset.range (w + 1)).filter fun r => j * p + r ∈ profCols P ∨ j * p + r = 0) := by
  unfold headLists
  refine Prod.ext ?_ ?_
  · refine Finset.filter_congr fun r hr => ?_
    rw [Finset.mem_range] at hr
    exact wordX_one_iff P (by omega)
  · refine Finset.filter_congr fun r hr => ?_
    rw [Finset.mem_range] at hr
    exact wordY_one_iff P (by omega)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- **The head `1` of `pairMate` is the neutral list `Z_1`** of the cap table `VV`, `R = {2}`, `C = {0}`. -/
theorem n20_native :
    IsBase .b 1 0 {2} {0} ∧
    headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 0 = slotHead .b 1 0 {2} {0} 0 1 ∧
    headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 6 = slotHead .b 1 0 {2} {0} 1 0 ∧
    headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 1 = slotHead .b 1 0 {2} {0} 1 1 := by
  obtain ⟨h01, -, h11, h10⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  have hsp := pairMate_span
  have hr := congrArg Prod.fst pairMate_flags
  have hc := congrArg Prod.snd pairMate_flags
  simp only at hr hc
  refine ⟨by unfold IsBase; decide, ?_, ?_, ?_⟩
  · rw [headLists_eq_flags pairMate (by omega), hr, hc, h01, hsp]
    all_goals (first | decide | (simp only [mateFlags]; decide))
  · rw [headLists_eq_flags pairMate (by omega), hr, hc, h10, hsp]
    all_goals (first | decide | (simp only [mateFlags]; decide))
  · rw [headLists_eq_flags pairMate (by omega), hr, hc, h11, hsp]
    all_goals (first | decide | (simp only [mateFlags]; decide))

/-- **`FirstHeadBetween` at the free first head of the `N = 20` pair from the native head.** -/
theorem n20_firstHeadBetween_native (hw0 : 0 + (2 + 1) ≤ Prof.span pairMate + 1)
    (hws : 1 * 3 + (2 + 1) ≤ Prof.span pairMate + 1) (hbm : 6 * 3 + 2 = Prof.span pairMate) :
    FirstHeadBetween (Finset.univ.image (Prof.properCol pairMate))
      (Finset.univ.image (Prof.properRow pairMate)) (1 * 3) (6 * 3) 2 hbm hw0 hws := by
  obtain ⟨hb, hI, hT, hX⟩ := n20_native
  exact firstHeadBetween_of_native pairMate (by norm_num) le_rfl (by norm_num) hbm hb hI hT
    (Or.inr hX) hw0 hws

/-- **The head `1` of `p4Src` is the neutral list `Z_1`** of the cap table `HH`, `R = C = {0, 1}`, `s = 0`,
`t = 1`. -/
theorem p4Flip_native :
    IsBase .a 0 1 {0, 1} {0, 1} ∧
    headLists (wordX p4Src.cells) (wordY p4Src.cells) 4 1 0 = slotHead .a 0 1 {0, 1} {0, 1} 0 1 ∧
    headLists (wordX p4Src.cells) (wordY p4Src.cells) 4 1 4 = slotHead .a 0 1 {0, 1} {0, 1} 1 0 ∧
    headLists (wordX p4Src.cells) (wordY p4Src.cells) 4 1 1 = slotHead .a 0 1 {0, 1} {0, 1} 1 1 := by
  obtain ⟨h01, -, h11, h10⟩ :=
    capTable_HH (s := 0) (t := 1) (R := {0, 1}) (C := {0, 1}) (by decide) (by decide)
  have hsp := p4Src_span
  refine ⟨by unfold IsBase; decide, ?_, ?_, ?_⟩
  · rw [headLists_eq_flags p4Src (by omega), p4Src_rows, p4Src_cols, h01, hsp]
    all_goals decide
  · rw [headLists_eq_flags p4Src (by omega), p4Src_rows, p4Src_cols, h10, hsp]
    all_goals decide
  · rw [headLists_eq_flags p4Src (by omega), p4Src_rows, p4Src_cols, h11, hsp]
    all_goals decide

/-- **`FirstHeadBetween` at the free first head of the flipped `p = 4` pair from the native head.** -/
theorem p4Flip_firstHeadBetween_native (hw0 : 0 + (1 + 1) ≤ Prof.span p4Src + 1)
    (hws : 1 * 4 + (1 + 1) ≤ Prof.span p4Src + 1) (hbm : 4 * 4 + 1 = Prof.span p4Src) :
    FirstHeadBetween (Finset.univ.image (Prof.properCol p4Src))
      (Finset.univ.image (Prof.properRow p4Src)) (1 * 4) (4 * 4) 1 hbm hw0 hws := by
  obtain ⟨hb, hI, hT, hX⟩ := p4Flip_native
  exact firstHeadBetween_of_native p4Src (by norm_num) le_rfl (by norm_num) hbm hb hI hT
    (Or.inr hX) hw0 hws

end SkewRestorationClock.Grid
