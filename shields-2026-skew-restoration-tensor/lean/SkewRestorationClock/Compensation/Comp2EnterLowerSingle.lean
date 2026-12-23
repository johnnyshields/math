/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2EnterLowerSingle.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2HeadDevSingleN20
import SkewRestorationClock.Compensation.Comp2GaugeSupportN20
import SkewRestorationClock.Probes.ThinEnter
import SkewRestorationClock.Operators.EnterHyps

/-!
# A vanishing deviation gives the strict lower triangularity of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, exact projections `A + X_i`, `B - X_i` with `X_i[0, w] = 0`) against the input
`EnterDeviationLower` of `Probes.NonribbonThinLower`.

`enterDeviationLower_of_headDev_zero`: if `headDev L p w j = 0` then every `Y` with zero first row
in `B_s - B_0 = e ⊗ row_0 B_s + Y` is zero, so `EnterDeviationLower` holds at the window `s = j p`.
`pairMate_enterDeviationLower` is the instance at the head `j = 1` of the `N = 20` mate, in both
readings.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

theorem enterDeviationLower_of_headDev_zero {m w p j : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hwm : 0 + (w + 1) ≤ m + 1) (hc0 : IsCut L (w + 1)) (hh : headDev L p w j = 0) :
    EnterDeviationLower (m := m) (w := w) (s := j * p) L := by
  intro Y hY heq
  have hD := (headDev_eq_zero_iff L p w j).1 hh
  have hA := proj_blk_first_row_zero (w := w) hL h0 hwm hc0
  have hrow : (blk (projOp m L jtSeries) (j * p) (j * p) (w + 1) -
      blk (projOp m L jtSeries) 0 0 (w + 1)) 0 =
      blk (projOp m L jtSeries) (j * p) (j * p) (w + 1) 0 := by
    ext k; simp [hA k]
  rw [hrow] at hD
  have hY0 : (1 : LambdaField) • Y = 0 := by
    have := heq.symm.trans hD
    simpa using this
  intro i k _
  have : Y = 0 := by simpa using hY0
  simp [this]

theorem pairMate_enterDeviationLower :
    EnterDeviationLower (m := Prof.span pairMate) (w := 2) (s := 1 * 3)
        (Prof.properPaddedInverse pairMate) ∧
      EnterDeviationLower (m := Prof.span pairMate) (w := 2) (s := (6 - 1) * 3)
        (antiT (Prof.properPaddedInverse pairMate)) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have h0 := Prof.properPadded_zero_notMem pairMate
  have hlast := Prof.properPadded_last_notMem pairMate
  obtain ⟨h1, h2⟩ := pairMate_deviations
  refine ⟨enterDeviationLower_of_headDev_zero hL h0 (by rw [hsp]; norm_num)
    pairG_boardCuts.1 h1, ?_⟩
  have hL' := isPaddedInverse_antiT (H := jtSeries) hL
  have h0' : (0 : Fin (Prof.span pairMate + 1)) ∉
      (Finset.univ.image (Prof.properRow pairMate)).map Fin.revPerm.toEmbedding := by
    intro h
    obtain ⟨y, hy, hy0⟩ := Finset.mem_map.mp h
    have : y = Fin.last _ := by
      have := congrArg Fin.rev hy0
      simpa using this
    exact hlast (this ▸ hy)
  exact enterDeviationLower_of_headDev_zero hL' h0' (by rw [hsp]; norm_num) pairG_boardCuts.2 h2

end SkewRestorationClock.Compensation
