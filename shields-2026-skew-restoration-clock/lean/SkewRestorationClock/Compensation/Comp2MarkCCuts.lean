/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2UniqueEndMarkC
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.Tied2Hsep

/-!
# The cuts of the chart `(markC, outer215)` at the thin heads, for every mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`, `prop:spanning`) at the chart `(markC, outer215)` (pitch `2`, width `1`,
span `11`, internal windows `2, 4, 6, 8`).

* `profileC`: the profile of the parent, `chartC.parent = translate (-3, -6) profileC.cells`.
* `markC_mate_cuts`: every profile `PH` with the Schur function of `profileC` has cuts at `3` and
  `9` in the plain and in the turned reading, hence the corner of the head block at the windows `2`
  and `8` vanishes in both readings (`markC_mate_corners`).
* `markC_heights_middle`: the heights at the positions `4, 6` are `2`, so the cuts of
  `four_cuts_of_heights` are not available at `5` and `7`; at the internal windows `4` and `6` one
  reading of the source has a nonzero corner (a spanning head), and `outer215` is not a ribbon
  (`outer215_not_ribbon`).  The nonspanning chain of `lem:unique-end` over all internal heads
  therefore does not apply to this chart.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino

/-- The profile of the parent of `chartC`: rows `1, 2, 2, 3, 4, 2`, overlaps minus one
`0, 0, 1, 2, 0`. -/
def profileC : Profile 5 where
  r := ![1, 2, 2, 3, 4, 2]
  g := ![0, 0, 1, 2, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem profileC_span : Prof.span profileC = 11 := by decide +kernel

theorem chartC_parent : chartC.parent = translate (-3, -6) profileC.cells := by
  decide +kernel

theorem chartC_isChartOf : chartC.IsChartOf chartC.parent := ⟨(0, 0), by decide +kernel⟩

/-- **Cuts at `3` and `9` for every mate** of the source. -/
theorem markC_mate_cuts {r' : ℕ} (PH : Profile (r' + 1)) (hS : profileC.schur = PH.schur)
    (hm : Prof.span PH = Prof.span profileC) :
    ∀ q, (q = 3 ∨ q = 9) →
      (IsCut (Prof.properPaddedInverse profileC) q ∧
          IsCut (antiT (Prof.properPaddedInverse profileC)) q) ∧
        (IsCut (hm ▸ Prof.properPaddedInverse PH) q ∧
          IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) q) := by
  intro q hq
  rcases hq with rfl | rfl
  · exact four_cuts_of_heights profileC PH hS hm (q := 3) (by omega)
      (by rw [profileC_span]; omega) (by decide +kernel)
      (by rw [profileC_span]; decide +kernel)
  · exact four_cuts_of_heights profileC PH hS hm (q := 9) (by omega)
      (by rw [profileC_span]; omega) (by decide +kernel)
      (by rw [profileC_span]; decide +kernel)

/-- **The corner of the head block at the windows `2` and `8` vanishes** in both readings of the
source and of every mate. -/
theorem markC_mate_corners {r' : ℕ} (PH : Profile (r' + 1)) (hS : profileC.schur = PH.schur)
    (hm : Prof.span PH = Prof.span profileC) :
    ∀ t, (t = 1 ∨ t = 4) →
      (blk (Prof.properPaddedInverse profileC) (t * 2) (t * 2) (1 + 1) 0 (Fin.last 1) = 0 ∧
        blk (antiT (Prof.properPaddedInverse profileC)) (t * 2) (t * 2) (1 + 1) 0 (Fin.last 1) =
          0) ∧
      (blk (hm ▸ Prof.properPaddedInverse PH) (t * 2) (t * 2) (1 + 1) 0 (Fin.last 1) = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 2) (t * 2) (1 + 1) 0 (Fin.last 1) =
          0) := by
  intro t ht
  rcases ht with rfl | rfl
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := markC_mate_cuts PH hS hm 3 (Or.inl rfl)
    exact ⟨⟨blk_corner_zero_of_cut _ a (by omega) (by omega),
      blk_corner_zero_of_cut _ b (by omega) (by omega)⟩,
      ⟨blk_corner_zero_of_cut _ c (by omega) (by omega),
        blk_corner_zero_of_cut _ d (by omega) (by omega)⟩⟩
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := markC_mate_cuts PH hS hm 9 (Or.inr rfl)
    exact ⟨⟨blk_corner_zero_of_cut _ a (by omega) (by omega),
      blk_corner_zero_of_cut _ b (by omega) (by omega)⟩,
      ⟨blk_corner_zero_of_cut _ c (by omega) (by omega),
        blk_corner_zero_of_cut _ d (by omega) (by omega)⟩⟩

/-- **The heights at the middle positions are `2`**: no cut of `four_cuts_of_heights` at `5`
or `7`. -/
theorem markC_heights_middle :
    heightB profileC.cells 4 = 2 ∧ heightB profileC.cells 6 = 2 := by
  constructor <;> decide +kernel

/-- **`outer215` is not a ribbon**, so the ribbon-outer chain `unique_end_loss_chart_unit` does not
apply to `chartC`. -/
theorem outer215_not_ribbon : ¬ IsRibbon outer215 := by
  unfold IsRibbon
  decide +kernel

end SkewRestorationClock.Compensation
