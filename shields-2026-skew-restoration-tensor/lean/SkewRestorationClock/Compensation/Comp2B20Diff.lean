/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2B20Diff.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bUnique
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# The difference of the two head blocks at the first internal head of the `N = 20b` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

`b20_incl_unique` takes, at the mate `b20Mate` (`p = 3`, `w = 2`, window `s = 3`), the three
entries of `D = B_+ - B_-` (the head blocks of the plus and turned reads): `D[0, 1] ≠ 0`,
`D[0, 2] = 0`, `D[1, 2] ≠ 0`.  The profile `b20Mate` meets `DiffHyps` (`b20Mate_diffHyps`), so the
three entries are those of `diff_hrd`, `diff_hD0`, `diff_hD1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- The mate `b20Mate` has the finite facts that determine `D` at the window `[3, 5]`. -/
theorem b20Mate_diffHyps : DiffHyps b20Mate := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  obtain ⟨c3, -, c6, c18, t3, -, t6⟩ := b20Mate_cuts
  refine ⟨by omega, c3, c6, t3, t6, ?_, b20Mate_corner_zero.1, b20Mate_corner_zero.2, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Prof.span b20Mate - 2 = 18 by omega]; exact c18
  · simp [b20Mate_rows]
  · rw [show Prof.span b20Mate - 4 = 16 by omega]; simp [b20Mate_rows]
  · simp [b20Mate_cols]
  · simp [b20Mate_rows]
  · intro i hi hne
    rw [b20Mate_rows] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  · rw [show Prof.span b20Mate - 4 = 16 by omega]; simp [b20Mate_cols]
  · rw [show Prof.span b20Mate - 3 = 17 by omega]; simp [b20Mate_rows]
  · intro i hi hne
    rw [b20Mate_rows] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega

/-- **`hrd` of `b20_incl_unique`**: `D[0, 1] ≠ 0`. -/
theorem b20_hrd (hm : Prof.span b20Mate = Prof.span b20Partner) :
    (Operators.blk (projOp (Prof.span b20Partner) (b20LH hm) jtSeries) 3 3 (2 + 1) 0 -
      Operators.blk (projOp (Prof.span b20Partner) (antiT (b20LH hm)) jtSeries) 3 3 (2 + 1) 0)
        ⟨1, by omega⟩ ≠ 0 :=
  diff_hrd b20Mate_diffHyps hm

/-- **`hD0` of `b20_incl_unique`**: `D[0, 2] = 0`. -/
theorem b20_hD0 (hm : Prof.span b20Mate = Prof.span b20Partner) :
    ∀ i : Fin (2 + 1), (i : ℕ) < 2 - 1 →
      (Operators.blk (projOp (Prof.span b20Partner) (b20LH hm) jtSeries) 3 3 (2 + 1) -
        Operators.blk (projOp (Prof.span b20Partner) (antiT (b20LH hm)) jtSeries) 3 3 (2 + 1))
          i (Fin.last 2) = 0 :=
  diff_hD0 b20Mate_diffHyps hm

/-- **`hD1` of `b20_incl_unique`**: `D[1, 2] ≠ 0`. -/
theorem b20_hD1 (hm : Prof.span b20Mate = Prof.span b20Partner) :
    (Operators.blk (projOp (Prof.span b20Partner) (b20LH hm) jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Partner) (antiT (b20LH hm)) jtSeries) 3 3 (2 + 1))
        ⟨2 - 1, by omega⟩ (Fin.last 2) ≠ 0 :=
  diff_hD1 b20Mate_diffHyps hm

/-- **The entries of `D = B_+ - B_-` at the first internal head of the mate.** -/
theorem b20Mate_D :
    (Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
        jtSeries) 3 3 (2 + 1)) 0 1 =
      -Operators.ext (Prof.properPaddedInverse b20Mate) 16 17 ∧
    (Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
        jtSeries) 3 3 (2 + 1)) 0 2 = 0 ∧
    (Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
        jtSeries) 3 3 (2 + 1)) 1 2 =
      Operators.ext (Prof.properPaddedInverse b20Mate) 4 5 := by
  have h := diff_entries b20Mate_diffHyps
  have e1 : Prof.span b20Mate - 4 = 16 := by rw [b20Mate_span]
  have e2 : Prof.span b20Mate - 3 = 17 := by rw [b20Mate_span]
  rw [e1, e2] at h
  exact h

/-- `L[4, 5] h_1 = 1` for the mate. -/
theorem b20Mate_diag_45 :
    Operators.ext (Prof.properPaddedInverse b20Mate) 4 5 * coeff 1 jtSeries = 1 :=
  b20Mate_diffHyps.diag45

/-- `L[16, 17] h_1 = 1` for the mate. -/
theorem b20Mate_diag_1617 :
    Operators.ext (Prof.properPaddedInverse b20Mate) 16 17 * coeff 1 jtSeries = 1 := by
  have h := b20Mate_diffHyps.diagM
  have e1 : Prof.span b20Mate - 4 = 16 := by rw [b20Mate_span]
  have e2 : Prof.span b20Mate - 3 = 17 := by rw [b20Mate_span]
  rw [e1, e2] at h
  exact h

theorem b20Mate_ext_1617_ne : Operators.ext (Prof.properPaddedInverse b20Mate) 16 17 ≠ 0 :=
  left_ne_zero_of_mul_eq_one b20Mate_diag_1617

theorem b20Mate_ext_45_ne : Operators.ext (Prof.properPaddedInverse b20Mate) 4 5 ≠ 0 :=
  left_ne_zero_of_mul_eq_one b20Mate_diag_45

end SkewRestorationClock.Cell
