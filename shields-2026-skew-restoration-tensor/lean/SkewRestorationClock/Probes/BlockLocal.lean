/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/BlockLocal.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.StripTransport
import Mathlib.Tactic.NoncommRing

/-!
# The motion expression localizes to a window between two cuts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): "On each whole large interval ... principal blocks".

If `P` has cuts at `b` and `b + L` (no entry from a row before the cut to a column from the cut), the
principal block on `[b, b + L)` of `M_g P - P M_g + P M_f (1 - P)` is the same expression in the
principal blocks of `M_g`, `M_f`, `P`, with the same series `g`, `f` (`blk_motion_local`).  The series
`g = P f` stays that of the whole matrix: it is not the series of the block.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

theorem ext_mulMat_mul_zero_of_cut (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (f : K⟦X⟧) {b L : ℕ}
    (c2 : ∀ k l, k < b + L → b + L ≤ l → ext P k l = 0) (i k : ℕ) (hi : i < L) (hk : b + L ≤ k) :
    ext (P * mulMat m f) (b + i) k = 0 := by
  rw [ext_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : b + L ≤ q
  · rw [c2 (b + i) q (by omega) hq, zero_mul]
  · rw [ext_mulMat, if_neg (fun h => by omega), mul_zero]

/-- **Localization of the motion expression to a window between two cuts.** -/
theorem blk_motion_local (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g f : K⟦X⟧) {b L : ℕ}
    (hb : b + L ≤ m + 1) (c1 : ∀ k l, k < b → b ≤ l → ext P k l = 0)
    (c2 : ∀ k l, k < b + L → b + L ≤ l → ext P k l = 0) :
    blk (mulMat m g * P - P * mulMat m g + P * mulMat m f * (1 - P)) b b L =
      blk (mulMat m g) b b L * blk P b b L - blk P b b L * blk (mulMat m g) b b L +
        blk P b b L * blk (mulMat m f) b b L * (1 - blk P b b L) := by
  have hT : ∀ h : K⟦X⟧, blk (mulMat m h * P) b b L = blk (mulMat m h) b b L * blk P b b L := by
    intro h
    refine block_mul _ _ _ _ _ _ hb fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [c1 k (b + j) hk (by omega), mul_zero]
    · rw [ext_mulMat, if_neg (fun h' => by omega), zero_mul]
  have hR : ∀ h : K⟦X⟧, blk (P * mulMat m h) b b L = blk P b b L * blk (mulMat m h) b b L := by
    intro h
    refine block_mul _ _ _ _ _ _ hb fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [ext_mulMat, if_neg (fun h' => by omega), mul_zero]
    · rw [c2 (b + i) k (by omega) hk, zero_mul]
  have hRP : blk (P * mulMat m f * P) b b L = blk (P * mulMat m f) b b L * blk P b b L := by
    refine block_mul _ _ _ _ _ _ hb fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [c1 k (b + j) hk (by omega), mul_zero]
    · rw [ext_mulMat_mul_zero_of_cut P f c2 i k i.2 hk, zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, blk_add, blk_sub, blk_sub, hT, hR, hRP, hR]
  noncomm_ring

end SkewRestorationClock.Operators
