/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkWindow

/-!
# The corner of a gauge-conjugated matrix

A lower triangular unit Toeplitz gauge does not change the upper right corner entry.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- The upper right corner entry is unchanged by the unit lower triangular gauge. -/
theorem normalizedInverse_corner {K : Type*} [CommRing K] {a : ℕ → K} (ha : a 0 = 1) (w : ℕ)
    (U : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) ha) U 0 (Fin.last w) = U 0 (Fin.last w) := by
  change (Shields.toeplitzLower (Shields.recipCoeff a) (w + 1) * U *
    Shields.toeplitzLower a (w + 1)) 0 (Fin.last w) = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [Shields.toeplitzLower_apply, ha]
    · intro c _ hc
      have : ¬ c.val ≤ (0 : Fin (w + 1)).val := fun h => hc (Fin.ext (by simpa using h))
      rw [Shields.toeplitzLower_apply, if_neg this, zero_mul]
    · simp
  · intro b _ hb
    have : ¬ (Fin.last w).val ≤ b.val := fun h =>
      hb (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp b.isLt) h))
    simp only [Shields.toeplitzLower_apply, if_neg this, mul_zero]
  · simp

end SkewRestorationBash
