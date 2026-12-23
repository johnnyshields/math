/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroLive
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkLower

/-!
# The normalized zero minus live band is a conjugated rank-one matrix
-/

open scoped Matrix

namespace SkewRestorationBash

variable {s K : Type*} [Fintype s] [DecidableEq s] [Field K] {w : ℕ}

/-- Conjugation by the gauge commutes with subtraction. -/
theorem normalizedInverse_sub' (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    normalizedInverse G (X - Y) = normalizedInverse G X - normalizedInverse G Y := by
  simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]

/-- The normalized embedded inverse of the zero minor minus that of the live board, as the
conjugation of an embedded rank-one matrix. -/
theorem normalized_zero_minus_live (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (rows cols : s ↪ Fin (w + 1)) (A D : Matrix s s K) (hAD : A * D = 1) (hDA : D * A = 1)
    (top bot t : s) (hc : D bot top ≠ 0) (ht : D bot t ≠ 0) :
    normalizedInverse G (embeddedNegativeInverse (rowsWithout rows t) (colsWithout cols bot)
        (minorInverse D t bot)) -
      normalizedInverse G (embeddedNegativeInverse rows cols D) =
    normalizedInverse G (embeddedNegativeInverse rows cols (Matrix.vecMulVec
      (fun j => -(((D bot t)⁻¹ * D j t - (D bot top)⁻¹ * D j top) +
        poleCol top bot A (minorInverse D top bot) j)) (fun i => D bot i))) := by
  rw [← normalizedInverse_sub', embedded_zero_minus_live rows cols A D hAD hDA top bot t hc ht]

/-- The zero minor minus the live board, in closed form: an embedded rank-one matrix whose
column is the column `t` of the inverse over its corner, and whose row is the row `bot`. -/
theorem embedded_zero_minus_live_closed {ι : Type*} [DecidableEq ι] [Fintype ι]
    (rows cols : s ↪ ι) (D : Matrix s s K) (bot t : s) (ht : D bot t ≠ 0) :
    embeddedNegativeInverse (rowsWithout rows t) (colsWithout cols bot) (minorInverse D t bot) -
        embeddedNegativeInverse rows cols D =
      embeddedNegativeInverse rows cols (Matrix.vecMulVec (fun j => -((D bot t)⁻¹ * D j t))
        (fun i => D bot i)) := by
  rw [embed_extendZero, embedded_sub, extendZero_minorInverse D t bot ht]
  congr 1
  ext j i
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
  ring

/-- The normalized form of `embedded_zero_minus_live_closed`. -/
theorem normalized_zero_minus_live_closed (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (rows cols : s ↪ Fin (w + 1)) (D : Matrix s s K) (bot t : s) (ht : D bot t ≠ 0) :
    normalizedInverse G (embeddedNegativeInverse (rowsWithout rows t) (colsWithout cols bot)
        (minorInverse D t bot)) -
      normalizedInverse G (embeddedNegativeInverse rows cols D) =
    normalizedInverse G (embeddedNegativeInverse rows cols (Matrix.vecMulVec
      (fun j => -((D bot t)⁻¹ * D j t)) (fun i => D bot i))) := by
  rw [← normalizedInverse_sub', embedded_zero_minus_live_closed rows cols D bot t ht]

end SkewRestorationBash
