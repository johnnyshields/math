/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkSplit

/-!
# Two minors of one board with a common deleted column

Deleting the row `t₁`, respectively `t₂`, and the column `bot` of an invertible board, the
embedded negative inverses of the two minors differ by an embedded rank-one matrix built from the
column `t₁`, `t₂` and the row `bot` of the inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι s K : Type*} [DecidableEq ι] [Fintype ι] [Fintype s] [DecidableEq s] [Field K]

/-- The inverse of the minor of an invertible board is the Schur complement of the inverse
(`minorInverse`); this is the two-sided inverse statement. -/
theorem inverse_minor_eq_schur (A D : Matrix s s K) (hAD : A * D = 1) (hDA : D * A = 1)
    (top bot : s) (hc : D bot top ≠ 0) :
    minorOf A top bot * minorInverse D top bot = 1 ∧
      minorInverse D top bot * minorOf A top bot = 1 :=
  minorOf_mul_minorInverse A D hAD hDA top bot hc

/-- The extension by zero of a minor inverse is the Schur complement formula on all indices. -/
theorem extendZero_minorInverse (D : Matrix s s K) (top bot : s) (hc : D bot top ≠ 0) :
    extendZero top bot (minorInverse D top bot) =
      Matrix.of fun j i => D j i - (D bot top)⁻¹ * (D j top * D bot i) := by
  ext j i
  by_cases hj : j = bot
  · subst hj
    simp [extendZero, hc]
  · by_cases hi : i = top
    · subst hi
      simp [extendZero, hc]
      field_simp
      ring
    · simp [extendZero, hj, hi, minorInverse]

/-- The embedded negative inverse is additive in the inverse matrix. -/
theorem embedded_sub (rows cols : s ↪ ι) (B₁ B₂ : Matrix s s K) :
    embeddedNegativeInverse rows cols B₁ - embeddedNegativeInverse rows cols B₂ =
      embeddedNegativeInverse rows cols (B₁ - B₂) := by
  unfold embeddedNegativeInverse
  rw [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Two minors of one board with the same deleted column: the difference of their embedded
negative inverses is an embedded rank-one matrix. -/
theorem embedded_minor_difference (rows cols : s ↪ ι) (N : Matrix s s K) (t₁ t₂ bot : s)
    (h₁ : N bot t₁ ≠ 0) (h₂ : N bot t₂ ≠ 0) :
    embeddedNegativeInverse (rowsWithout rows t₁) (colsWithout cols bot)
        (minorInverse N t₁ bot) -
      embeddedNegativeInverse (rowsWithout rows t₂) (colsWithout cols bot)
        (minorInverse N t₂ bot) =
    embeddedNegativeInverse rows cols (Matrix.vecMulVec
      (fun j => (N bot t₂)⁻¹ * N j t₂ - (N bot t₁)⁻¹ * N j t₁) (fun i => N bot i)) := by
  rw [embed_extendZero, embed_extendZero, embedded_sub, extendZero_minorInverse N t₁ bot h₁,
    extendZero_minorInverse N t₂ bot h₂]
  congr 1
  ext j i
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
  ring

end SkewRestorationBash
