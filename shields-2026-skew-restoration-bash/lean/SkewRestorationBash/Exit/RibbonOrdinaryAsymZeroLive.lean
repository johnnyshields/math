/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorDiff
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPoleRow

/-!
# The zero minor minus the live board is rank one

For a live board with inverse `D`, the embedded negative inverse of the minor with row `t_s`
deleted, minus that of the whole board, is an embedded rank-one matrix whose row factor is the row
`bot` of `D`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι s K : Type*} [DecidableEq ι] [Fintype ι] [Fintype s] [DecidableEq s] [Field K]

theorem embedded_neg (rows cols : s ↪ ι) (B : Matrix s s K) :
    embeddedNegativeInverse rows cols (-B) = -embeddedNegativeInverse rows cols B := by
  unfold embeddedNegativeInverse
  simp [Matrix.mul_neg, Matrix.neg_mul]

theorem embedded_add (rows cols : s ↪ ι) (B₁ B₂ : Matrix s s K) :
    embeddedNegativeInverse rows cols (B₁ + B₂) =
      embeddedNegativeInverse rows cols B₁ + embeddedNegativeInverse rows cols B₂ := by
  unfold embeddedNegativeInverse
  rw [Matrix.mul_add, Matrix.add_mul]
  abel

/-- The zero minor minus the live board: an embedded rank-one matrix with row factor `D bot ·`. -/
theorem embedded_zero_minus_live (rows cols : s ↪ ι) (A D : Matrix s s K) (hAD : A * D = 1)
    (hDA : D * A = 1) (top bot t : s) (hc : D bot top ≠ 0) (ht : D bot t ≠ 0) :
    embeddedNegativeInverse (rowsWithout rows t) (colsWithout cols bot) (minorInverse D t bot) -
        embeddedNegativeInverse rows cols D =
      embeddedNegativeInverse rows cols (Matrix.vecMulVec
        (fun j => -(((D bot t)⁻¹ * D j t - (D bot top)⁻¹ * D j top) +
          poleCol top bot A (minorInverse D top bot) j)) (fun i => D bot i)) := by
  have hdiff := embedded_minor_difference rows cols D top t bot hc ht
  have hD : D = extendZero top bot (minorInverse D top bot) +
      Matrix.vecMulVec (poleCol top bot A (minorInverse D top bot)) (fun i => D bot i) := by
    ext j i
    have h := inverse_decomp A D hAD hDA top bot hc j i
    rw [poleRow_eq_border_row A D hAD top bot hc i] at h
    have e : D bot top * (poleCol top bot A (minorInverse D top bot) j *
        ((D bot top)⁻¹ * D bot i)) =
        poleCol top bot A (minorInverse D top bot) j * D bot i := by
      field_simp
    rw [e] at h
    rw [Matrix.add_apply, Matrix.vecMulVec_apply]
    exact h
  have hE : embeddedNegativeInverse rows cols D =
      embeddedNegativeInverse (rowsWithout rows top) (colsWithout cols bot)
        (minorInverse D top bot) +
      embeddedNegativeInverse rows cols (Matrix.vecMulVec
        (poleCol top bot A (minorInverse D top bot)) (fun i => D bot i)) := by
    conv_lhs => rw [hD]
    rw [embedded_add, embed_extendZero]
  have hv : (Matrix.vecMulVec (fun j => -(((D bot t)⁻¹ * D j t - (D bot top)⁻¹ * D j top) +
          poleCol top bot A (minorInverse D top bot) j)) (fun i => D bot i)) =
      -(Matrix.vecMulVec (fun j => (D bot t)⁻¹ * D j t - (D bot top)⁻¹ * D j top)
        (fun i => D bot i)) -
      Matrix.vecMulVec (poleCol top bot A (minorInverse D top bot)) (fun i => D bot i) := by
    ext j i
    simp only [Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  rw [hv, ← embedded_sub, embedded_neg, hE]
  rw [← hdiff]
  abel

end SkewRestorationBash
