/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FlagReconstruction
import SkewRestorationBash.Exit.TerminalBlockSolveUnique
import SkewRestorationBash.ContactFunctional

/-!
# The embedded negative inverse solves the flag equations

For `rows, cols : Fin n ↪ Fin N` and `B` the two-sided inverse of the retained block
`H.submatrix rows cols`, the embedded negative inverse `P` is supported on
`range cols × range rows`, satisfies `H P = -1` on the rows of `range rows`, and `P H = -1` on the
columns of `range cols`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {n N : ℕ}

/-- The embedded negative inverse is supported on `range cols × range rows`. -/
theorem embedded_support (rows cols : Fin n ↪ Fin N) (B : Matrix (Fin n) (Fin n) K) (x y : Fin N)
    (h : embeddedNegativeInverse rows cols B x y ≠ 0) :
    x ∈ Set.range cols ∧ y ∈ Set.range rows := by
  rw [embedded_apply_sum] at h
  by_contra hno
  apply h
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => ?_
  by_cases hx : cols c = x
  · by_cases hy : rows r = y
    · exact absurd ⟨⟨c, hx⟩, ⟨r, hy⟩⟩ hno
    · simp [hy]
  · simp [hx]

/-- `H P = -1` on the retained rows. -/
theorem embedded_rows_solve (rows cols : Fin n ↪ Fin N) (H : Matrix (Fin N) (Fin N) K)
    (B : Matrix (Fin n) (Fin n) K) (hAB : H.submatrix rows cols * B = 1) (i : Fin n) (j : Fin N) :
    (H * embeddedNegativeInverse rows cols B) (rows i) j =
      -(1 : Matrix (Fin N) (Fin N) K) (rows i) j := by
  have h := Contact.embedded_rows_apply rows cols H B hAB (Pi.single j 1) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
  simp only [Matrix.col_apply, Pi.neg_apply] at h
  rw [h]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The transpose of an embedded negative inverse swaps the flag lists. -/
theorem embedded_transpose (rows cols : Fin n ↪ Fin N) (B : Matrix (Fin n) (Fin n) K) :
    (embeddedNegativeInverse rows cols B).transpose =
      embeddedNegativeInverse cols rows B.transpose := by
  rw [embedded_eq', embedded_eq']
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- `P H = -1` on the retained columns. -/
theorem embedded_cols_solve (rows cols : Fin n ↪ Fin N) (H : Matrix (Fin N) (Fin N) K)
    (B : Matrix (Fin n) (Fin n) K) (hBA : B * H.submatrix rows cols = 1) (x : Fin N) (c : Fin n) :
    (embeddedNegativeInverse rows cols B * H) x (cols c) =
      -(1 : Matrix (Fin N) (Fin N) K) x (cols c) := by
  have hT : (H.transpose).submatrix cols rows * B.transpose = 1 := by
    have := congrArg Matrix.transpose hBA
    rw [Matrix.transpose_mul, Matrix.transpose_one] at this
    have e : (H.transpose).submatrix cols rows = (H.submatrix rows cols).transpose := by
      ext a b
      simp
    rw [e]
    exact this
  have h := Contact.embedded_rows_apply cols rows H.transpose B.transpose hT (Pi.single x 1) c
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
  simp only [Matrix.col_apply, Pi.neg_apply] at h
  have h2 : (H.transpose * embeddedNegativeInverse cols rows B.transpose) (cols c) x =
      -(1 : Matrix (Fin N) (Fin N) K) (cols c) x := by
    rw [h]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [← embedded_transpose, ← Matrix.transpose_mul] at h2
  simpa [Matrix.transpose_apply, Matrix.one_apply, eq_comm] using h2

/-- **The embedded negative inverse of a two-sided inverted block solves the flag equations.** -/
theorem embedded_flagSolution (rows cols : Fin n ↪ Fin N) (H : Matrix (Fin N) (Fin N) K)
    (B : Matrix (Fin n) (Fin n) K) (hAB : H.submatrix rows cols * B = 1)
    (hBA : B * H.submatrix rows cols = 1) :
    FlagSolution H (embeddedNegativeInverse rows cols B) (Set.range rows) (Set.range cols) where
  support := fun x y h => embedded_support rows cols B x y h
  rows := by
    rintro r ⟨i, rfl⟩ j
    exact embedded_rows_solve rows cols H B hAB i j
  cols := by
    rintro c ⟨j, rfl⟩ i
    exact embedded_cols_solve rows cols H B hBA i j

end SkewRestorationBash
