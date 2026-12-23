/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Energy.lean (border matching and window readout)
import SkewRestorationClock.Operators.Edge
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.SumsOfSquares

/-!
# The energy identity and the sum-of-squares step

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:energy` and the last step of `lem:stationary`).

For commuting `T`, `Z` and blocks `B`, `B'`, with the edge matrix
`E = B' T (1 - B) + Z B - B' Z` of `eq:edge` and the self term `T B (1 - B)`:
`2 tr(T E) - tr(T B T (1-B)) - tr(T B' T (1-B')) = tr(T² ΔB) + tr((T ΔB)²) - 2 tr(T Z ΔB)`
with `ΔB = B' - B` (`energy_identity`).  The first term on the right is linear in `ΔB`.  This is
the algebra behind `eq:energy`; the identification of its left side as a common value on the two
boards uses `lem:paired` and is not in this file.

The last step of `lem:stationary`: for lower triangular `X`, `tr(X²)` is the sum of the squares of
the diagonal (`trace_sq_lowerTriangular`), and in a formally real field the vanishing of a sum of
squares forces each term to vanish (`diag_eq_zero_of_trace_sq_eq_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

section Energy

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The algebraic identity behind `eq:energy`. -/
theorem energy_identity (T Z B B' : Matrix ι ι K) (hTZ : T * Z = Z * T) :
    2 * Matrix.trace (T * (B' * T * (1 - B) + Z * B - B' * Z)) -
        Matrix.trace (T * (B * T * (1 - B))) - Matrix.trace (T * (B' * T * (1 - B'))) =
      Matrix.trace (T * T * (B' - B)) + Matrix.trace ((T * (B' - B)) * (T * (B' - B))) -
        2 * Matrix.trace (T * Z * (B' - B)) := by
  have c1 : Matrix.trace (T * (B' * Z)) = Matrix.trace (T * (Z * B')) := by
    calc Matrix.trace (T * (B' * Z)) = Matrix.trace (Z * (T * B')) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace ((T * Z) * B') := by rw [hTZ, Matrix.mul_assoc]
      _ = Matrix.trace (T * (Z * B')) := by rw [Matrix.mul_assoc]
  have c2 : Matrix.trace (T * (B * (T * B'))) = Matrix.trace (T * (B' * (T * B))) := by
    calc Matrix.trace (T * (B * (T * B'))) = Matrix.trace ((T * B * T) * B') := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (B' * (T * B * T)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((B' * T * B) * T) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (T * (B' * T * B)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (T * (B' * (T * B))) := by simp only [Matrix.mul_assoc]
  have d1 : ∀ X : Matrix ι ι K, Matrix.trace (T * (X * T)) = Matrix.trace (T * (T * X)) := by
    intro X
    calc Matrix.trace (T * (X * T)) = Matrix.trace (T * X * T) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (T * (T * X)) := by
          rw [Matrix.trace_mul_comm (T * X) T, ← Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_assoc, Matrix.trace_add, Matrix.trace_sub]
  have e1 := d1 B
  have e2 := d1 B'
  linear_combination (-2) * c1 + c2 + e2 - e1

/-- For a lower triangular matrix `tr (X²)` is the sum of the squares of the diagonal. -/
theorem trace_sq_lowerTriangular {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (hX : ∀ i j, i < j → X i j = 0) :
    Matrix.trace (X * X) = ∑ i, X i i * X i i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hX k i h, mul_zero]
    · rw [hX i k h, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

end Energy

section SumSq

variable {R : Type*} [CommRing R] [IsFormallyReal R] {ι : Type*}

/-- In a formally real ring a vanishing sum of squares has vanishing terms. -/
theorem eq_zero_of_sum_mul_self_eq_zero (s : Finset ι) (a : ι → R)
    (h : ∑ i ∈ s, a i * a i = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj] at h
    have h1 : a j * a j = 0 :=
      IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _) (IsSumSq.sum_mul_self s a) h
    have h2 : ∑ i ∈ s, a i * a i = 0 :=
      IsFormallyReal.eq_zero_of_add_left (IsSumSq.mul_self _) (IsSumSq.sum_mul_self s a) h
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact IsReduced.eq_zero _ ⟨2, by rw [sq]; exact h1⟩
    · exact ih h2 i hi

end SumSq

section Stationary

variable {K : Type*} [Field K] [IsFormallyReal K]

/-- The last step of `lem:stationary`: if `X` is lower triangular with `tr (X²) = 0` over a
formally real field, its diagonal vanishes. -/
theorem diag_eq_zero_of_trace_sq_eq_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (hX : ∀ i j, i < j → X i j = 0) (h : Matrix.trace (X * X) = 0) : ∀ i, X i i = 0 := by
  rw [trace_sq_lowerTriangular X hX] at h
  exact fun i =>
    eq_zero_of_sum_mul_self_eq_zero Finset.univ (fun i => X i i) h i (Finset.mem_univ i)

end Stationary

end SkewRestorationClock.Operators
