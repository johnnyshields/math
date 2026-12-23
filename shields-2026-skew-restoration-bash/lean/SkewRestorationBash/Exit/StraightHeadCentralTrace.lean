/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces against a Toeplitz matrix of a conjugated board inverse

Two trace facts used to pass from the paired inverse identity of the central boards to the rank
and log-derivative identities of `a27central:identities`.  Conjugating the negative inverse of a
board by a lower Toeplitz gauge does not change its trace against a Toeplitz matrix, and the
trace of the negative inverse against the raw matrix is minus the board rank.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- Conjugation by a gauge commuting with `T` does not change the trace against `T`. -/
theorem trace_gauge_conj {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    (U V P T : Matrix n n K) (hVU : V * U = 1) (hVT : V * T = T * V) :
    Matrix.trace (U * P * V * T) = Matrix.trace (P * T) := by
  have h1 : Matrix.trace (U * P * V * T) = Matrix.trace (P * V * T * U) := by
    rw [show U * P * V * T = U * (P * V * T) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm U (P * V * T)]
  rw [h1, Matrix.mul_assoc P V T, hVT, ← Matrix.mul_assoc P T V, Matrix.mul_assoc (P * T) V U,
    hVU, Matrix.mul_one]

/-- The trace of the raw matrix against the complete negative inverse of a board is minus its
rank: `tr (H * P_B) = - |rows|`. -/
theorem trace_raw_mul_physicalInverse {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (H : Matrix ι ι K) (B : OrdinaryGapBoard H) :
    Matrix.trace (H * B.physicalInverse) = -(B.rows.card : K) := by
  classical
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  have h : ∀ i, (H * B.physicalInverse) i i = if i ∈ B.rows then -1 else 0 := by
    intro i
    by_cases hi : i ∈ B.rows
    · rw [B.row_equation hi, ite_eq_left hi]
      simp
    · rw [ite_eq_right hi, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [B.input_absent hi, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp

end SkewRestorationBash
