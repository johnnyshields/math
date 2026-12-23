/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryStrideProjection
import SkewRestorationBash.PathEnergy


/-!
# Traces against a rank-one first-row correction

The trace of \(T\,(u\otimes v)\,M\) is \(v\cdot M(Tu)\); the shift sends the first basis
vector to the basis vector at its offset; and a dot product against a column supported on one
side of a position and a vector supported on the other picks out the diagonal entry.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [CommRing K] {n : ℕ}

theorem trace_mul_vecMulVec_mul (T M : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    Matrix.trace (T * Matrix.vecMulVec u v * M) = v ⬝ᵥ (M *ᵥ (T *ᵥ u)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    Matrix.dotProduct_mulVec, dotProduct_comm]

theorem shift_mulVec_first {q : ℕ} (hq : q < n) :
    ordinaryStrideShift K n q *ᵥ (Pi.single (⟨0, by omega⟩ : Fin n) (1 : K)) =
      Pi.single (⟨q, hq⟩ : Fin n) (1 : K) := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [ordinaryStrideShift, Pi.single_apply, Fin.ext_iff]

theorem dot_mulVec_single_support (y : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (q : Fin n)
    (hy : ∀ k, q < k → y k = 0) (hM : ∀ k, k < q → M k q = 0) :
    y ⬝ᵥ (M *ᵥ Pi.single q (1 : K)) = y q * M q q := by
  rw [Matrix.mulVec_single_one]
  unfold dotProduct
  rw [Finset.sum_eq_single q]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · simp [hM k h]
    · simp [hy k h]
  · simp

end SkewRestorationBash
