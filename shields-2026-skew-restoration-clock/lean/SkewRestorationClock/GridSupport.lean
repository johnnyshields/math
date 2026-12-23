/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Shields.LinearAlgebra.Matrix.ToeplitzLower
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal

/-!
# Grid-supported coefficient series

A coefficient sequence is supported on the pitch grid when it vanishes at every index that is not a
multiple of the pitch `p`.  Convolution of two grid-supported sequences and the reciprocal of a
grid-supported sequence are grid-supported.

Sorry-free.
-/

namespace SkewRestorationClock

variable {K : Type*} [CommRing K]

/-- The support condition for a series in the original coarse variable. -/
def NativeGridSupported (p : ℕ) (a : ℕ → K) : Prop := ∀ k, ¬ p ∣ k → a k = 0

/-- The actual finite Toeplitz convolution preserves grid support. -/
theorem native_grid_conv_supported {p : ℕ} {a b : ℕ → K}
    (ha : NativeGridSupported p a) (hb : NativeGridSupported p b) :
    NativeGridSupported p (Shields.convCoeff a b) := by
  intro k hk
  unfold Shields.convCoeff
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hd : p ∣ j
  · have hd' : ¬ p ∣ k - j := by
      intro he
      exact hk (by rw [← Nat.sub_add_cancel hjk]; exact dvd_add he hd)
    rw [ha _ hd', zero_mul]
  · rw [hb _ hd, mul_zero]

/-- Forming the actual reciprocal coefficients never introduces a
non-grid coefficient. -/
theorem native_grid_reciprocal_supported {p : ℕ} {a : ℕ → K}
    (ha : NativeGridSupported p a) : NativeGridSupported p (Shields.recipCoeff a) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero => exact (hk (dvd_zero _)).elim
    | succ k =>
      rw [Shields.recipCoeff_succ, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      by_cases hd : p ∣ j
      · have hd' : ¬ p ∣ k + 1 - j := by
          intro he
          exact hk (by rw [← Nat.sub_add_cancel hjk.le]; exact dvd_add he hd)
        rw [ha _ hd', zero_mul]
      · rw [ih j hjk hd, mul_zero]

end SkewRestorationClock
