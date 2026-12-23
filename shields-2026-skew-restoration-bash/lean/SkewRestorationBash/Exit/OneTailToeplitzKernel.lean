/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal

/-!
# A Toeplitz multiplier of exact order \(c\) kills only late rows

If a lower Toeplitz matrix whose coefficient sequence has exact order \(c\) multiplies a matrix to
zero, every entry of that matrix in a row \(i\) with \(i+c<n\) vanishes: the product kills precisely
the vectors supported in the last \(c\) degrees.
-/

namespace SkewRestorationBash

open scoped Matrix

theorem toeplitz_mul_eq_zero_support {K : Type*} [Field K] {n m : ℕ} (a : ℕ → K) (c : ℕ)
    (hlow : ∀ k < c, a k = 0) (hc : a c ≠ 0) (E : Matrix (Fin n) (Fin m) K)
    (h : Shields.toeplitzLower a n * E = 0) :
    ∀ (i : Fin n) (j : Fin m), i.val + c < n → E i j = 0 := by
  classical
  intro i
  induction' hi : i.val using Nat.strong_induction_on with t ih generalizing i
  intro j hlt
  have hrow := congrFun (congrFun h ⟨t + c, hlt⟩) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hrow
  rw [Finset.sum_eq_single i] at hrow
  · rw [Shields.toeplitzLower_apply, if_pos (by simp [← hi]), show (t + c) - i.val = c by omega] at hrow
    simpa [hc] using hrow
  · intro l _ hl
    rw [Shields.toeplitzLower_apply]
    by_cases hli : l.val ≤ t + c
    · rw [if_pos (by simpa using hli)]
      rcases lt_or_gt_of_ne (show l.val ≠ i.val from fun e => hl (Fin.ext e)) with hl' | hl'
      · have := ih l.val (by omega) l rfl j (by omega)
        simp [this]
      · have : a (t + c - l.val) = 0 := hlow _ (by omega)
        simp [this]
    · rw [if_neg (by simpa using hli)]; simp
  · simp
