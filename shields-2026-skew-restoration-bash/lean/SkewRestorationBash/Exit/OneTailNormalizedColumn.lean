/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EmbeddedInverse
import SkewRestorationBash.PhysicalRawShift

/-!
# The last column of a normalized inverse

A lower triangular unit gauge fixes the last input, and its inverse is lower triangular with unit
diagonal.  So at an output where no earlier output of the last column of \(P\) is nonzero, the
normalized column agrees with \(P\): the gauge cannot mix in earlier outputs.
-/

namespace SkewRestorationBash

open scoped Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

theorem normalizedInverse_last_column (G : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ)
    (hG : ∀ i j : Fin (n + 1), i < j → (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j = 0)
    (hGi : ∀ i j : Fin (n + 1), i < j →
      ((G⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j = 0)
    (hG1 : ∀ i, (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i i = 1)
    (hGi1 : ∀ i, ((G⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) K) i i = 1)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1))
    (hP : ∀ b, b < i → P b (Fin.last n) = 0) :
    normalizedInverse G P i (Fin.last n) = P i (Fin.last n) := by
  classical
  unfold normalizedInverse
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · rw [hG1, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [hGi1, one_mul]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h | h
      · rw [hP b h, mul_zero]
      · rw [hGi i b h, zero_mul]
    · simp
  · intro c _ hc
    rw [hG c (Fin.last n) (lt_of_le_of_ne (Fin.le_last c) hc), mul_zero]
  · simp

theorem normalizedInverse_toeplitzGaugeUnit_last {a : ℕ → K} (ha : a 0 = 1)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1))
    (hP : ∀ b, b < i → P b (Fin.last n) = 0) :
    normalizedInverse (toeplitzGaugeUnit (n + 1) ha) P i (Fin.last n) = P i (Fin.last n) := by
  have hlow : ∀ (f : ℕ → K) (i j : Fin (n + 1)), i < j → Shields.toeplitzLower f (n + 1) i j = 0 :=
    fun f i j h => by
      rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr h)]
  have hdiag : ∀ (f : ℕ → K) (i : Fin (n + 1)), Shields.toeplitzLower f (n + 1) i i = f 0 :=
    fun f i => by rw [Shields.toeplitzLower_apply, if_pos le_rfl, Nat.sub_self]
  refine normalizedInverse_last_column _ ?_ ?_ ?_ ?_ P i hP
  · intro i j h; exact hlow a i j h
  · intro i j h; exact hlow _ i j h
  · intro i; exact (hdiag a i).trans ha
  · intro i; exact (hdiag _ i).trans (Shields.recipCoeff_zero a)

/-- If the first row of \(P\) vanishes, so does the first row of its normalization by a lower
triangular unit Toeplitz gauge. -/
theorem normalizedInverse_toeplitzGaugeUnit_first_row {a : ℕ → K} (ha : a 0 = 1)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hP : ∀ b, P 0 b = 0) (c : Fin (n + 1)) :
    normalizedInverse (toeplitzGaugeUnit (n + 1) ha) P 0 c = 0 := by
  classical
  have hlow : ∀ (f : ℕ → K) (i j : Fin (n + 1)), i < j → Shields.toeplitzLower f (n + 1) i j = 0 :=
    fun f i j h => by
      rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr h)]
  unfold normalizedInverse
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
  intro k _
  by_cases hk : k = 0
  · subst hk; rw [hP, mul_zero]
  · have hlt : (0 : Fin (n + 1)) < k := Fin.pos_iff_ne_zero.mpr hk
    rw [show ((toeplitzGaugeUnit (n + 1) ha)⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) 0 k = 0
      from hlow _ 0 k hlt, zero_mul]

end SkewRestorationBash
