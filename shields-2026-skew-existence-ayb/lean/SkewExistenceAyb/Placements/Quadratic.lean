/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Board

/-!
# The quadratic part by grades

`eq:padded-arms`: the quadratic part of `eq:ordered` is a sum over pairs of arms whose grades add
to `e - T`.  Hence two placements with the same arms have the same quadratic part.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb

variable {K : Type*} [CommRing K]

namespace Board

variable (B : Board K)

/-- One convolution of the difference with itself, by grades. -/
theorem sum_eq_arms {a b k m : ℕ} (h : a + b + k + 2 * B.e = 2 * B.l + m) :
    ∑ p ∈ Finset.range (k + 1), B.X a p * B.X (k - p) b
      = -∑ u ∈ Finset.range (m + 1), B.arm u a * B.arm (m - u) b := by
  rw [← Finset.sum_neg_distrib]
  have nz : ∀ p, p ≤ k → B.X a p * B.X (k - p) b ≠ 0 →
      B.l ≤ a + p + B.e ∧ B.l ≤ (k - p) + b + B.e := by
    intro p _ hne
    constructor
    · by_contra c
      exact hne (by rw [B.reach a p (by omega), zero_mul])
    · by_contra c
      exact hne (by rw [B.reach (k - p) b (by omega), mul_zero])
  have val : ∀ p, p ≤ k → B.l ≤ a + p + B.e → B.l ≤ (k - p) + b + B.e →
      B.X a p * B.X (k - p) b
        = -(B.arm (a + p + B.e - B.l) a * B.arm (m - (a + p + B.e - B.l)) b) := by
    intro p hp h1 h2
    unfold arm armF
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show B.l + (a + p + B.e - B.l) - B.e - a = p by omega,
      show B.l + (m - (a + p + B.e - B.l)) - B.e - b = k - p by omega, B.skew b (k - p)]
    ring
  refine Finset.sum_bij_ne_zero (fun p _ _ => a + p + B.e - B.l) (fun p hp hne => ?_)
    (fun p hp hne q hq hne' e => ?_) (fun u hu hne => ?_) (fun p hp hne => ?_)
  · have hp' := Finset.mem_range.1 hp
    have := nz p (by omega) hne
    exact Finset.mem_range.2 (by omega)
  · have hp' := Finset.mem_range.1 hp
    have hq' := Finset.mem_range.1 hq
    have := nz p (by omega) hne
    have := nz q (by omega) hne'
    omega
  · have hu' := Finset.mem_range.1 hu
    have h1 : a + B.e ≤ B.l + u := by
      by_contra c
      refine hne ?_
      rw [arm, armF, ite_eq_right c, zero_mul, neg_zero]
    have h2 : b + B.e ≤ B.l + (m - u) := by
      by_contra c
      refine hne ?_
      rw [show B.arm (m - u) b = 0 by rw [arm, armF, ite_eq_right c], mul_zero, neg_zero]
    have hp : B.l + u - B.e - a ≤ k := by omega
    have e1 : a + (B.l + u - B.e - a) + B.e - B.l = u := by omega
    have v := val _ hp (by omega) (by omega)
    rw [e1] at v
    exact ⟨B.l + u - B.e - a, Finset.mem_range.2 (by omega), by rw [v]; exact hne, e1⟩
  · have hp' := Finset.mem_range.1 hp
    obtain ⟨h1, h2⟩ := nz p (by omega) hne
    exact val p (by omega) h1 h2

/-- **The quadratic part by grades.** -/
theorem quadPart_eq_arms {a b k m : ℕ} (h : a + b + k + 2 * B.e = 2 * B.l + m) :
    quadPart B.X a b k = -∑ u ∈ Finset.range (m + 1),
      (B.arm u a * B.arm (m - u) b + B.arm u a * B.arm (m - u) k
        + B.arm u b * B.arm (m - u) k) := by
  have h3 : ∑ p ∈ Finset.range (a + 1), B.X (a - p) k * B.X p b
      = -∑ p ∈ Finset.range (a + 1), B.X b p * B.X (a - p) k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [B.skew p b]
    ring
  unfold quadPart
  rw [B.sum_eq_arms h, B.sum_eq_arms (b := k) (k := b) (m := m) (by omega), h3,
    B.sum_eq_arms (a := b) (b := k) (k := a) (m := m) (by omega)]
  simp only [Finset.sum_add_distrib]
  ring

end Board

end SkewExistenceAyb.Placements
