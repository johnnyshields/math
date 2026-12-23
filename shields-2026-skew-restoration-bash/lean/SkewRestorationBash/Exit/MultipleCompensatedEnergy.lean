/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleOffsetEnergy
import SkewRestorationBash.Exit.MultipleConstRun
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# The energy of a compensated shift is the energy of its leading shift

A tested derivation with a compensator has the Toeplitz matrix `T = T_q + Σ_{r>q} τ_r T_r` on the
crossing: the unit at the driver lag `q`, nothing below it, and the compensating pivots at higher
lags.  For a matrix `Y` with no entry above offset `q` the trace `tr(T Y T Y)` is the sum of the
squares of `(T Y)_{ii} = Y_{i-q,i}`: every higher lag meets a vanishing entry.  So the energy of the
compensated shift equals the energy of the pure shift `T_q`, which is what the greatest-offset
argument consumes.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Compensated

variable {K : Type*} [CommRing K] {d : ℕ}

/-- The rows of `T Y` for `T = T_q + higher lags` and `Y` with nothing above offset `q`. -/
theorem compShift_mul_apply (q : ℕ) (τ : ℕ → K) (hτ0 : ∀ r < q, τ r = 0) (hτq : τ q = 1)
    (Y : Matrix (Fin d) (Fin d) K) (hY : ∀ a b : Fin d, a.val + q < b.val → Y a b = 0)
    (x y : Fin d) (hxy : x.val ≤ y.val) :
    (Shields.toeplitzLower τ d * Y) x y =
      if x.val = y.val ∧ q ≤ x.val then Y ⟨x.val - q, by omega⟩ y else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hc : x.val = y.val ∧ q ≤ x.val
  · have hc' := hc
    rw [ite_eq_left hc]
    obtain ⟨hxy', hq'⟩ := hc
    let k : Fin d := ⟨x.val - q, by omega⟩
    have hkv : k.val = x.val - q := rfl
    rw [Finset.sum_eq_single k]
    · rw [Shields.toeplitzLower_apply, ite_eq_left (by omega)]
      have : x.val - k.val = q := by omega
      rw [this, hτq, one_mul]
    · intro l _ hl
      rw [Shields.toeplitzLower_apply]
      by_cases hlx : l.val ≤ x.val
      · rw [ite_eq_left hlx]
        by_cases hlq : l.val + q ≤ x.val
        · have hlk : l.val < k.val := by
            have : l.val ≠ k.val := fun e => hl (Fin.ext e)
            simp only [k]; omega
          rw [hY l y (by omega), mul_zero]
        · rw [hτ0 _ (by omega), zero_mul]
      · rw [ite_eq_right hlx, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Shields.toeplitzLower_apply]
    by_cases hlx : l.val ≤ x.val
    · rw [ite_eq_left hlx]
      by_cases hlq : l.val + q ≤ x.val
      · rw [hY l y (by omega), mul_zero]
      · rw [hτ0 _ (by omega), zero_mul]
    · rw [ite_eq_right hlx, zero_mul]

/-- **A compensated shift has the energy of its leading shift.** -/
theorem tracePair_compensated (q : ℕ) (τ : ℕ → K) (hτ0 : ∀ r < q, τ r = 0) (hτq : τ q = 1)
    (Y : Matrix (Fin d) (Fin d) K) (hY : ∀ a b : Fin d, a.val + q < b.val → Y a b = 0) :
    tracePair (Shields.toeplitzLower τ d) (Shields.toeplitzLower τ d) Y Y =
      tracePair (ordinaryStrideShift K d q) (ordinaryStrideShift K d q) Y Y := by
  have hS := tracePair_shift_eq_sum_sq q Y hY
  rw [hS]
  have h : tracePair (Shields.toeplitzLower τ d) (Shields.toeplitzLower τ d) Y Y =
      Matrix.trace ((Shields.toeplitzLower τ d * Y) * (Shields.toeplitzLower τ d * Y)) := by
    simp only [tracePair, Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · congr 1 <;> {
      rw [compShift_mul_apply q τ hτ0 hτq Y hY i i le_rfl, shift_mul_apply]
      by_cases hq : q ≤ i.val <;> simp [hq] }
  · intro k _ hk
    rcases lt_or_gt_of_ne (fun e => hk (Fin.ext e.symm) : i.val ≠ k.val) with h1 | h1
    · have : (Shields.toeplitzLower τ d * Y) i k = 0 := by
        rw [compShift_mul_apply q τ hτ0 hτq Y hY i k h1.le, ite_eq_right (by omega)]
      rw [this, zero_mul]
    · have : (Shields.toeplitzLower τ d * Y) k i = 0 := by
        rw [compShift_mul_apply q τ hτ0 hτq Y hY k i h1.le, ite_eq_right (by omega)]
      rw [this, mul_zero]
  · simp

end Compensated

section Run

variable {K : Type*} [Field K] [IsFormallyReal K] {d : ℕ}

/-- **The run is the reference above the diagonal, from the energies of compensated shifts.**
For every `q < d` the tested derivation has the Toeplitz series `τ q`: a unit at lag `q` and
nothing below.  If the energies of the compensated shifts of the increments vanish whenever the
increments have no entry above offset `q`, every node of the run equals the reference on and above
the diagonal. -/
theorem run_upper_zero_compensated (A : ℕ → Matrix (Fin d) (Fin d) K)
    (F : Matrix (Fin d) (Fin d) K) (s L : ℕ) (h₀ : A s = F) (τ : ℕ → ℕ → K)
    (hτ0 : ∀ q < d, ∀ r < q, τ q r = 0) (hτq : ∀ q < d, τ q q = 1)
    (hE : ∀ q < d, (∀ i ∈ Finset.range L, ∀ a b : Fin d, a.val + q < b.val →
        ((A (s + i + 1) - F) - (A (s + i) - F)) a b = 0) →
      ∑ i ∈ Finset.range L, tracePair (Shields.toeplitzLower (τ q) d)
        (Shields.toeplitzLower (τ q) d)
        ((A (s + i + 1) - F) - (A (s + i) - F)) ((A (s + i + 1) - F) - (A (s + i) - F)) = 0) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A (s + i) - F) a b = 0 := by
  refine run_upper_zero_const A F s L h₀ ?_
  intro q hq hvan
  rw [← hE q hq hvan]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (tracePair_compensated q (τ q) (hτ0 q hq) (hτq q hq) _ (hvan i hi)).symm

end Run

end SkewRestorationBash
