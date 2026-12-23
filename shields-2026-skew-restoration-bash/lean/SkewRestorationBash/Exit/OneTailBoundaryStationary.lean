/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBoundaryPolarization
import SkewRestorationBash.Exit.TerminalMatrixEnergy

/-!
# Zero energy of shifted lower triangular increments

If the shifted increments \(T\,\Delta_i\) are lower triangular and
\(\sum_i\operatorname{tr}\big((T\Delta_i)^2\big)\) vanishes over a formally real ring, every
diagonal entry of every shifted increment vanishes.  The connection trace of a lower triangular
matrix against a lower triangular matrix of constant diagonal \(\omega\) is \(\omega\) times its
trace.

Sorry-free.
-/

namespace SkewRestorationBash

open Finset

section Stationary

variable {K : Type*} [CommRing K] {d : ℕ}

theorem sum_sq_eq_zero {ι : Type*} [IsFormallyReal K] (s : Finset ι) (x : ι → K)
    (h : ∑ i ∈ s, x i ^ 2 = 0) : ∀ i ∈ s, x i = 0 := by
  classical
  intro j hj
  have h' : ∑ i ∈ s, x i * x i = 0 := by simpa only [sq] using h
  have h1 := Finset.add_sum_erase s (fun i => x i * x i) hj
  rw [h'] at h1
  have h2 : x j * x j = 0 :=
    IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
      (IsSumSq.sum fun i _ => IsSumSq.mul_self _) h1
  exact IsReduced.eq_zero _ ⟨2, by rw [sq]; exact h2⟩

/-- The connection trace against a lower triangular matrix of constant diagonal. -/
theorem trace_lower_const_diag (Z W : Matrix (Fin d) (Fin d) K) (ω : K)
    (hZ : ∀ i j, i < j → Z i j = 0) (hW : ∀ i j, i < j → W i j = 0) (hd : ∀ i, W i i = ω) :
    Matrix.trace (Z * W) = ω * Matrix.trace Z := by
  rw [trace_mul_lower Z W hZ hW]
  simp only [hd, Matrix.trace, Matrix.diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Zero energy forces zero diagonal.** -/
theorem shifted_increment_diag_zero [IsFormallyReal K] (T : Matrix (Fin d) (Fin d) K)
    (Δ : ℕ → Matrix (Fin d) (Fin d) K) (L : ℕ)
    (hlow : ∀ i < L, ∀ a b : Fin d, a < b → (T * Δ i) a b = 0)
    (hsum : ∑ i ∈ range L, tracePair T T (Δ i) (Δ i) = 0) :
    ∀ i < L, ∀ k, (T * Δ i) k k = 0 := by
  have hterm (i : ℕ) (hi : i < L) :
      tracePair T T (Δ i) (Δ i) = ∑ k, ((T * Δ i) k k) ^ 2 := by
    have := trace_mul_lower (T * Δ i) (T * Δ i) (hlow i hi) (hlow i hi)
    simp only [tracePair, ← mul_assoc] at this ⊢
    rw [this]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  have hs : ∑ p ∈ (range L).sigma (fun _ => (Finset.univ : Finset (Fin d))),
      ((T * Δ p.1) p.2 p.2) ^ 2 = 0 := by
    rw [Finset.sum_sigma]
    rw [← hsum]
    exact Finset.sum_congr rfl fun i hi => (hterm i (Finset.mem_range.mp hi)).symm
  intro i hi k
  exact sum_sq_eq_zero _ _ hs ⟨i, k⟩ (by simp [hi])

end Stationary

end SkewRestorationBash
