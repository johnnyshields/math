/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# The support and population identities on a gridded ratio

The algebraic cores of the subsection on inclusive support and populations: a grid on the proper
ratio extends to the terminal, and `eq:slot-ranks` follows from a vanishing trace.
-/

namespace SkewExistenceAyb

open Finset PowerSeries

/-- A grid on the proper part of a ratio extends to the terminal.  `UB = R * UA`, and
`VA = R * VB` through `n0`, are the input and output convolutions; `hsupB` and `hsupA` are the two
complementary-support vanishings.  `VA`, `VB` stand for the paper's output series on the reflected
words. -/
theorem coeff_ratio_terminal_eq_zero {K : Type*} [CommRing K] {p n0 : ℕ} (hp : 0 < p)
    (hn : ¬p ∣ n0) (R UA UB VA VB : K⟦X⟧) (hgrid : ∀ i < n0, ¬p ∣ i → coeff i R = 0)
    (hUA : coeff 0 UA = 1) (hUB : UB = R * UA)
    (hVA : ∀ d ≤ n0, coeff d VA = coeff d (R * VB)) (hVB : coeff 0 VB = 1)
    (hsupB : ∀ k, k * p ≤ n0 → coeff (n0 - k * p) UB * coeff (k * p) VB = 0)
    (hsupA : ∀ l, l * p ≤ n0 → coeff (n0 - l * p) UA * coeff (l * p) VA = 0) :
    coeff n0 R = 0 := by
  set N := n0 / p with hN
  have hle : ∀ k, k * p ≤ n0 ↔ k ≤ N := fun k => (Nat.le_div_iff_mul_le hp).symm
  -- a convolution coefficient restricted to the multiples of `p`
  have hmul : ∀ (W : K⟦X⟧) (d : ℕ), d ≤ n0 →
      coeff d (R * W) = (∑ j ∈ range (d / p + 1), coeff (j * p) R * coeff (d - j * p) W) +
        if d = n0 then coeff n0 R * coeff 0 W else 0 := by
    intro W d hd
    have himg : (range (d / p + 1)).image (· * p) = (range (d + 1)).filter (p ∣ ·) := by
      ext i
      simp only [mem_image, mem_filter, mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(Nat.le_div_iff_mul_le hp).1 hj, dvd_mul_left _ _⟩
      · rintro ⟨hi, c, rfl⟩
        exact ⟨c, (Nat.le_div_iff_mul_le hp).2 (by rwa [mul_comm]), mul_comm _ _⟩
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i R * coeff j W),
      ← sum_filter_add_sum_filter_not (range (d + 1)) (p ∣ ·), ← himg,
      sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp h]
    congr 1
    split
    · next h =>
      subst h
      rw [sum_eq_single_of_mem d (mem_filter.2 ⟨self_mem_range_succ d, hn⟩), Nat.sub_self]
      intro i hi hne
      obtain ⟨hi, hip⟩ := mem_filter.1 hi
      rw [mem_range] at hi
      rw [hgrid i (by omega) hip, zero_mul]
    · next h =>
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨hi, hip⟩ := mem_filter.1 hi
      rw [mem_range] at hi
      rw [hgrid i (by omega) hip, zero_mul]
  set T := ∑ k ∈ range (N + 1), ∑ j ∈ range (N + 1 - k),
    coeff (j * p) R * coeff (n0 - (j + k) * p) UA * coeff (k * p) VB with hT
  -- summing first over `j` gives `-R[n0]`
  have h1 : T = -coeff n0 R := by
    have inner : ∀ k ∈ range (N + 1), (∑ j ∈ range (N + 1 - k),
        coeff (j * p) R * coeff (n0 - (j + k) * p) UA * coeff (k * p) VB) =
        if k = 0 then -coeff n0 R else 0 := by
      intro k hk
      rw [mem_range, Nat.lt_succ_iff] at hk
      have hkp := (hle k).2 hk
      have hdiv : (n0 - k * p) / p + 1 = N + 1 - k := by
        rw [mul_comm k p, Nat.sub_mul_div_of_le _ _ _ (by rwa [mul_comm])]
        omega
      have h := hmul UA (n0 - k * p) (Nat.sub_le _ _)
      rw [← hUB, hdiv, hUA, mul_one] at h
      have e : ∀ j, n0 - (j + k) * p = n0 - k * p - j * p := fun j => by
        rw [add_mul]; omega
      simp_rw [e, ← sum_mul]
      split
      · next hk0 =>
        subst hk0
        rw [if_pos (by omega)] at h
        have h0 := hsupB 0 (by omega)
        rw [show (0 : ℕ) * p = 0 by omega, hVB, mul_one, Nat.sub_zero] at h0
        rw [show (0 : ℕ) * p = 0 by omega] at h ⊢
        rw [hVB, mul_one]
        rw [Nat.sub_zero, h0] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      · next hk0 =>
        have : 0 < k * p := Nat.mul_pos (Nat.pos_of_ne_zero hk0) hp
        have hn0 : 0 < n0 := Nat.pos_of_ne_zero fun c => hn (c ▸ dvd_zero p)
        rw [if_neg (by omega), add_zero] at h
        have h0 := hsupB k hkp
        rwa [h] at h0
    rw [hT, sum_congr rfl inner, sum_ite_eq' (range (N + 1)) 0 fun _ => -coeff n0 R,
      if_pos (mem_range.2 (Nat.succ_pos _))]
  -- summing first over `j + k` gives zero
  have h2 : T = 0 := by
    have swap : T = ∑ l ∈ range (N + 1), ∑ k ∈ range (l + 1),
        coeff ((l - k) * p) R * coeff (n0 - l * p) UA * coeff (k * p) VB := by
      have := sum_range_diag_flip (N + 1) fun k j =>
        coeff (j * p) R * coeff (n0 - (j + k) * p) UA * coeff (k * p) VB
      rw [hT, ← this]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k hk => ?_
      rw [mem_range, Nat.lt_succ_iff] at hk
      rw [Nat.sub_add_cancel hk]
    rw [swap]
    refine sum_eq_zero fun l hl => ?_
    rw [mem_range, Nat.lt_succ_iff] at hl
    have hlp := (hle l).2 hl
    have hne : l * p ≠ n0 := fun c => hn (c ▸ dvd_mul_left _ _)
    have h := hmul VB (l * p) hlp
    rw [← hVA _ hlp, if_neg hne, add_zero, Nat.mul_div_cancel _ hp] at h
    have e : (∑ k ∈ range (l + 1),
        coeff ((l - k) * p) R * coeff (n0 - l * p) UA * coeff (k * p) VB) =
        coeff (n0 - l * p) UA * coeff (l * p) VA := by
      rw [h, mul_sum, ← sum_range_reflect _ (l + 1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range, Nat.lt_succ_iff] at hj
      rw [show l + 1 - 1 - j = l - j by omega, show l - (l - j) = j by omega,
        show l * p - j * p = (l - j) * p by rw [Nat.sub_mul]]
      ring
    rw [e, hsupA l hlp]
  exact neg_eq_zero.1 (h1.symm.trans h2)

/-- The rank equality behind `eq:slot-ranks`: two projections whose difference `D` makes
`ω (x, D y)` symmetric, for a nondegenerate alternating form `ω`, have equal rank. -/
theorem finrank_range_eq_of_symm_sub {K E : Type*} [Field K] [CharZero K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (ω : LinearMap.BilinForm K E) (hω : ω.Nondegenerate)
    (halt : ω.IsAlt) (P Q : E →ₗ[K] E) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hsymm : ∀ x y, ω x ((P - Q) y) = ω y ((P - Q) x)) :
    Module.finrank K (LinearMap.range P) = Module.finrank K (LinearMap.range Q) := by
  classical
  set b := Module.finBasis K E with hb
  set M := LinearMap.BilinForm.toMatrix b ω with hM
  set N := LinearMap.toMatrix b b (P - Q) with hN
  have hdet : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hω
  have hMT : M.transpose = -M := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, hM, LinearMap.BilinForm.toMatrix_apply]
    exact (LinearMap.IsAlt.neg halt (b i) (b j)).symm
  have hcomp : M * N = LinearMap.BilinForm.toMatrix b (ω.compRight (P - Q)) := by
    rw [hM, hN, LinearMap.BilinForm.toMatrix_compRight]
  have hMN : (M * N).transpose = M * N := by
    ext i j
    rw [Matrix.transpose_apply, hcomp]
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.compRight_apply]
    exact hsymm _ _
  have hNT : N.transpose * M = -(M * N) := by
    rw [Matrix.transpose_mul, hMT, mul_neg] at hMN
    rw [← hMN, neg_neg]
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  have htr : N.trace = -N.trace := by
    have h : N.transpose = -(M * N * M⁻¹) := by
      rw [← Matrix.neg_mul, ← hNT, Matrix.mul_nonsing_inv_cancel_right _ _ hunit]
    conv_lhs => rw [← Matrix.trace_transpose, h]
    rw [Matrix.trace_neg, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hunit, one_mul]
  have h0 : LinearMap.trace K E (P - Q) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    exact self_eq_neg.1 htr
  have hrank : ∀ R : E →ₗ[K] E, IsIdempotentElem R →
      LinearMap.trace K E R = (Module.finrank K (LinearMap.range R) : K) := fun R hR =>
    (LinearMap.isProj_range_iff_isIdempotentElem R).2 hR |>.trace
  rw [map_sub, hrank P hP, hrank Q hQ, sub_eq_zero] at h0
  exact_mod_cast h0

end SkewExistenceAyb
