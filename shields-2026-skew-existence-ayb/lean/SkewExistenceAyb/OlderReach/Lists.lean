/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.AffineLift
import Mathlib.Data.ZMod.Basic

/-!
# The list steps of the equal-total and older-period arguments

The finite steps of `subsec:timed-leaf`, `subsec:first-marker`, `subsec:two-large-tie`,
`subsec:older-open` and `subsec:older-interval`, on abstract lists: the change of variables of
`eq:repeated-affine`, the walk to the safe value on the first step grid, the two vanishing
statements for an affine list, the constancy behind `eq:two-angles`, and the regularity step
behind `eq:packet-column`.  The equations assumed here are not derived from words.
-/

namespace SkewExistenceAyb.OlderReach

open Finset Polynomial

variable {K : Type*} [Field K]

/-- **`eq:repeated-affine` and the correction after it** (`subsec:timed-leaf`): if
`a j (E (i + j) - E i) = T j - T 0` at the old-active shifts `j`, then `E` is affine of some slope
`κ` and `T j - κ j a j` is the value `T 0` at every old-active `j`. -/
theorem repeated_affine [CharZero K] {M : ℕ} (hM : 2 ≤ M) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j ∧ j < M) (hsym : ∀ j ∈ S, M - j ∈ S) (hgcd : Nat.gcd M (S.gcd id) = 1)
    (a T E : ℕ → K) (ha : ∀ j ∈ S, a j ≠ 0)
    (h : ∀ j ∈ S, ∀ i, i + j < M → a j * (E (i + j) - E i) = T j - T 0) :
    ∃ κ : K, (∀ i < M, E i - κ * i = E 0) ∧ ∀ j ∈ S, T j - κ * j * a j = T 0 := by
  obtain ⟨κ, hκ⟩ := Coefficient.affine_lift hM S hS hsym hgcd E (fun j => (T j - T 0) / a j)
    fun j hj i hi => by
      rw [eq_div_iff (ha j hj), mul_comm]
      exact h j hj i hi
  refine ⟨κ, fun i hi => by rw [hκ i hi, add_sub_cancel_right], fun j hj => ?_⟩
  have e := h j hj 0 (by simpa using (hS j hj).2)
  rw [zero_add, hκ j (hS j hj).2] at e
  linear_combination -e

/-- **Constancy from complementary steps** (the step behind `eq:two-angles`). -/
theorem constant_of_steps [CharZero K] {M : ℕ} (hM : 2 ≤ M) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j ∧ j < M) (hsym : ∀ j ∈ S, M - j ∈ S) (hgcd : Nat.gcd M (S.gcd id) = 1)
    (E : ℕ → K) (h : ∀ j ∈ S, ∀ i, i + j < M → E (i + j) = E i) : ∀ i < M, E i = E 0 := by
  obtain ⟨κ, hκ⟩ := Coefficient.affine_lift hM S hS hsym hgcd E (fun _ => 0)
    fun j hj i hi => by rw [h j hj i hi, sub_self]
  obtain ⟨j, hj⟩ : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.gcd_empty, Nat.gcd_zero_right] at hgcd
    omega
  have e := h j hj 0 (by simpa using (hS j hj).2)
  rw [zero_add, hκ j (hS j hj).2, add_eq_left] at e
  have κ0 : κ = 0 := (mul_eq_zero.1 e).resolve_right (by exact_mod_cast (hS j hj).1.ne')
  intro i hi
  rw [hκ i hi, κ0, zero_mul, add_zero]

/-- An affine list with two different zeros vanishes (`subsec:two-large-tie`). -/
theorem affine_two_zeros [CharZero K] {M i₁ i₂ : ℕ} (E : ℕ → K) (κ : K)
    (hE : ∀ i < M, E i = E 0 + κ * i) (h₁ : i₁ < M) (h₂ : i₂ < M) (ne : i₁ ≠ i₂)
    (z₁ : E i₁ = 0) (z₂ : E i₂ = 0) : ∀ i < M, E i = 0 := by
  have a := hE i₁ h₁
  have b := hE i₂ h₂
  rw [z₁] at a
  rw [z₂] at b
  have : κ * ((i₁ : K) - i₂) = 0 := by linear_combination b - a
  have κ0 : κ = 0 := (mul_eq_zero.1 this).resolve_right
    (sub_ne_zero.2 fun e => ne (by exact_mod_cast e))
  intro i hi
  rw [κ0, zero_mul, add_zero] at a
  rw [hE i hi, κ0, zero_mul, add_zero, ← a]

/-- **An affine list is not supported at the first date only** (`subsec:two-large-tie`): the list
`D` with `a j (D (i + j) - D i)` independent of `i` vanishes once it vanishes after the first
date. -/
theorem no_first_date_only [CharZero K] {M : ℕ} (hM : 3 ≤ M) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j ∧ j < M) (hsym : ∀ j ∈ S, M - j ∈ S) (hgcd : Nat.gcd M (S.gcd id) = 1)
    (a b D : ℕ → K) (ha : ∀ j ∈ S, a j ≠ 0)
    (h : ∀ j ∈ S, ∀ i, i + j < M → a j * (D (i + j) - D i) = b j)
    (later : ∀ i, 0 < i → i < M → D i = 0) : D 0 = 0 := by
  obtain ⟨κ, hκ⟩ := Coefficient.affine_lift (by omega) S hS hsym hgcd D (fun j => b j / a j)
    fun j hj i hi => by
      rw [eq_div_iff (ha j hj), mul_comm]
      exact h j hj i hi
  exact affine_two_zeros D κ hκ (i₁ := 1) (i₂ := 2) (by omega) (by omega) (by omega)
    (later 1 (by omega) (by omega)) (later 2 (by omega) (by omega)) 0 (by omega)

/-- **The trivial angle from the two end lifts** (the last step before
`subsec:older-interval`): `(M - 1) p θ Y = 0` with `Y ≠ 0`. -/
theorem angle_eq_zero [CharZero K] {M p : ℕ} (hM : 2 ≤ M) (hp : 0 < p) {θ Y : K} (hY : Y ≠ 0)
    (h : ((M - 1 : ℕ) : K) * p * θ * Y = 0) : θ = 0 := by
  have h1 : ((M - 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (show M - 1 ≠ 0 by omega)
  have h2 : (p : K) ≠ 0 := by exact_mod_cast hp.ne'
  simpa [h1, h2, hY] using h

/-- **The walk to the safe value** (`subsec:first-marker`), in units of `h` with `n = q / h`:
`C` is the list of cost `h`, with `C 0 ≠ 0` and `C (-1) = 0`, and `T n = T 0`.  The two-leg
equation on `-1 ≤ x < n`, `0 ≤ y < n` makes `T` constant on `[-1, n]`. -/
theorem marker_walk {n : ℕ} (hn : 0 < n) (C T : ℤ → K) (C0 : C 0 ≠ 0)
    (Cneg : C (-1) = 0) (Tn : T n = T 0)
    (square : ∀ x y : ℤ, -1 ≤ x → x < n → 0 ≤ y → y < n →
      C x * (T y - T (x + y + 1)) + C y * (T x - T (x + y + 1)) = 0) :
    ∀ y : ℤ, -1 ≤ y → y ≤ n → T y = T 0 := by
  have low : 0 < n → T (-1) = T 0 := by
    intro n0
    have h := square (-1) 0 le_rfl (by omega) le_rfl (by exact_mod_cast n0)
    rw [Cneg, zero_mul, zero_add, show (-1 : ℤ) + 0 + 1 = 0 by ring] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left C0)
  have act : ∀ y : ℤ, 0 ≤ y → y < n → C y ≠ 0 → T y = T 0 := by
    intro y y0 yn Cy
    have h := square (-1) y le_rfl (by omega) y0 yn
    rw [Cneg, zero_mul, zero_add, show (-1 : ℤ) + y + 1 = y by ring] at h
    rw [← low (by omega)]
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left Cy)).symm
  have down : ∀ k : ℕ, k ≤ n → T ((n : ℤ) - k) = T 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using Tn
    | succ k ih =>
      intro hk
      set y : ℤ := (n : ℤ) - (k + 1 : ℕ) with hy
      have y0 : 0 ≤ y := by omega
      have yn : y < n := by omega
      have next : T (y + 1) = T 0 := by
        rw [show y + 1 = (n : ℤ) - k by omega]
        exact ih (by omega)
      by_cases Cy : C y = 0
      swap
      · exact act y y0 yn Cy
      have h := square 0 y (by omega) (by omega) y0 yn
      rw [Cy, zero_mul, add_zero, zero_add, next] at h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left C0)
  intro y y1 yn
  rcases eq_or_lt_of_le y1 with h | h
  · rw [← h]
    exact low hn
  have := down (n - y).toNat (by omega)
  rwa [show (n : ℤ) - ((n - y).toNat : ℤ) = y by omega] at this

/-- **The regularity step behind `eq:packet-column`** (`subsec:older-interval`), in the letter
`h_c`: a numerator `N` free of the letter and a column `A / B` regular at the pole of the owner,
with `-N / (h_c + γ) = A / B`, both vanish. -/
theorem packet_column (N γ : K) (A B : K[X]) (hB : B.eval (-γ) ≠ 0)
    (h : -(C N) * B = A * (X + C γ)) : N = 0 ∧ A = 0 := by
  have e := congrArg (eval (-γ)) h
  simp only [eval_mul, eval_neg, eval_C, eval_add, eval_X, neg_add_cancel, mul_zero,
    neg_mul, neg_eq_zero] at e
  have N0 : N = 0 := (mul_eq_zero.1 e).resolve_right hB
  refine ⟨N0, ?_⟩
  rw [N0, map_zero, neg_zero, zero_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (X_add_C_ne_zero γ)

/-- Constant consecutive differences on a complete cycle are zero (the exceptional progression of
`subsec:older-open`). -/
theorem cyclic_difference_zero [CharZero K] {n : ℕ} [NeZero n] (f : ZMod n → K) (d : K)
    (h : ∀ x, f (x + 1) - f x = d) : d = 0 := by
  have s : ∑ x : ZMod n, (f (x + 1) - f x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
  simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at s
  exact (mul_eq_zero.1 s).resolve_left (by exact_mod_cast NeZero.ne n)

end SkewExistenceAyb.OlderReach
