/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Blanks of an odd periodic list

A list of period `d` which is odd about `t` and vanishes on the arc `[a, t - a]` symmetric about
`t / 2`, and which is not zero, has `t - 2 * a + 3 ≤ d`.  This is the count behind
`eq:projected-start` and `eq:exchanged-blank`, and it gives `eq:negative-size` and the bound on the
modulus in `eq:projected-actual-lag`.
-/

namespace SkewExistenceAyb.EquationsLate

variable {K : Type*} [Field K] [CharZero K] {f : ℤ → K} {d t a : ℤ}

/-- A nonzero odd list with a symmetric blank has two distinct reflected points of its support in
the complementary part of one period. -/
theorem exists_reflected_pair (hd : 0 < d) (hper : Function.Periodic f d)
    (hodd : ∀ x, f (t - x) = -f x) (hblank : ∀ x, a ≤ x → x ≤ t - a → f x = 0)
    (hne : ∃ x, f x ≠ 0) :
    ∃ x y, f x ≠ 0 ∧ f y = -f x ∧ x + y = t + d ∧ t - a < x ∧ x < y ∧ y < a + d := by
  obtain ⟨x₀, hx₀⟩ := hne
  set x := a + (x₀ - a) % d with hx
  have hfx : f x = f x₀ := by
    have h : x = x₀ - ((x₀ - a) / d) * d := by
      have := Int.emod_add_mul_ediv (x₀ - a) d
      rw [hx]; linarith
    rw [h]; exact hper.sub_int_mul_eq _
  have hfx0 : f x ≠ 0 := by rwa [hfx]
  have h1 : a ≤ x := by have := Int.emod_nonneg (x₀ - a) hd.ne'; omega
  have h2 : x < a + d := by have := Int.emod_lt_of_pos (x₀ - a) hd; omega
  have h3 : t - a < x := by
    by_contra h
    exact hfx0 (hblank x h1 (not_lt.1 h))
  set y := t + d - x with hy
  have hfy : f y = -f x := by
    have h : y = (t - x) + d := by omega
    rw [h, hper, hodd]
  have hxy : x ≠ y := by
    intro h
    rw [← h] at hfy
    exact hfx0 (CharZero.eq_neg_self_iff.1 hfy)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, hfx0, hfy, by omega, h3, h, by omega⟩
  · refine ⟨y, x, ?_, ?_, by omega, by omega, h, h2⟩
    · rw [hfy]; exact neg_ne_zero.2 hfx0
    · rw [hfy, neg_neg]

/-- **The blank count.**  In `eq:projected-start` take `t = δ` and `a = -e`, which gives
`2 * e + δ + 3 ≤ d`; in `eq:exchanged-blank` take `t = γ` and `a = -w`, which gives
`γ + 2 * w + 3 ≤ k'`. -/
theorem period_ge_of_blank (hd : 0 < d) (hper : Function.Periodic f d)
    (hodd : ∀ x, f (t - x) = -f x) (hblank : ∀ x, a ≤ x → x ≤ t - a → f x = 0)
    (hne : ∃ x, f x ≠ 0) : t - 2 * a + 3 ≤ d := by
  obtain ⟨x, y, _, _, _, h1, h2, h3⟩ := exists_reflected_pair hd hper hodd hblank hne
  omega

/-- A blank covering all but at most one residue kills an odd list. -/
theorem eq_zero_of_blank (hd : 0 < d) (hper : Function.Periodic f d)
    (hodd : ∀ x, f (t - x) = -f x) (hblank : ∀ x, a ≤ x → x ≤ t - a → f x = 0)
    (hlong : d < t - 2 * a + 3) : f = 0 := by
  by_contra h
  have := period_ge_of_blank hd hper hodd hblank (Function.ne_iff.1 h)
  omega

/-- **`eq:negative-size`.**  `f` has period `d`, is odd about `δ`, vanishes on `[-e, δ + e]` and is
supported on multiples of a divisor `B` of `d`.  Then `B` divides `δ` and
`(2 * ⌊e / B⌋ + 3) * B ≤ d - δ`, which exceeds `2 * e + B`. -/
theorem negative_size {δ e B : ℤ} (hd : 0 < d) (hB : 0 < B) (hBd : B ∣ d)
    (hper : Function.Periodic f d) (hodd : ∀ x, f (δ - x) = -f x)
    (hblank : ∀ x, -e ≤ x → x ≤ δ + e → f x = 0) (hsupp : ∀ x, f x ≠ 0 → B ∣ x)
    (hne : ∃ x, f x ≠ 0) :
    B ∣ δ ∧ (2 * (e / B) + 3) * B ≤ d - δ ∧ 2 * e + B < (2 * (e / B) + 3) * B := by
  obtain ⟨x, y, hfx, hfy, hsum, h1, hxy, h2⟩ := exists_reflected_pair (t := δ) (a := -e) hd hper
    hodd (fun x h h' => hblank x h (by omega)) hne
  have hBx : B ∣ x := hsupp x hfx
  have hBy : B ∣ y := hsupp y (by rw [hfy]; exact neg_ne_zero.2 hfx)
  have hBδ : B ∣ δ := by
    have h : δ = x + y - d := by omega
    rw [h]; exact dvd_sub (dvd_add hBx hBy) hBd
  have hq : e < (e / B + 1) * B := Int.lt_ediv_add_one_mul_self e hB
  have step : ∀ z, B ∣ z → e < z → (e / B + 1) * B ≤ z := by
    intro z hz hez
    obtain ⟨m, rfl⟩ := hz
    have : e / B < m := Int.ediv_lt_of_lt_mul hB (by rwa [mul_comm])
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right (by omega) hB.le
  have s1 := step (x - δ) (dvd_sub hBx hBδ) (by omega)
  have s2 := step (d - y) (dvd_sub hBd hBy) (by omega)
  have s3 : B ≤ y - x := Int.le_of_dvd (by omega) (dvd_sub hBy hBx)
  refine ⟨hBδ, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The modulus bound of `eq:projected-actual-lag`: with `Ω = e + δ` and `ρ = e % b`, two distinct
levels on multiples of `b` force `Ω - ρ + 3 * b ≤ d`.  The two points also lie strictly inside
`(δ + e, d - e)`, so the output `z₁ = x - δ` is positive, at least `b`, and `z₁ + Ω < d`. -/
theorem projected_actual_lag {δ e b : ℤ} (hd : 0 < d) (he : 0 ≤ e) (hb : 0 < b) (hbd : b ∣ d)
    (hper : Function.Periodic f d) (hodd : ∀ x, f (δ - x) = -f x)
    (hblank : ∀ x, -e ≤ x → x ≤ δ + e → f x = 0) (hsupp : ∀ x, f x ≠ 0 → b ∣ x)
    (hne : ∃ x, f x ≠ 0) :
    (e + δ) - e % b + 3 * b ≤ d ∧
      ∃ x, f x ≠ 0 ∧ b ≤ x - δ ∧ (x - δ) + (e + δ) < d := by
  obtain ⟨x, y, hfx, hfy, hsum, h1, hxy, h2⟩ := exists_reflected_pair (t := δ) (a := -e) hd hper
    hodd (fun x h h' => hblank x h (by omega)) hne
  have hbx : b ∣ x := hsupp x hfx
  have hby : b ∣ y := hsupp y (by rw [hfy]; exact neg_ne_zero.2 hfx)
  have hbδ : b ∣ δ := by
    have h : δ = x + y - d := by omega
    rw [h]; exact dvd_sub (dvd_add hbx hby) hbd
  have hr0 := Int.emod_nonneg e hb.ne'
  have hr1 := Int.emod_lt_of_pos e hb
  have hqr := Int.emod_add_mul_ediv e b
  have step : ∀ z, b ∣ z → e < z → e - e % b + b ≤ z := by
    intro z hz hez
    obtain ⟨m, rfl⟩ := hz
    have : e / b < m := Int.ediv_lt_of_lt_mul hb (by rwa [mul_comm])
    have := mul_le_mul_of_nonneg_left (show e / b + 1 ≤ m by omega) hb.le
    rw [mul_add, mul_one] at this
    omega
  have s1 := step (x - δ) (dvd_sub hbx hbδ) (by omega)
  have s2 := step (d - y) (dvd_sub hbd hby) (by omega)
  have s3 : b ≤ y - x := Int.le_of_dvd (by omega) (dvd_sub hby hbx)
  have s4 : e % b ≤ e := by
    have := mul_nonneg hb.le (Int.ediv_nonneg he hb.le)
    omega
  exact ⟨by omega, x, hfx, by omega, by omega⟩

/-- The hypotheses of the blank count, of `negative_size` and of `projected_actual_lag` are
satisfiable: period `5`, odd about `0`, levels at `2` and `3`, blank `[-1, 1]`. -/
theorem odd_blank_witness :
    ∃ f : ℤ → ℚ, Function.Periodic f 5 ∧ (∀ x, f (0 - x) = -f x) ∧
      (∀ x, (-1 : ℤ) ≤ x → x ≤ 0 + 1 → f x = 0) ∧ (∀ x, f x ≠ 0 → (1 : ℤ) ∣ x) ∧
      ∃ x, f x ≠ 0 := by
  let g : ZMod 5 → ℚ := fun x => if x = 2 then 1 else if x = 3 then -1 else 0
  have hg : ∀ x, g (-x) = -g x := by decide
  refine ⟨fun x => g x, fun x => ?_, fun x => ?_, fun x h h' => ?_, fun x _ => one_dvd x, 2, ?_⟩
  · change g ((x + 5 : ℤ) : ZMod 5) = g x
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [Int.cast_add, Int.cast_ofNat, h5, add_zero]
  · change g ((0 - x : ℤ) : ZMod 5) = -g x
    rw [zero_sub, Int.cast_neg, hg]
  · have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · decide

end SkewExistenceAyb.EquationsLate
