/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `eq:short-history` and the width cases of its two ends

The parameters `eq:short-history`, and the arithmetic of `subsec:cutoff-geometry`: at the stopped
step `b` and physical width `c = C mod b`, the holder has width below the step, one period `b + c`
with no additional period, or at least `2 b + c`.  The calibrations attached to the three cases are
not formalized.
-/

namespace SkewExistenceAyb.History

/-- **`eq:short-history`**: `m = M p`, `n = m + H = N - e`, `C = H + e`, `0 < H`,
`0 ≤ e < d`, `C < p`, with `d ∣ p` and `d ∣ D`. -/
structure Parameters where
  (M p H e d D : ℕ)
  H_pos : 0 < H
  e_lt : e < d
  width_lt : H + e < p
  d_dvd_p : d ∣ p
  d_dvd_D : d ∣ D

namespace Parameters

variable (P : Parameters)

/-- `m = M p`. -/
def m : ℕ := P.M * P.p
/-- `n = m + H`. -/
def n : ℕ := P.m + P.H
/-- `N = n + e`. -/
def N : ℕ := P.n + P.e
/-- `C = H + e`. -/
def C : ℕ := P.H + P.e

theorem C_lt : P.C < P.p := P.width_lt

theorem N_eq : P.N = P.m + P.C := by unfold N n C; omega

/-- **Width at least the step.**  For a holder of width `l = C + K` with `p ∣ K`, a step `b ∣ p`
and `b ≤ C`: the period `p` is at least `2 b`, and either `l = b + c` with `K = 0` and `C = b + c`,
or `l ≥ 2 b + c`. -/
theorem width_cases {b K : ℕ} (b0 : 0 < b) (bp : b ∣ P.p) (pK : P.p ∣ K) (bC : b ≤ P.C) :
    2 * b ≤ P.p ∧
      ((K = 0 ∧ P.C = b + P.C % b) ∨ 2 * b + P.C % b ≤ P.C + K) := by
  have hC := P.C_lt
  have two : 2 * b ≤ P.p := by
    obtain ⟨k, hk⟩ := bp
    have : 1 < k := by
      by_contra h
      have : b * k ≤ b * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have := Nat.mul_le_mul_left b this
    omega
  refine ⟨two, ?_⟩
  have h1 := Nat.mod_add_div P.C b
  have h2 : 1 ≤ P.C / b := (Nat.one_le_div_iff b0).2 bC
  rcases Nat.eq_zero_or_pos K with rfl | K0
  · rcases eq_or_lt_of_le h2 with h | h
    · rw [← h] at h1
      exact Or.inl ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_left b h
      exact Or.inr (by omega)
  · have := Nat.le_of_dvd K0 pK
    have := Nat.mul_le_mul_left b h2
    exact Or.inr (by omega)

/-- **A step below the width, at a small overhang.**  If `H < d`, the step `b`, a multiple of `d`,
is at most `C`, then `b = d`, `C = b + c` and `c = C mod b < e`. -/
theorem step_eq_first {b : ℕ} (b0 : 0 < b) (db : P.d ∣ b) (Hd : P.H < P.d)
    (bC : b ≤ P.C) : b = P.d ∧ P.C = b + P.C % b ∧ P.C % b < P.e := by
  have he := P.e_lt
  have d0 : 0 < P.d := by omega
  have hC : P.C = P.H + P.e := rfl
  have hb : b = P.d := by
    obtain ⟨k, hk⟩ := db
    have k0 : k ≠ 0 := fun h => by simp [h] at hk; omega
    have k2 : k < 2 := by
      by_contra h
      have := Nat.mul_le_mul_left P.d (show 2 ≤ k by omega)
      omega
    rw [hk, show k = 1 by omega, mul_one]
  have hm : P.C % b = P.C - b := by
    rw [Nat.mod_eq_sub_mod bC, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hb, by omega, by omega⟩

end Parameters

/-- The parameters are satisfiable, with a width reaching the first step. -/
example : ∃ P : Parameters, P.H < P.d ∧ P.d ≤ P.C ∧ 0 < P.e :=
  ⟨⟨1, 6, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num [Parameters.C], by norm_num⟩

end SkewExistenceAyb.History
