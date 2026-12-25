/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `lem:original-stop`: the numerical data and two steps

The numbers of `eq:first-lower-data`, the size bounds `eq:first-lower-size`, and the telescoping
on the lifts which compares the two edge increments in `eq:first-active-walk`.
-/

namespace SkewExistenceAyb

open Finset

/-- The numbers of `eq:first-lower-data`. -/
structure FirstLowerData where
  /-- The lower degree. -/
  m : ℕ
  /-- The degree of the primary. -/
  n : ℕ
  /-- The difference `n - m`. -/
  H : ℕ
  /-- The span. -/
  N : ℕ
  /-- The reach. -/
  e : ℕ
  /-- The age. -/
  a : ℕ
  /-- The period of the lists. -/
  p : ℕ
  /-- The first position of the oldest list. -/
  Q : ℕ
  /-- The new step. -/
  d : ℕ
  /-- The support gcd `q₀`. -/
  B : ℕ
  /-- The second support position. -/
  t : ℕ
  /-- The modulus before the change. -/
  L : ℕ
  n_eq : n = m + H
  N_eq : N = n + e
  H_pos : 0 < H
  a_pos : 0 < a
  a_le : a ≤ e
  eta_lt : e - a < d
  d_le : d ≤ e
  d_dvd : d ∣ B
  B_dvd_H : B ∣ H
  B_dvd_n : B ∣ n
  B_dvd_t : B ∣ t
  B_dvd_L : B ∣ L
  p_dvd_Q : p ∣ Q
  p_dvd_m : p ∣ m
  m_large : 2 * Q + p ≤ m
  L_dvd_p : L ∣ p
  t_add_lt : t + e < L

namespace FirstLowerData

/-- The numbers of `eq:first-lower-data` are consistent. -/
def small : FirstLowerData where
  m := 24
  n := 28
  H := 4
  N := 30
  e := 2
  a := 2
  p := 8
  Q := 8
  d := 2
  B := 4
  t := 4
  L := 8
  n_eq := rfl
  N_eq := rfl
  H_pos := by decide
  a_pos := by decide
  a_le := le_rfl
  eta_lt := by decide
  d_le := le_rfl
  d_dvd := by decide
  B_dvd_H := by decide
  B_dvd_n := by decide
  B_dvd_t := by decide
  B_dvd_L := by decide
  p_dvd_Q := dvd_rfl
  p_dvd_m := by decide
  m_large := le_rfl
  L_dvd_p := dvd_rfl
  t_add_lt := by decide

/-- **`eq:first-lower-size`**.  `K` is the accumulated divisor, `d ∣ K ∣ B`, and `U₀ ≤ e` is the
first cost attaining it, a multiple of `K`, with `K < B` when `U₀` is positive. -/
theorem first_lower_size (D : FirstLowerData) {K U₀ : ℕ} (hdK : D.d ∣ K) (hKB : K ∣ D.B)
    (hKU : K ∣ U₀) (hU : U₀ ≤ D.e) (hdrop : 0 < U₀ → K < D.B) :
    U₀ + K ≤ D.L - D.t ∧ U₀ + K < D.H + D.a ∧ U₀ + K ≤ D.e + K := by
  have hd : 0 < D.d := lt_of_le_of_lt (Nat.zero_le _) D.eta_lt
  have hKt : K ∣ D.L - D.t := Nat.dvd_sub (hKB.trans D.B_dvd_L) (hKB.trans D.B_dvd_t)
  have htL := D.t_add_lt
  have hKH : K ≤ D.H := Nat.le_of_dvd D.H_pos (hKB.trans D.B_dvd_H)
  have hdK' : D.d ≤ K := by
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => ?_) hdK
    have := D.H_pos
    rw [h, zero_dvd_iff] at hKB
    have := Nat.eq_zero_of_zero_dvd (hKB ▸ D.B_dvd_H)
    omega
  refine ⟨?_, ?_, by omega⟩
  · have h : K ∣ D.L - D.t - U₀ := Nat.dvd_sub hKt hKU
    have := Nat.le_of_dvd (by omega) h
    omega
  · have ha := D.a_pos
    have hη := D.eta_lt
    rcases Nat.eq_zero_or_pos U₀ with h0 | h0
    · omega
    have h2 : 2 * K ≤ D.B := by
      obtain ⟨c, hc⟩ := hKB
      have hKB' := hdrop h0
      have : 2 ≤ c := by
        rcases c with _ | _ | c
        · rw [hc] at hKB'
          omega
        · rw [hc] at hKB'
          omega
        · omega
      nlinarith
    have hBH : D.B ≤ D.H := Nat.le_of_dvd D.H_pos D.B_dvd_H
    omega

end FirstLowerData

/-- The telescoping of `eq:first-active-walk`: if the edges of length `Q` from the first `x`
lifts all have increment `α` and the edges of length `x` from the first `Q` lifts all have
increment `β`, then `x α = Q β`. -/
theorem mul_increment_eq_of_edges {K : Type*} [CommRing K] (C : ℕ → K) (Q x : ℕ) {α β : K}
    (hQ : ∀ v < x, C v - C (Q + v) = α) (hx : ∀ v < Q, C v - C (x + v) = β) :
    (x : K) * α = Q * β := by
  have h1 : ∑ v ∈ range x, (C v - C (Q + v)) = x * α := by
    rw [sum_congr rfl fun v hv => hQ v (mem_range.1 hv), sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ v ∈ range Q, (C v - C (x + v)) = Q * β := by
    rw [sum_congr rfl fun v hv => hx v (mem_range.1 hv), sum_const, card_range, nsmul_eq_mul]
  have h3 := sum_range_add C x Q
  have h4 := sum_range_add C Q x
  rw [add_comm Q x, h3] at h4
  rw [sum_sub_distrib] at h1 h2
  linear_combination -h1 + h2 + h4

end SkewExistenceAyb
