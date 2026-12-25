/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Changes.Basic

/-!
# The new period and the first failure

The end of `subsec:next-component` (`eq:whole-second`, `eq:excess-blank`), used again in
`subsec:lower-selector` and for `eq:higher-exchange`; the restoration of the missing orbit after
`eq:unknown-mean`; and the covering of the fitted interval by the two probe ranges after
`eq:higher-drift`.
-/

namespace SkewExistenceAyb.Changes

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **The new least period.**  On the cycle of length `h`, the known profile `F` has least period
`h` and is odd about `r`, and the completed new list `C` is nonzero, odd about `-β`, with the
blank `[-c, -β-1]`; the two satisfy the coefficient equation on the triples of total `r - β`.
Then the least period `k` of `C` is a proper nonunit divisor of `h` dividing `r`, off whose
multiples `F` agrees with its average over the lifts, and the reach
`c - β` is less than `k`; if `r > 0` then `β > c - r`, in particular `β > 0` when `r ≤ c`.

With `σ = β - r` and `η = c - r` this gives `eq:whole-second` (`-h < σ ≤ η`, and `C` odd about
`-σ`) and the two blanks `eq:excess-blank`. -/
theorem next_component_exit {h : ℕ} [NeZero h] (F C : ZMod h → K) (r β c : ℤ) (ηnn : r ≤ c)
    (βc : β ≤ c) (hF : ∀ x, F ((r : ZMod h) - x) = -F x)
    (hC : ∀ x, C (-(β : ZMod h) - x) = -C x) (C0 : C ≠ 0)
    (cyc : ∀ i j l : ZMod h, i + j + l = -(β : ZMod h) + (r : ZMod h) →
      C i * (F j + F l) + C j * (F l + F i) + C l * (F i + F j) = 0)
    (Fper : ∀ p, Function.Periodic F p → p = 0) (Cblank : Blank C (-c) (-β - 1)) :
    ∃ k : ℕ, 1 < k ∧ k < h ∧ k ∣ h ∧ (k : ℤ) ∣ r ∧
      (∀ p, Function.Periodic C p ↔ (k : ZMod h) ∣ p) ∧
      (∀ x, ¬(k : ZMod h) ∣ x → ((h / k : ℕ) : K) * F x = liftSum k F x) ∧
      c - β < k ∧ (0 < r → 0 < β ∧ c - r < β) ∧
      -(h : ℤ) < β - r ∧ β - r ≤ c - r ∧
      (∀ x, C (-((β - r : ℤ) : ZMod h) - x) = -C x) ∧
      Blank C (-(c - r)) (-(β - r) - 1) ∧ Blank C 1 (c - r - (β - r)) := by
  obtain ⟨k, k1, klt, kh, kq, per, avg⟩ := cyclic_separation C F (-(β : ZMod h)) (r : ZMod h)
    hC hF C0 cyc Fper
  have k0 : 0 < k := by omega
  have kr : (k : ℤ) ∣ r := (dvd_intCast_iff kh r).1 kq
  have Cper : Function.Periodic C (k : ZMod h) := (per _).2 dvd_rfl
  have reach : c - β < k := by
    by_contra d
    exact C0 (eq_zero_of_blank k0 Cper (a := -c) (by omega) Cblank)
  have shift : ∀ x, C (x + (r : ZMod h)) = C x := by
    intro x
    obtain ⟨t, ht⟩ := kr
    have e : (r : ZMod h) = ((t : ℤ) : ZMod h) * (k : ZMod h) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact Cper.int_mul t x
  have klh : (k : ℤ) < h := by exact_mod_cast klt
  refine ⟨k, k1, klt, kh, kr, per, avg, reach, fun r0 => ?_, by omega, by omega, fun x => ?_,
    fun x x0 x1 => ?_, fun x x0 x1 => ?_⟩
  · have := Int.le_of_dvd r0 kr
    omega
  · rw [show -((β - r : ℤ) : ZMod h) - x = -(β : ZMod h) - x + (r : ZMod h) by push_cast; ring,
      shift, hC]
  · have := Cblank (x - r) (by omega) (by omega)
    rw [← shift, Int.cast_sub, sub_add_cancel] at this
    exact this
  · have := hC (x : ZMod h)
    have z := Cblank (-β - x) (by omega) (by omega)
    rw [Int.cast_sub, Int.cast_neg, this, neg_eq_zero] at z
    exact z

/-- **Restoring the missing orbit.**  Two profiles of sum zero whose cyclic equation holds on
every triple of total `s` outside the permutations of `(0, 0, s)` satisfy it there too. -/
theorem missing_orbit {n : ℕ} [NeZero n] (F P : ZMod n → K) (sF : ∑ x, F x = 0)
    (sP : ∑ x, P x = 0) (s : ZMod n)
    (heq : ∀ i j l, i + j + l = s → ¬((i = 0 ∧ j = 0) ∨ (j = 0 ∧ l = 0) ∨ (l = 0 ∧ i = 0)) →
      F i * (P j + P l) + F j * (P l + P i) + F l * (P i + P j) = 0) :
    F 0 * (P 0 + P s) + F 0 * (P s + P 0) + F s * (P 0 + P 0) = 0 := by
  classical
  set E : ZMod n → ZMod n → K := fun i j => F i * (P j + P (s - i - j))
    + F j * (P (s - i - j) + P i) + F (s - i - j) * (P i + P j) with hE
  have shiftP : ∀ i, ∑ j, P (s - i - j) = 0 := fun i =>
    (Equiv.sum_comp (Equiv.subLeft (s - i)) P).trans sP
  have shiftF : ∀ i, ∑ j, F (s - i - j) = 0 := fun i =>
    (Equiv.sum_comp (Equiv.subLeft (s - i)) F).trans sF
  have total : ∑ i, ∑ j, E i j = 0 := by
    have t1 : ∑ i, ∑ j, F i * P j = 0 := by simp [← mul_sum, sP]
    have t2 : ∑ i, ∑ j, F i * P (s - i - j) = 0 := by simp [← mul_sum, shiftP]
    have t3 : ∑ i, ∑ j, F j * P (s - i - j) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      rw [← mul_sum, sum_congr rfl fun i _ => by rw [sub_right_comm], shiftP, mul_zero]
    have t4 : ∑ i, ∑ j, F j * P i = 0 := by
      rw [sum_comm]
      simp [← mul_sum, sP]
    have t5 : ∑ i, ∑ j, F (s - i - j) * P i = 0 := by simp [← sum_mul, shiftF]
    have t6 : ∑ i, ∑ j, F (s - i - j) * P j = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      rw [← sum_mul, sum_congr rfl fun i _ => by rw [sub_right_comm], shiftF, zero_mul]
    simp only [hE, mul_add, sum_add_distrib, t1, t2, t3, t4, t5, t6, add_zero]
  have goal : E 0 0 = 0 := by
    have supp : ∀ p : ZMod n × ZMod n, p ∉ ({(0, 0), (s, 0), (0, s)} : Finset _) →
        E p.1 p.2 = 0 := by
      rintro ⟨i, j⟩ hp
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hp
      refine heq i j (s - i - j) (by ring) ?_
      rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
      · exact hp.1 ⟨a, b⟩
      · exact hp.2.1 ⟨by linear_combination -b - a, a⟩
      · exact hp.2.2 ⟨b, by linear_combination -a - b⟩
    have red : ∑ p ∈ ({(0, 0), (s, 0), (0, s)} : Finset (ZMod n × ZMod n)), E p.1 p.2 = 0 := by
      rw [sum_subset (subset_univ _) (fun p _ hp => supp p hp), Fintype.sum_prod_type]
      exact total
    by_cases s0 : s = 0
    · subst s0
      simpa using red
    · have e1 : E s 0 = E 0 0 := by
        simp only [hE, sub_zero, sub_self]
        ring
      have e2 : E 0 s = E 0 0 := by
        simp only [hE, sub_zero, sub_self]
        ring
      rw [sum_insert (by simp [Ne.symm s0]), sum_insert (by simp [s0, Ne.symm s0]),
        sum_singleton] at red
      simp only [e1, e2] at red
      have : (3 : K) * E 0 0 = 0 := by linear_combination red
      exact (mul_eq_zero.1 this).resolve_left three_ne_zero
  simpa only [hE, sub_zero] using goal

omit [CharZero K] in
/-- **The two probe ranges.**  Let `U` be skew under `x ↦ M₀ - u - x`.  If `U` has the step `p` on
`[-C, N - u - p - P]` and `M₀ + 2C - u - p + 1 ≥ 2P`, where `M₀ = N - C`, then it has the step `p`
on all of `[-C, N - u - p]`: the rest is the reflection about `M₀ - u - p`. -/
theorem probe_cover (U : ℤ → K) (M₀ C N u p P : ℤ) (hM : M₀ = N - C)
    (refl : ∀ x, U x = -U (M₀ - u - x)) (cover : 2 * P ≤ M₀ + 2 * C - u - p + 1)
    (step : ∀ j, -C ≤ j → j ≤ N - u - p - P → U (j + p) = U j) :
    ∀ j, -C ≤ j → j ≤ N - u - p → U (j + p) = U j := by
  intro j j0 j1
  by_cases h : j ≤ N - u - p - P
  · exact step j j0 h
  have m := step (M₀ - u - p - j) (by omega) (by omega)
  rw [show M₀ - u - p - j + p = M₀ - u - j by ring, show M₀ - u - p - j = M₀ - u - (j + p) by ring]
    at m
  rw [refl (j + p), refl j, ← m]

end SkewExistenceAyb.Changes
