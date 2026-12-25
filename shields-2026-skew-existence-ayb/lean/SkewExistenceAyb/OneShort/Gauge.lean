/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Summation of the gauge tests and the size of a nonliteral center

`shields-2026-skew-existence-ayb.tex`, `subsec:shortened-leaf` (the last step of
`eq:first-gauge`) and `subsec:centered-transfer` (the passage from `eq:center-size`).
-/

namespace SkewExistenceAyb.OneShort

open Finset

/-- If the increments of a cyclic list by `τ`, multiplied by `c`, vanish off a set on which they
are equal, and `τ` is not a period, then `c = 0`. -/
theorem eq_zero_of_increments {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
    (f : ZMod d → K) (τ : ZMod d) (c : K) (S : Finset (ZMod d)) (ne : ¬Function.Periodic f τ)
    (off : ∀ x ∉ S, c * (f (x + τ) - f x) = 0)
    (on : ∀ x ∈ S, ∀ y ∈ S, f (x + τ) - f x = f (y + τ) - f y) : c = 0 := by
  by_contra hc
  have zero : ∀ x ∉ S, f (x + τ) - f x = 0 := fun x hx =>
    (mul_eq_zero.1 (off x hx)).resolve_left hc
  have total : ∑ x : ZMod d, (f (x + τ) - f x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight τ) f
  have sub : ∑ x ∈ S, (f (x + τ) - f x) = 0 := by
    rw [← total]
    exact sum_subset (subset_univ S) fun x _ hx => zero x hx
  refine ne fun x => ?_
  by_cases hx : x ∈ S
  · have : ∑ y ∈ S, (f (y + τ) - f y) = S.card * (f (x + τ) - f x) := by
      rw [sum_congr rfl fun y hy => on y hy x hx, sum_const, nsmul_eq_mul]
    rw [this] at sub
    have card : (S.card : K) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨x, hx⟩)
    exact sub_eq_zero.1 ((mul_eq_zero.1 sub).resolve_left card)
  · exact sub_eq_zero.1 (zero x hx)

/-- **The last step of `eq:first-gauge`**: from `(B_{h+s} - B_h) (ν + a α) = 0` off one omitted
position, or off two with equal increments, `ν = -a α`.  Here `B` has least period `d` (no
nonzero residue is a period) and `0 < s < d`. -/
theorem first_gauge_of_tests {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
    (B : ZMod d → K) (least : ∀ τ, Function.Periodic B τ → τ = 0) {s : ℕ} (s0 : 0 < s)
    (sd : s < d) (ν a α : K) (S : Finset (ZMod d))
    (off : ∀ h ∉ S, (B (h + s) - B h) * (ν + a * α) = 0)
    (on : ∀ x ∈ S, ∀ y ∈ S, B (x + s) - B x = B (y + s) - B y) : ν = -(a * α) := by
  have ne : ¬Function.Periodic B (s : ZMod d) := fun c => by
    have := Nat.le_of_dvd s0 ((ZMod.natCast_eq_zero_iff _ _).1 (least _ c))
    omega
  exact eq_neg_of_add_eq_zero_left
    (eq_zero_of_increments B s (ν + a * α) S ne (fun x hx => by rw [mul_comm]; exact off x hx) on)

/-- The hypotheses of `first_gauge_of_tests` hold with nonzero data and a nonempty omitted
set. -/
theorem first_gauge_of_tests_witness :
    ∃ B : ZMod 2 → ℚ, (∀ τ, Function.Periodic B τ → τ = 0) ∧
      ∃ S : Finset (ZMod 2), S.Nonempty ∧
        (∀ h ∉ S, (B (h + (1 : ℕ)) - B h) * ((-1 : ℚ) + 1 * 1) = 0) ∧
        (∀ x ∈ S, ∀ y ∈ S, B (x + (1 : ℕ)) - B x = B (y + (1 : ℕ)) - B y) := by
  refine ⟨fun x => if x = 0 then 1 else -1, fun τ hτ => ?_, {0}, singleton_nonempty 0,
    fun h _ => by norm_num, fun x hx y hy => by rw [mem_singleton.1 hx, mem_singleton.1 hy]⟩
  by_contra c
  have := hτ 0
  rw [zero_add] at this
  dsimp only at this
  rw [ite_eq_right c, ite_eq_left rfl] at this
  norm_num at this

/-- **The size of a nonliteral center** (`subsec:centered-transfer`): let `l = J f + w` with
`0 ≤ w < f`, `J f ≥ 2 τ + f`, `0 < τ` and `f ∣ τ`, and let `z` divide `f` and `b` with
`2 b ≤ l`.  Then `b + z ≤ (J - 1) f`. -/
theorem center_step {l J f w τ z b : ℕ} (size : l = J * f + w) (wf : w < f)
    (big : 2 * τ + f ≤ J * f) (τ0 : 0 < τ) (fτ : f ∣ τ) (zf : z ∣ f) (zb : z ∣ b)
    (lb : 2 * b ≤ l) : b + z ≤ (J - 1) * f := by
  have fle : f ≤ τ := Nat.le_of_dvd τ0 fτ
  have J3 : 3 ≤ J := by
    by_contra c
    have : J * f ≤ 2 * f := Nat.mul_le_mul_right f (by omega)
    omega
  have e : (J - 1) * f + f = J * f := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left f (by omega))]
  have two : 2 * f ≤ (J - 1) * f := Nat.mul_le_mul_right f (by omega)
  have gt : b < (J - 1) * f := by
    rcases lt_or_ge b (2 * f) with c | c
    · omega
    · omega
  have dvd : z ∣ (J - 1) * f - b := Nat.dvd_sub (dvd_mul_of_dvd_right zf _) zb
  have := Nat.le_of_dvd (by omega) dvd
  omega

end SkewExistenceAyb.OneShort
