/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedGrid1.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedStep1

/-!
# `lem:signed`, the gridded class: averaging over the fiber

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "For low `i` average over the entire fiber of `j`.  The increment
telescopes, and the other terms are constant on this fiber.  Subtraction shows that the increment
term itself vanishes on every lift."

* `sum_shift_periodic`: the sum of a periodic function over a full period is invariant under
  translation of the window.
* `fiber_incr_zero`: if `ϑ (G j - G (j + m))` is constant on the lifts `j₀ + k q` of a class, for
  `G` of period `p`, `q ∣ p`, `q ∣ m`, then it vanishes on every lift.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem sum_shift_periodic {H : ℤ → K} {n : ℕ} (hH : ∀ k, H (k + n) = H k) (r : ℤ) :
    ∑ k ∈ Finset.range n, H (k + r) = ∑ k ∈ Finset.range n, H k := by
  have step : ∀ r : ℤ, ∑ k ∈ Finset.range n, H (k + (r + 1)) = ∑ k ∈ Finset.range n, H (k + r) := by
    intro r
    have h1 := Finset.sum_range_succ (fun k : ℕ => H (k + r)) n
    have h2 := Finset.sum_range_succ' (fun k : ℕ => H (k + r)) n
    have e : H ((n : ℕ) + r) = H ((0 : ℕ) + r) := by
      have := hH r
      rw [add_comm (r) (n : ℤ)] at this
      simpa using this
    have e2 : ∀ k : ℕ, H (((k + 1 : ℕ) : ℤ) + r) = H (k + (r + 1)) := fun k => by
      congr 1; push_cast; ring
    simp only [e2] at h2
    rw [e] at h1
    linear_combination h1 - h2
  induction r using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at this
    rw [← this, ih]

theorem fiber_incr_zero [CharZero K] {p q : ℕ} (hp : 0 < p) (hqp : q ∣ p) {G : ℤ → K}
    (hG : ∀ x, G (x + p) = G x) {m : ℤ} (hm : (q : ℤ) ∣ m) (ϑ X : K) (j₀ : ℤ)
    (h : ∀ k : ℤ, ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = X) :
    ∀ k : ℤ, ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = 0 := by
  obtain ⟨n, hn⟩ := hqp
  obtain ⟨r, hr⟩ := hm
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; omega
    · exact h0
  have hHper : ∀ k : ℤ, G (j₀ + (k + n) * q) = G (j₀ + k * q) := by
    intro k
    have := hG (j₀ + k * q)
    rw [show j₀ + (k + n) * q = j₀ + k * q + p by rw [hn]; push_cast; ring]
    exact this
  have hs := sum_shift_periodic (H := fun k : ℤ => G (j₀ + k * q)) (n := n) hHper r
  have hsum : ∑ k ∈ Finset.range n, ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have e : ∀ k : ℕ, G (j₀ + k * q + m) = G (j₀ + ((k : ℤ) + r) * q) := fun k => by
      congr 1; rw [hr]; ring
    simp only [e]
    rw [hs]; ring
  have hX : (n : K) * X = 0 := by
    have : ∑ k ∈ Finset.range n, ϑ * (G (j₀ + k * q) - G (j₀ + k * q + m)) = n * X := by
      rw [Finset.sum_congr rfl (fun (k : ℕ) _ => h (k : ℤ))]; simp
    rw [← this]; exact hsum
  have hX0 : X = 0 := by
    rcases mul_eq_zero.mp hX with h0 | h0
    · exact absurd (by exact_mod_cast h0) hnpos.ne'
    · exact h0
  intro k; rw [h k, hX0]

end SkewRestorationClock.Domino
