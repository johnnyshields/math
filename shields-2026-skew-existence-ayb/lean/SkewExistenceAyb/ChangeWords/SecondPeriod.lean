/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.EquationsLate.Drift

/-!
# The second period from the two probes

The last step of the paragraph on the two probes in `sec:changes`: from `eq:higher-drift` and the
steps `D j = D (j + τ)` of the difference `D`, the difference vanishes, without equality of the
probes at the positive multiples of `q`.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset SkewExistenceAyb.EquationsLate

/-- **The second period.**  `D j = U (j + p) - U j` satisfies `eq:higher-drift` on `[lo, hi]`,
with `p`-periodic partners `W b` shifted by `P + b` and multipliers `a b` vanishing unless
`q ∣ b`; `D` has the step `P` and each step `τ` of `T`, which with `P` generate `q`; the interval
holds a `p`-block.  Then `U` has the step `p` on `[lo, hi]`. -/
theorem second_period {K : Type*} [Field K] [CharZero K] {U : ℤ → K} {lo hi p q P : ℤ}
    {T : Set ℤ} {n : ℕ} (hn : 0 < n) (q0 : 0 < q) (hp : p = n * q) (P0 : 0 < P) (qP : q ∣ P)
    (room : lo + p - 1 ≤ hi) (S : Finset ℕ) (a : ℕ → K) (W : ℕ → ℤ → K) (c : K) (c0 : c ≠ 0)
    (per : ∀ b ∈ S, Function.Periodic (W b) p) (grid : ∀ b ∈ S, a b ≠ 0 → q ∣ (b : ℤ))
    (drift : ∀ j, lo ≤ j → j ≤ hi →
      c * (U (j + p) - U j) = ∑ b ∈ S, a b * (W b j - W b (j + (P + b))))
    (stepP : ∀ j, lo ≤ j → j + P ≤ hi → U (j + p) - U j = U (j + P + p) - U (j + P))
    (stepT : ∀ τ ∈ T, 0 ≤ τ ∧ lo + τ + P - 1 ≤ hi ∧
      ∀ j, lo ≤ j → j + τ ≤ hi → U (j + p) - U j = U (j + τ + p) - U (j + τ))
    (gen : q ∈ AddSubgroup.closure (insert P T)) :
    ∀ j, lo ≤ j → j ≤ hi → U (j + p) = U j := by
  classical
  intro j0 h0 h1
  obtain ⟨G, agree, Gper⟩ := exists_periodic_of_steps (D := fun j => U (j + p) - U j) P0 stepP
    stepT gen
  set j := lo + (j0 - lo) % q with hj
  have m0 := Int.emod_nonneg (j0 - lo) q0.ne'
  have m1 := Int.emod_lt_of_pos (j0 - lo) q0
  have block : ∀ k < n, lo ≤ j + k * q ∧ j + k * q ≤ hi := by
    intro k hk
    have k0 : 0 ≤ (k : ℤ) * q := mul_nonneg (Int.natCast_nonneg _) q0.le
    have kn : ((k : ℤ) + 1) * q ≤ n * q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) q0.le
    have e : ((k : ℤ) + 1) * q = k * q + q := by ring
    omega
  have Gj : G j = 0 := by
    refine drift_eq_zero (S.filter fun b => a b ≠ 0) (a := a) (U := W) (s := fun b => P + b)
      (c := c) (p := p) (q := q) (n := n) hn hp c0 (fun b hb => per b (mem_filter.1 hb).1)
      (fun b hb => ?_) Gper (fun k hk => ?_)
    · rw [mem_filter] at hb
      exact dvd_add qP (grid b hb.1 hb.2)
    · obtain ⟨b0, b1⟩ := block k hk
      rw [← agree _ b0 b1, drift _ b0 b1, sum_filter_of_ne]
      intro b _ ne
      exact left_ne_zero_of_mul ne
  have G0 : G j0 = 0 := by
    have e : j0 = j + ((j0 - lo) / q) * q := by
      have := Int.emod_add_ediv_mul (j0 - lo) q
      omega
    have shift := Gper.int_mul ((j0 - lo) / q) j
    rw [Int.cast_id] at shift
    rw [e, shift, Gj]
  exact sub_eq_zero.1 ((agree j0 h0 h1).trans G0)

end SkewExistenceAyb.ChangeWords
