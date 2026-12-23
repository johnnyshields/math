/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Core.RepetitionDescent
import Mathlib.Data.Nat.Log

/-!
# Order of the mixed derivative tests

In `sec:repetition` a strict chain of length `m + 1` gives at most `m + 1` descent
entries. The switch and the two test positions add three differentiations. These
estimates use local data, without consistency of the recurrences or a contradiction.
-/

namespace SkewRibbonClock

variable {N p ℓ m j s E u y : ℕ} {F H : Finset ℕ} {T : ℕ → ℕ} {L : List ℕ}

/-- Every strict increase in the divisor chain at least doubles the period. -/
theorem Chain.pow_mul_le (ch : Chain N F p ℓ T m) (hj : j ≤ m + 1) :
    2 ^ j * ℓ ≤ T j := by
  induction j with
  | zero => simp [ch.zero]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (ch.two_le (by omega))

/-- A descent uses at most one position per layer. -/
theorem Valid.length_le (h : Valid F T j s L) : L.length ≤ j := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih

/-- A descent whose total is outside the first larger grid reached the bottom layer. -/
theorem Valid.length_of_terminal (h : Valid F T j s L) (ch : Chain N F p ℓ T m)
    (hj : j ≤ m + 1) (hs : T j ∣ s) (hend : ¬ T 1 ∣ s + L.sum) : L.length = j := by
  induction h with
  | nil j s =>
    simp only [List.sum_nil, add_zero] at hend
    by_cases hj0 : j = 0
    · exact hj0.symm
    exact absurd ((ch.dvd_le (by omega : 1 ≤ j) hj).trans hs) hend
  | cons j s x L _ hTx _ _ _ ih =>
    rw [List.sum_cons, ← add_assoc] at hend
    exact congrArg Nat.succ (ih (by omega) (((ch.dvd j (by omega)).trans hs).add hTx) hend)

/-- The one-switch test of `prop:first-period` has order three, even at `p = ℓ`. -/
theorem TestData.single_order (test : TestData N F H [E] u y) (p ℓ : ℕ) :
    (testSet [E] u y).card = 3 ∧ (testSet [E] u y).card ≤ 3 + Nat.log 2 (p / ℓ) := by
  rw [test.card_I, List.length_singleton]
  omega

/-- `sec:repetition`: bound the order even for an initial segment of the descent. -/
theorem TestData.order_bound (test : TestData N F H (E :: L) u y)
    (ch : Chain N F p ℓ T m) (hp : 0 < p) (hv : Valid F T (m + 1) E L) :
    2 ^ (m + 1) * ℓ ≤ T (m + 1) ∧ T (m + 1) ≤ p ∧
      (testSet (E :: L) u y).card ≤ 3 + Nat.log 2 (p / ℓ) := by
  have hpow := ch.pow_mul_le le_rfl
  have hle := Nat.le_of_dvd hp (ch.dvd_p _ le_rfl)
  have hℓ : 0 < ℓ := ch.zero ▸ ch.pos 0 (Nat.zero_le _)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.le_div_iff_mul_le hℓ).mpr (hpow.trans hle))
  refine ⟨hpow, hle, ?_⟩
  rw [test.card_I, List.length_cons]
  have := hv.length_le
  omega

/-- At the bottom of the descent the mixed derivative has exactly `m + 4` indices. -/
theorem TestData.descent_order (test : TestData N F H (E :: L) u y)
    (ch : Chain N F p ℓ T m) (hv : Valid F T (m + 1) E L)
    (hE : T (m + 1) ∣ E) (hend : St N T 0 (E + L.sum)) :
    (testSet (E :: L) u y).card = m + 4 := by
  rw [test.card_I, List.length_cons, hv.length_of_terminal ch le_rfl hE hend.2.1]

end SkewRibbonClock
