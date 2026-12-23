/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TwoOccurrence.lean (private-count and pole-threshold route for the ribbon private words)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The two-occurrence step of `lem:span-head`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "For two [occurrences], they give columns `e ± d` and rows
`e_w^t ± l`; the whole tensor identity gives `d l = 0`.  Thus one factor is common to the two
occurrences.  Since it is a unit as a series and the products agree, the other factor is common
too."

`prodCoeff A B k` is the coefficient of `z^k` of the series product of the column series `A` and the
reversed row series (`B` listed from the last coordinate): the pairing `[z^w](B · x)`.  If the
columns have constant term `1`, the two tensors sum to `2 e ⊗ e_w`, and the products of the two
occurrences agree, then both columns are `e` and both rows are `e_w` (`two_occurrence_final`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

variable {F : Type*} [Field F] {w : ℕ}

/-- The coefficient of `z^k` of the product of a column series and a reversed row. -/
def prodCoeff (A B : Fin (w + 1) → F) (k : ℕ) : F :=
  ∑ i : Fin (w + 1), ∑ m : Fin (w + 1), if (i : ℕ) + m = k then A i * B m.rev else 0

theorem prodCoeff_e0 (B : Fin (w + 1) → F) (k : Fin (w + 1)) :
    prodCoeff (fun i => if i = 0 then (1 : F) else 0) B k = B k.rev := by
  unfold prodCoeff
  rw [Finset.sum_eq_single (0 : Fin (w + 1))]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      have : ¬ (m : ℕ) = (k : ℕ) := fun h => hm (Fin.ext h)
      simp [this]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem prodCoeff_ew (A : Fin (w + 1) → F) (β : F) (k : Fin (w + 1)) :
    prodCoeff A (fun j => if j = Fin.last w then β else 0) k = A k * β := by
  unfold prodCoeff
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : Fin (w + 1))]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      have : ¬ (i : ℕ) = (k : ℕ) := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  · intro m _ hm
    have : m.rev ≠ Fin.last w := by
      intro h
      apply hm
      have := congrArg Fin.rev h
      simpa using this
    simp [this]
  · simp

/-- **`prodCoeff` is the coefficient of a Cauchy product**: for the column `A_i = [z^i] a` and the
reversed row `B_j = [z^{w-j}] b`, `prodCoeff A B k = [z^k] (a b)` for `k ≤ w`. -/
theorem prodCoeff_series (a b : PowerSeries F) {k : ℕ} (hk : k ≤ w) :
    prodCoeff (fun i : Fin (w + 1) => PowerSeries.coeff (i : ℕ) a)
      (fun j : Fin (w + 1) => PowerSeries.coeff (w - (j : ℕ)) b) k =
      PowerSeries.coeff k (a * b) := by
  unfold prodCoeff
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrev : ∀ m : Fin (w + 1), w - ((m.rev : Fin (w + 1)) : ℕ) = (m : ℕ) := by
    intro m; simp only [Fin.val_rev]; omega
  simp only [hrev]
  -- the inner sums pick `m = k - i`
  have hinner : ∀ i : Fin (w + 1), (∑ m : Fin (w + 1), if (i : ℕ) + m = k then
      PowerSeries.coeff (i : ℕ) a * PowerSeries.coeff (m : ℕ) b else 0) =
      if (i : ℕ) ≤ k then PowerSeries.coeff (i : ℕ) a * PowerSeries.coeff (k - (i : ℕ)) b else 0 := by
    intro i
    by_cases hik : (i : ℕ) ≤ k
    · rw [if_pos hik, Finset.sum_eq_single (⟨k - (i : ℕ), by omega⟩ : Fin (w + 1))]
      · simp [Nat.add_sub_cancel' hik]
      · intro m _ hm
        have : ¬ (i : ℕ) + (m : ℕ) = k := by
          intro h
          apply hm
          apply Fin.ext
          simp only
          omega
        simp [this]
      · simp
    · rw [if_neg hik]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg]; omega
  simp only [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ k then
    PowerSeries.coeff i a * PowerSeries.coeff (k - i) b else 0) (w + 1), ← Finset.sum_filter]
  have : (Finset.range (w + 1)).filter (fun i => i ≤ k) = Finset.range (k + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]

/-- **The two-occurrence step.** -/
theorem two_occurrence_final [CharZero F] (A A' B B' : Fin (w + 1) → F)
    (hA0 : A 0 = 1) (hA'0 : A' 0 = 1)
    (hsum : ∀ i j, A i * B j + A' i * B' j = 2 * (if i = 0 ∧ j = Fin.last w then 1 else 0))
    (hprod : ∀ k : Fin (w + 1), prodCoeff A B k = prodCoeff A' B' k) :
    A = (fun i => if i = 0 then (1 : F) else 0) ∧ A' = (fun i => if i = 0 then (1 : F) else 0) ∧
      B = (fun j => if j = Fin.last w then (1 : F) else 0) ∧
      B' = (fun j => if j = Fin.last w then (1 : F) else 0) := by
  classical
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)
  have hind : ∀ i j : Fin (w + 1), (if i = 0 ∧ j = Fin.last w then (1 : F) else 0) =
      (if i = 0 then (1 : F) else 0) * (if j = Fin.last w then (1 : F) else 0) := by
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = Fin.last w <;> simp [hi, hj]
  have hrow0 : ∀ j, B j + B' j = 2 * (if j = Fin.last w then (1 : F) else 0) := by
    intro j
    have := hsum 0 j
    rw [hA0, hA'0, hind] at this
    simpa using this
  have hdiff : ∀ i j, (A i - A' i) * B j =
      2 * ((if i = 0 then (1 : F) else 0) - A' i) * (if j = Fin.last w then (1 : F) else 0) := by
    intro i j
    have h1 := hsum i j
    have h3 := hrow0 j
    rw [hind] at h1
    have : B' j = 2 * (if j = Fin.last w then (1 : F) else 0) - B j := by linear_combination h3
    rw [this] at h1
    linear_combination h1
  by_cases h : ∃ j, j ≠ Fin.last w ∧ B j ≠ 0
  · obtain ⟨j₀, hj₀, hBj₀⟩ := h
    have hAA : ∀ i, A i = A' i := by
      intro i
      have := hdiff i j₀
      rw [if_neg hj₀, mul_zero] at this
      have := (mul_eq_zero.mp this).resolve_right hBj₀
      linear_combination this
    have hAe : ∀ i, A' i = if i = 0 then (1 : F) else 0 := by
      intro i
      have := hdiff i (Fin.last w)
      rw [hAA i, sub_self, zero_mul, if_pos rfl, mul_one] at this
      have h4 : (2 : F) * ((if i = 0 then (1 : F) else 0) - A' i) = 0 := this.symm
      have := (mul_eq_zero.mp h4).resolve_left h2
      linear_combination -this
    have hA : A = (fun i => if i = 0 then (1 : F) else 0) := funext fun i => (hAA i).trans (hAe i)
    have hA' : A' = (fun i => if i = 0 then (1 : F) else 0) := funext hAe
    have hBB : B = B' := by
      funext j
      have := hprod j.rev
      rw [hA, hA', prodCoeff_e0, prodCoeff_e0, Fin.rev_rev] at this
      exact this
    have hB : B = (fun j => if j = Fin.last w then (1 : F) else 0) := by
      funext j
      have := hrow0 j
      rw [← hBB] at this
      have h5 : (2 : F) * B j = 2 * (if j = Fin.last w then (1 : F) else 0) := by
        linear_combination this
      exact mul_left_cancel₀ h2 h5
    exact ⟨hA, hA', hB, hBB ▸ hB⟩
  · push Not at h
    have hBj : ∀ j, B j = if j = Fin.last w then B (Fin.last w) else 0 := by
      intro j
      by_cases hj : j = Fin.last w
      · subst hj; simp
      · rw [if_neg hj]; exact h j hj
    have hB'j : ∀ j, B' j = if j = Fin.last w then 2 - B (Fin.last w) else 0 := by
      intro j
      have h3 := hrow0 j
      by_cases hj : j = Fin.last w
      · subst hj; simp at h3 ⊢; linear_combination h3
      · rw [if_neg hj]
        rw [if_neg hj, mul_zero, h j hj, zero_add] at h3
        exact h3
    set β := B (Fin.last w) with hβ
    have hBf : B = fun j => if j = Fin.last w then β else 0 := funext hBj
    have hB'f : B' = fun j => if j = Fin.last w then 2 - β else 0 := funext hB'j
    have hp : ∀ k, A k * β = A' k * (2 - β) := by
      intro k
      have := hprod k
      rw [hBf, hB'f, prodCoeff_ew, prodCoeff_ew] at this
      exact this
    have hs : ∀ i, A i * β + A' i * (2 - β) = 2 * (if i = 0 then (1 : F) else 0) := by
      intro i
      have := hsum i (Fin.last w)
      rw [hind, if_pos rfl, mul_one] at this
      rw [hB'j (Fin.last w), if_pos rfl] at this
      simpa [hβ] using this
    have hβA : ∀ i, A i * β = if i = 0 then (1 : F) else 0 := by
      intro i
      have h1 := hp i
      have h3 := hs i
      have : (2 : F) * (A i * β) = 2 * (if i = 0 then (1 : F) else 0) := by
        linear_combination h3 + h1
      exact mul_left_cancel₀ h2 this
    have hβ1 : β = 1 := by
      have := hβA 0
      rw [hA0, one_mul, if_pos rfl] at this
      exact this
    have hA : A = (fun i => if i = 0 then (1 : F) else 0) := by
      funext i
      have := hβA i
      rwa [hβ1, mul_one] at this
    have hA' : A' = (fun i => if i = 0 then (1 : F) else 0) := by
      funext i
      have := hp i
      rw [hβ1, hA] at this
      have h6 : A' i = (if i = 0 then (1 : F) else 0) := by
        norm_num at this
        linear_combination -this
      exact h6
    refine ⟨hA, hA', ?_, ?_⟩
    · rw [hBf, hβ1]
    · rw [hB'f, hβ1]; funext j; norm_num

end SkewRestorationClock.Operators
