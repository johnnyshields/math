/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CycShift.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.CyclicMotion
import SkewRestorationClock.Domino.CyclicPeriodSum

/-!
# The phase matrix of `z^d`

For `0 < d ≤ p` the matrix `phaseMat p (z^d)` is a weighted permutation: row `k` has the single entry
`1` at column `k - d` if `d ≤ k`, and the single entry `t` at column `k + p - d` if `k < d`
(`phaseMat_X_pow_mulVec`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino PowerSeries Matrix

variable {K : Type*} [Field K] {p : ℕ}

theorem ite_aux {α : Type*} [Zero α] (a : α) (q j i d : ℕ) :
    (if i ≤ q + j then (if q + j - i = d then a else 0) else 0) =
      if q + j = i + d then a else 0 := by
  by_cases h : q + j = i + d
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h' : i ≤ q + j
    · rw [if_pos h', if_neg (by omega)]
    · rw [if_neg h']

theorem phaseMat_X_pow_apply {d : ℕ} (hd : 0 < d) (hdp : d ≤ p) (j i : Fin p) :
    phaseMat p ((X : K⟦X⟧) ^ d) j i =
      (if (i : ℕ) + d = j then 1 else 0) + (if (i : ℕ) + d = j + p then X else 0) := by
  have hj := j.2
  have hi := i.2
  ext n
  rw [coeff_phaseMat, coeff_X_pow, ite_aux]
  have hp : 0 < p := by omega
  have h1' : 1 ≤ n → p ≤ n * p := fun h => Nat.le_mul_of_pos_left p h
  have h2' : 2 ≤ n → 2 * p ≤ n * p := fun h => by nlinarith
  have h0 : n = 0 → n * p = 0 := fun h => by simp [h]
  have h1'' : n = 1 → n * p = p := fun h => by simp [h]
  generalize n * p = q at h1' h2' h0 h1'' ⊢
  by_cases h1 : (i : ℕ) + d = j
  · have h2 : ¬ ((i : ℕ) + d = j + p) := by omega
    rw [if_pos h1, if_neg h2, add_zero, coeff_one]
    split_ifs <;> first | rfl | omega
  · by_cases h2 : (i : ℕ) + d = j + p
    · rw [if_neg h1, if_pos h2, zero_add, coeff_X]
      split_ifs <;> first | rfl | omega
    · rw [if_neg h1, if_neg h2, add_zero, map_zero]
      split_ifs <;> first | rfl | omega

/-- `phaseMat p (z^d)` acts as a weighted permutation on vectors over `K⟦t⟧`. -/
theorem phaseMat_X_pow_mulVec {d : ℕ} (hd : 0 < d) (hdp : d ≤ p) (w : Fin p → K⟦X⟧) (k : Fin p) :
    (phaseMat p ((X : K⟦X⟧) ^ d) *ᵥ w) k =
      if h : d ≤ (k : ℕ) then w ⟨(k : ℕ) - d, by omega⟩
      else X * w ⟨(k : ℕ) + p - d, by omega⟩ := by
  have hk := k.2
  simp only [Matrix.mulVec, dotProduct, phaseMat_X_pow_apply hd hdp]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(k : ℕ) - d, by omega⟩]
    · simp only
      rw [if_pos (by omega), if_neg (by omega)]
      simp
    · intro i _ hne
      have h1 : ¬ ((i : ℕ) + d = k) := fun e => hne (Fin.ext (by simp; omega))
      have h2 : ¬ ((i : ℕ) + d = k + p) := by have := i.2; omega
      simp [h1, h2]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_single ⟨(k : ℕ) + p - d, by omega⟩]
    · simp only
      rw [if_neg (by omega), if_pos (by omega)]
      simp
    · intro i _ hne
      have h1 : ¬ ((i : ℕ) + d = k) := by have := i.2; omega
      have h2 : ¬ ((i : ℕ) + d = k + p) := fun e => hne (Fin.ext (by simp; omega))
      simp [h1, h2]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The same action after a ring map `f : K⟦t⟧ →+* S`. -/
theorem phaseMat_X_pow_map_mulVec {S : Type*} [CommRing S] (f : K⟦X⟧ →+* S) {d : ℕ} (hd : 0 < d)
    (hdp : d ≤ p) (w : Fin p → S) (k : Fin p) :
    (((phaseMat p ((X : K⟦X⟧) ^ d)).map f) *ᵥ w) k =
      if h : d ≤ (k : ℕ) then w ⟨(k : ℕ) - d, by omega⟩
      else f X * w ⟨(k : ℕ) + p - d, by omega⟩ := by
  have hk := k.2
  have hent : ∀ i : Fin p, ((phaseMat p ((X : K⟦X⟧) ^ d)).map f) k i =
      (if (i : ℕ) + d = k then 1 else 0) + (if (i : ℕ) + d = k + p then f X else 0) := by
    intro i
    rw [Matrix.map_apply, phaseMat_X_pow_apply hd hdp]
    by_cases h1 : (i : ℕ) + d = k
    · have h2 : ¬ ((i : ℕ) + d = k + p) := by omega
      rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      simp
    · by_cases h2 : (i : ℕ) + d = k + p
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        simp
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        simp
  simp only [Matrix.mulVec, dotProduct, hent]
  simp only [add_mul, Finset.sum_add_distrib]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(k : ℕ) - d, by omega⟩, Finset.sum_eq_zero]
    · simp only
      rw [if_pos (by omega)]
      simp
    · intro i _
      have h2 : ¬ ((i : ℕ) + d = k + p) := by have := i.2; omega
      simp [h2]
    · intro i _ hne
      have h1 : ¬ ((i : ℕ) + d = k) := fun e => hne (Fin.ext (by simp; omega))
      simp [h1]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_zero, Finset.sum_eq_single ⟨(k : ℕ) + p - d, by omega⟩]
    · simp only
      rw [if_pos (by omega)]
      simp
    · intro i _ hne
      have h2 : ¬ ((i : ℕ) + d = k + p) := fun e => hne (Fin.ext (by simp; omega))
      simp [h2]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro i _
      have h1 : ¬ ((i : ℕ) + d = k) := by have := i.2; omega
      simp [h1]

end SkewRestorationClock.Compensation
