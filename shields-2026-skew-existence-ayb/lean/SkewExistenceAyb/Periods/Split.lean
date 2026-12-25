/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.Increments

/-!
# Splitting a high start into two safe positions

The splitting step inside `lem:original-stop` (and the same step for the lower terminal lists
of `prop:stopped-period`).
-/

namespace SkewExistenceAyb

/-- Let `C` be a list on a finite cycle with no nonzero period, odd about `ξ`, and let `j ≠ ξ`.
Then `j` splits as `i + (j - i)` with both positions off `ξ` and `C i + C (j - i) ≠ 0`.
This is the split used at a higher safe start in the proof of `lem:original-stop`. -/
theorem exists_safe_split {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]
    {C : G → K} {ξ j : G} (hodd : ∀ x, C (ξ - x) = -C x)
    (hper : ∀ a : G, (∀ x, C (x + a) = C x) → a = 0) (hj : j ≠ ξ) :
    ∃ i, i ≠ ξ ∧ j - i ≠ ξ ∧ C i + C (j - i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hC : ∀ i, C (j - i) = -C (i + (ξ - j)) := by
    intro i
    rw [← hodd]
    congr 1
    abel
  refine hj ?_
  have : ξ - j = 0 := by
    refine hper _ (forall_increment_eq_zero (u := ξ) (v := j - ξ) ?_ ?_ ?_)
    · intro w hw
      rw [← two_mul] at hw
      exact (mul_eq_zero.1 hw).resolve_left two_ne_zero
    · intro i hi hi'
      have h := hcon i hi (fun e => hi' (by rw [← e]; abel))
      rw [hC, ← sub_eq_add_neg, sub_eq_zero] at h
      exact h.symm
    · have h1 : C (ξ + (ξ - j)) = -C (j - ξ) := by
        rw [← hodd]
        congr 1
        abel
      have h2 : C ξ = -C 0 := by simpa using hodd 0
      have h3 : j - ξ + (ξ - j) = 0 := by abel
      rw [h1, h2, h3]
      ring
  exact (sub_eq_zero.1 this).symm

/-- The hypotheses of `exists_safe_split` are satisfiable. -/
example : ∃ C : ZMod 3 → ℚ, (∀ x, C (0 - x) = -C x) ∧
    (∀ a : ZMod 3, (∀ x, C (x + a) = C x) → a = 0) ∧ (1 : ZMod 3) ≠ 0 := by
  refine ⟨(![0, 1, -1] : Fin 3 → ℚ), ?_, ?_, by decide⟩
  · intro x
    change Fin 3 at x
    fin_cases x
    · change (0 : ℚ) = -0
      norm_num
    · change (-1 : ℚ) = -1
      rfl
    · change (1 : ℚ) = -(-1)
      norm_num
  · intro a ha
    have h := ha 0
    change Fin 3 at a
    fin_cases a
    · rfl
    · exact absurd (show (1 : ℚ) = 0 from h) one_ne_zero
    · exact absurd (show (-1 : ℚ) = 0 from h) (neg_ne_zero.2 one_ne_zero)

end SkewExistenceAyb
