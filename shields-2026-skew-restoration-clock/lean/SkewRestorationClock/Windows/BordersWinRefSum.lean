/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsPerIndex

/-!
# The reference sum of the mate is the paired sum of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`, `lem:transverse`): "The sums of the two corners agree across boards,
as do the reference sums, but the signed differences `δ_i = λ_i⁺ - λ_i⁻` need not agree."

* `HeadSplit.refSum_eq`: for a head split `S` and source heads `Fp t`, `Fm t` whose sum is the sum of
  the mate heads at `t` (the common paired sum `P⁺ + P⁻`), the reference sum `A + A^*` equals
  `Fp t + Fm t` modulo `K E_0`, for every internal index.  No orientation and no comparison of the
  individual heads with the source is used.
* `quad_sum_split`: `A T A + B T B = ½ ((A + B) T (A + B) + (A - B) T (A - B))`: the sum
  `A + B` fixes the linear part of the reference answer `L T (1 - L)` summed over the two reads and
  the quadratic part through `D T D`, `D = A - B`; `sum_not_determine_quad` is a two-by-two instance
  in which two pairs with the same sum have different `A T A + B T B`.  So the equality of the
  reference sums alone does not give the equality of the paired reference answers: the
  differences `D` (equivalently the individual references modulo `E_0`) enter.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- **The reference sum is the source paired sum modulo `E_0`.** -/
theorem HeadSplit.refSum_eq (S : HeadSplit w W M)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hcommon : ∀ t, S.Bp t + S.Bm t = Fp t + Fm t) (t : ℕ) :
    ∃ c : K, S.A + adj (gram w W) S.A = Fp t + Fm t + c • E0 w W := by
  refine ⟨-(S.lamP t + S.lamM t), ?_⟩
  have h := hcommon t
  rw [S.plus t, S.minus t] at h
  rw [← h]
  module

/-- **The sum fixes the linear part, and the quadratic part only through `D T D`.** -/
theorem quad_sum_split {n : Type*} [Fintype n] [DecidableEq n] (A B T : Matrix n n K)
    (h2 : (2 : K) ≠ 0) :
    A * T * A + B * T * B =
      (1 / 2 : K) • ((A + B) * T * (A + B) + (A - B) * T * (A - B)) := by
  have : (2 : K) • (A * T * A + B * T * B) =
      (A + B) * T * (A + B) + (A - B) * T * (A - B) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul]
    abel
  rw [← this, smul_smul, one_div, inv_mul_cancel₀ h2, one_smul]

/-- **Equal sums, different quadratic parts**, for two pairs of complementary projections:
`A = E₁₁`, `B = E₂₂` and the two orthogonal rank-one projections onto `(1, 1)`, `(1, -1)` have the
sum `I`; with `T = E₁₁` the sums `A T A + B T B` are `E₁₁` and `½ I`. -/
theorem sum_not_determine_quad :
    ∃ (A B A' B' T : Matrix (Fin 2) (Fin 2) ℚ), A * A = A ∧ B * B = B ∧ A' * A' = A' ∧
      B' * B' = B' ∧ A + B = A' + B' ∧
      A * T * A + B * T * B ≠ A' * T * A' + B' * T * B' := by
  refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], !![1/2, 1/2; 1/2, 1/2], !![1/2, -1/2; -1/2, 1/2],
    !![1, 0; 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this

end SkewRestorationClock.Operators
