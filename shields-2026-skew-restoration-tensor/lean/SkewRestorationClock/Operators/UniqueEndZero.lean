/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndZero.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndUpper

/-!
# The top square at displacement zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:top-square`, "for `d = 0` the unit argument suffices").

`top_square_zero`: for `X` with zero first row and no entries above the diagonal (`upper_zero_above`
at `d = 0`), `D` with first row vanishing above `0` and `eq:polar` for all inputs,
`∑ X_{ll}² = D(0,0) ∑ X_{ll}`.  This is `eq:polar` at `u = x = 1`: the left side is
`2 tr(X²) = 2 ∑ X_{ll}²`, the first term of the right side is `2 D(0,0) ∑ X_{ll}` (the multiplier
`M_{D 1}` has constant coefficient `D(0,0)`), and the last term vanishes by the first-row cutoff.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

theorem top_square_zero {K : Type*} [Field K] [CharZero K] {w : ℕ}
    (D X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hrz : ∀ k : Fin (w + 1), 0 < (k : ℕ) → D 0 k = 0) (hX0 : ∀ j, X 0 j = 0)
    (hlow : ∀ a c : Fin (w + 1), a < c → X a c = 0)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act D u) + mulMat w u * mulMat w (act D x)) * X) -
        fapp (D 0) (x * act X u)) :
    ∑ x ∈ range (w + 1), dDiag X 0 x ^ 2 =
      D 0 0 * ∑ x ∈ range (w + 1), dDiag X 0 x := by
  have h := hpolar 1 1
  have hf : fapp (D 0) ((1 : K⟦X⟧) * act X 1) = 0 := by
    have := fapp_top_zero (D 0) X 0 (fun k hk => hrz k hk) hX0
    simpa using this
  rw [hf, sub_zero, mulMat_one, Matrix.one_mul, Matrix.mul_one] at h
  have hsum : ∑ x ∈ range (w + 1), dDiag X 0 x = ∑ i : Fin (w + 1), X i i := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => dDiag X 0 x) (w + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dDiag
    rw [dif_pos (by have := i.2; omega)]
    simp [Fin.ext_iff]
  have hsq : ∑ x ∈ range (w + 1), dDiag X 0 x ^ 2 = ∑ i : Fin (w + 1), X i i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => dDiag X 0 x ^ 2) (w + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dDiag
    rw [dif_pos (by have := i.2; omega)]
    simp [Fin.ext_iff]
  have htr : Matrix.trace (X * X) = ∑ i : Fin (w + 1), X i i ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i, sq]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hl | hl
      · rw [hlow j i hl, mul_zero]
      · rw [hlow i j hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hg : Matrix.trace (mulMat w (act D 1) * X) = D 0 0 * ∑ i : Fin (w + 1), X i i := by
    have := trace_mulMat_diag X (act D 1) 0 (fun k hk => absurd hk (Nat.not_lt_zero _))
      (fun b a hba => hlow b a (by simpa using hba))
    rw [this]
    have hc : coeff 0 (act D (1 : K⟦X⟧)) = D 0 0 := by
      have := coeff_act_X_pow D 0 0 (Nat.succ_pos w) (by omega)
      simpa using this
    rw [hc]
    unfold diagSum
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : Matrix.trace ((1 * mulMat w (act D 1) + 1 * mulMat w (act D 1)) * X) =
      2 * Matrix.trace (mulMat w (act D 1) * X) := by
    rw [Matrix.one_mul, Matrix.add_mul, Matrix.trace_add]; ring
  rw [h3, hg, htr] at h
  rw [hsum, hsq]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  linear_combination h

end SkewRestorationClock.Operators
