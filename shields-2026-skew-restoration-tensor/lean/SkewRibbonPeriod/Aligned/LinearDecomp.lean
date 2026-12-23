-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LinearDecomp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LinearDecomp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LinearDecomp.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.GenSpan
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# A polynomial of degree one in a generator is affine in it

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

If `P` has degree one in `h_R`, then `P = a h_R + b` with `a ≠ 0` and `a`, `b` free of `h_R`.  The
coefficients are the two coefficients of `P` viewed as a polynomial in `h_R` over the remaining
generators.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

theorem optionEquivLeft_rename_some {S : Type*} (c : MvPolynomial S ℚ) :
    optionEquivLeft ℚ S (rename some c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp, optionEquivLeft_X_some]

theorem rename_val_mem_supported {R : ℕ+} (c : MvPolynomial {k : ℕ+ // k ≠ R} ℚ) :
    (rename (Subtype.val : {k : ℕ+ // k ≠ R} → ℕ+) c : Lambda) ∈
      supported ℚ {k : ℕ+ | k ≠ R} := by
  rw [mem_supported]
  intro k hk
  have := vars_rename (Subtype.val : {k : ℕ+ // k ≠ R} → ℕ+) c (Finset.mem_coe.1 hk)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 this
  exact j.2

/-- **Linear decomposition.**  `degreeOf R P = 1` gives `P = a h_R + b`, `a ≠ 0`, `a`, `b` free of
`h_R`. -/
theorem exists_linear_decomp {P : Lambda} {R : ℕ+} (h : P.degreeOf R = 1) :
    ∃ a b : Lambda, a ∈ supported ℚ {k : ℕ+ | k ≠ R} ∧ b ∈ supported ℚ {k : ℕ+ | k ≠ R} ∧
      a ≠ 0 ∧ P = a * X R + b := by
  classical
  set e := Equiv.optionSubtypeNe R with he
  set Q : MvPolynomial (Option {k : ℕ+ // k ≠ R}) ℚ := rename e.symm P with hQ
  set pQ := optionEquivLeft ℚ {k : ℕ+ // k ≠ R} Q with hpQ
  have hnat : pQ.natDegree = 1 := by
    rw [hpQ, hQ, ← degreeOf_eq_natDegree]; exact h
  have hdec := Polynomial.eq_X_add_C_of_natDegree_le_one hnat.le
  set c1 := pQ.coeff 1 with hc1
  set c0 := pQ.coeff 0 with hc0
  have hc1ne : c1 ≠ 0 := by
    have : pQ.leadingCoeff ≠ 0 := by
      intro h0; rw [Polynomial.leadingCoeff_eq_zero] at h0
      rw [h0] at hnat; simp at hnat
    rwa [Polynomial.leadingCoeff, hnat] at this
  have hQeq : Q = rename some c1 * X none + rename some c0 := by
    apply (optionEquivLeft ℚ {k : ℕ+ // k ≠ R}).injective
    rw [← hpQ, hdec]
    simp [optionEquivLeft_rename_some, optionEquivLeft_X_none]
  have hP : P = rename (Subtype.val : {k : ℕ+ // k ≠ R} → ℕ+) c1 * X R +
      rename (Subtype.val : {k : ℕ+ // k ≠ R} → ℕ+) c0 := by
    have h1 := congrArg (rename e) hQeq
    rw [hQ, rename_rename] at h1
    have h2 : (e ∘ e.symm) = id := by ext x; simp
    rw [h2, rename_id] at h1
    have h1' : P = _ := h1
    rw [h1']
    simp only [map_add, map_mul, rename_rename, rename_X]
    have hn : e none = R := by simp [he]
    have hs : (e ∘ some : {k : ℕ+ // k ≠ R} → ℕ+) = Subtype.val := by ext x; simp [he]
    rw [hn, hs]
  refine ⟨_, _, rename_val_mem_supported c1, rename_val_mem_supported c0, ?_, hP⟩
  intro h0
  exact hc1ne (rename_injective _ Subtype.val_injective (by rw [h0, map_zero]))

end SkewRibbonPeriod
