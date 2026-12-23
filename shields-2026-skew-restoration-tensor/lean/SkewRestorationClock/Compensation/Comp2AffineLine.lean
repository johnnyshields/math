/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2AffineLine.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Projection

/-!
# An actual padded inverse on the affine line between two native choices is one of them

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`eq:flags` and `lem:native-pair`, proof): "any actual cut projection on the affine line between
these two choices is one of them, by a differing indicator after undoing the gauges" and
"Subtraction leaves the companion on the native affine line, so `eq:flags` identifies it too".

For padded inverses `L₀`, `L₁` of one matrix `M` with different flag sets, a padded inverse `L`
on the line `L₀ + c (L₁ - L₀)` has `c = 0` or `c = 1`, so `L = L₀` or `L = L₁`
(`padded_on_affine_line`): the diagonal of `L M` is the indicator of the column flags
(`IsPaddedInverse.flags_left`) and is affine in `c`, so it takes the value `1 - c` or `c` at a seat
where the two choices differ.  This is the exact statement; `heads_eq_of_pv_eq` is not used.
`gauged_on_affine_line` undoes a pair of two-sided gauges first.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators

section Line

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  {M L L₀ L₁ : Matrix n n K} {C I C₀ I₀ C₁ I₁ : Finset n}

/-- **A padded inverse on the affine line between two padded inverses with different flags is one of
them.** -/
theorem padded_on_affine_line (hL : IsPaddedInverse M L C I) (h₀ : IsPaddedInverse M L₀ C₀ I₀)
    (h₁ : IsPaddedInverse M L₁ C₁ I₁) (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁) (c : K)
    (hline : L = L₀ + c • (L₁ - L₀)) : L = L₀ ∨ L = L₁ := by
  have key : c = 0 ∨ c = 1 := by
    rcases hne with hC | hI
    · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ C₀ ↔ j ∈ C₁) := by
        by_contra hcon
        exact hC (Finset.ext fun j => not_not.mp (fun h => hcon ⟨j, h⟩))
      have e0 := h₀.flags_left j
      have e1 := h₁.flags_left j
      have e := hL.flags_left j
      have hd : (L * M) j j = (L₀ * M) j j + c * ((L₁ * M) j j - (L₀ * M) j j) := by
        rw [hline]
        simp only [add_mul, smul_mul_assoc, sub_mul, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sub_apply, smul_eq_mul]
      rw [e, e0, e1] at hd
      by_cases a0 : j ∈ C₀ <;> by_cases a1 : j ∈ C₁ <;> by_cases a : j ∈ C <;>
        simp [a0, a1, a] at hd hj <;> grind
    · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ I₀ ↔ j ∈ I₁) := by
        by_contra hcon
        exact hI (Finset.ext fun j => not_not.mp (fun h => hcon ⟨j, h⟩))
      have e0 := h₀.flags_right j
      have e1 := h₁.flags_right j
      have e := hL.flags_right j
      have hd : (M * L) j j = (M * L₀) j j + c * ((M * L₁) j j - (M * L₀) j j) := by
        rw [hline]
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.add_apply,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [e, e0, e1] at hd
      by_cases a0 : j ∈ I₀ <;> by_cases a1 : j ∈ I₁ <;> by_cases a : j ∈ I <;>
        simp [a0, a1, a] at hd hj <;> grind
  rcases key with rfl | rfl
  · left; rw [hline]; simp
  · right; rw [hline]; simp

/-- **The same for the gauged heads**: undo the two-sided gauges `Gl`, `Gr` (with inverses `Gl'`,
`Gr'`) first. -/
theorem gauged_on_affine_line {Gl Gr Gl' Gr' : Matrix n n K} (hGl : Gl' * Gl = 1)
    (hGr : Gr * Gr' = 1) (hL : IsPaddedInverse M L C I) (h₀ : IsPaddedInverse M L₀ C₀ I₀)
    (h₁ : IsPaddedInverse M L₁ C₁ I₁) (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁) (c : K)
    (hline : Gl * L * Gr = Gl * L₀ * Gr + c • (Gl * L₁ * Gr - Gl * L₀ * Gr)) :
    L = L₀ ∨ L = L₁ := by
  have e : ∀ Q : Matrix n n K, Gl' * (Gl * Q * Gr) * Gr' = Q := by
    intro Q
    calc Gl' * (Gl * Q * Gr) * Gr' = (Gl' * Gl) * Q * (Gr * Gr') := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [hGl, hGr, Matrix.one_mul, Matrix.mul_one]
  refine padded_on_affine_line hL h₀ h₁ hne c ?_
  have := congrArg (fun Q => Gl' * Q * Gr') hline
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, e] at this
  exact this

end Line

end SkewRestorationClock.Compensation
