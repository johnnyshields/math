/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairFLinear.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.Pair20

/-!
# The prime of the `N = 20` pair as a linear form in its top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).

`pairF` is the minor of `{2, 3, 5}` against `{0, 1, 3}`: `pairF = h₁ h₅ + (h₂³ - h₂ h₄ - h₁ h₂ h₃)`.
It is linear in the top letter `h₅` with the nonzero coefficient `h₁`, which does not involve `h₅`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Windows MvPolynomial

theorem pairF_expand : pairF = X (1 : ℕ+) * X (5 : ℕ+) +
    (X (2 : ℕ+) ^ 3 - X (2 : ℕ+) * X (4 : ℕ+) - X (1 : ℕ+) * X (2 : ℕ+) * X (3 : ℕ+)) := by
  rw [pairF_eq_minor]
  have hr : ({2, 3, 5} : Finset ℕ) = Finset.univ.image (![2, 3, 5] : Fin 3 → ℕ) := by decide
  have hc : ({0, 1, 3} : Finset ℕ) = Finset.univ.image (![0, 1, 3] : Fin 3 → ℕ) := by decide
  rw [hr, hc, bd_of_enum _ _ _ (by decide) (by decide), Matrix.det_fin_three]
  simp [toep, hh, hPos]
  ring


theorem pairF_linear : ∃ cP r : Lambda, pairF = cP * X (5 : ℕ+) + r ∧ cP ≠ 0 ∧
    (5 : ℕ+) ∉ cP.vars ∧ (5 : ℕ+) ∉ r.vars := by
  refine ⟨X (1 : ℕ+), X (2 : ℕ+) ^ 3 - X (2 : ℕ+) * X (4 : ℕ+) -
    X (1 : ℕ+) * X (2 : ℕ+) * X (3 : ℕ+), by rw [pairF_expand], X_ne_zero _, ?_, ?_⟩
  · rw [vars_X]; decide
  · intro h
    have h1 := vars_sub_subset _ h
    simp only [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · have := vars_sub_subset _ h1
      simp only [Finset.mem_union] at this
      rcases this with h3 | h3
      · have := vars_pow _ _ h3
        rw [vars_X] at this; revert this; decide
      · have := vars_mul _ _ h3
        simp only [Finset.mem_union, vars_X] at this; revert this; decide
    · have := vars_mul _ _ h1
      simp only [Finset.mem_union] at this
      rcases this with h3 | h3
      · have := vars_mul _ _ h3
        simp only [Finset.mem_union, vars_X] at this; revert this; decide
      · rw [vars_X] at h3; revert h3; decide

end SkewRestorationClock.Cell
