/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.OrdPinInputsJ
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The neutral fixed solution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: step 1 of the neutral
point construction.  For an invertible square system `A g = -c` whose right-hand side `c` is the
column that would replace the column `j₀` of `A`, the solution has `g j₀ ≠ 0` exactly when the
replaced matrix is invertible.

* `neutral_solution_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem neutral_solution_exists (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0)
    (c : Fin n → K) : ∃ g : Fin n → K, A *ᵥ g = -c := by
  refine ⟨A⁻¹ *ᵥ (-c), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]

/-- **`g j₀ ≠ 0`** when replacing the column `j₀` of `A` by `c` gives an invertible matrix. -/
theorem neutral_solution_ne_zero (A : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (j₀ : Fin n)
    (hA' : (A.updateCol j₀ c).det ≠ 0) (g : Fin n → K) (hg : A *ᵥ g = -c) : g j₀ ≠ 0 := by
  intro h0
  apply hA'
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Function.update g j₀ 1, ?_, ?_⟩
  · intro h
    have := congrFun h j₀
    simp at this
  · funext i
    have e := congrFun hg i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at e ⊢
    have hsplit : ∀ F : Fin n → K, ∑ j, F j = F j₀ + ∑ j ∈ Finset.univ.erase j₀, F j :=
      fun F => (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
    rw [hsplit] at e ⊢
    simp only [Matrix.updateCol_apply, Function.update_self, if_true, h0, mul_zero, zero_add,
      mul_one, Pi.zero_apply] at e ⊢
    have e2 : ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then c i else A i j) * Function.update g j₀ 1 j =
        ∑ j ∈ Finset.univ.erase j₀, A i j * g j :=
      Finset.sum_congr rfl (fun j hj => by
        have hj' : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [hj', Function.update_of_ne hj'])
    rw [e2, e]
    simp

end SkewRibbonRecognition
