/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/WindowFlags.lean (cited tensor)
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Flag detection from a triangular gauge

Formalizes the row-span test in `shields-2026-skew-restoration-tensor.tex`, «Reading the ends»
(`subsec:reading`, `lem:windows-test`). A missing seat gives a row dependence after undoing the
lower triangular gauge. An occupied seat gives an independent row, witnessed by its gauged column.
-/

namespace SkewRestorationTensor

variable {K : Type*} [Field K] {n : ℕ}

/-- Keep the columns at and after the tested index. -/
def rowSuffix (i : Fin n) (v : Fin n → K) : Fin n → K :=
  fun j ↦ if i ≤ j then v j else 0

/-- The earlier rows, restricted to the columns that the tested row can see. -/
def priorRows (P : Matrix (Fin n) (Fin n) K) (i : Fin n) : Submodule K (Fin n → K) :=
  Submodule.span K {r | ∃ j < i, r = rowSuffix i (P j)}

/-- When undoing the lower gauge gives a zero row, that row has no new span. -/
theorem row_mem_priorRows_of_ungauged_zero {P U : Matrix (Fin n) (Fin n) K} (i : Fin n)
    (hLower : ∀ j, i < j → U i j = 0) (hDiag : U i i ≠ 0)
    (hZero : ∀ c, (U * P) i c = 0) : rowSuffix i (P i) ∈ priorRows P i := by
  classical
  let earlier : Finset (Fin n) := Finset.univ.filter (· < i)
  let v : Fin n → K := ∑ j ∈ earlier, U i j • rowSuffix i (P j)
  have hv : v ∈ priorRows P i := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
  have heq : U i i • rowSuffix i (P i) + v = 0 := by
    ext c
    by_cases hc : i ≤ c
    · have hsplit : ∑ j : Fin n, U i j * P j c = U i i * P i c + ∑ j ∈ earlier, U i j * P j c := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j => j < i)]
        have hle : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), U i j * P j c = U i i * P i c := by
          apply Finset.sum_eq_single i
          · intro j hj hji
            have hj' : i < j := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hj).2) hji.symm
            rw [hLower j hj', zero_mul]
          · simp
        rw [hle, add_comm]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Finset.sum_apply, rowSuffix, ite_eq_left hc, Matrix.mul_apply, hsplit] using hZero c
    · simp [v, rowSuffix, hc]
  have hneg : U i i • rowSuffix i (P i) = -v := eq_neg_of_add_eq_zero_left heq
  have hmem : U i i • rowSuffix i (P i) ∈ priorRows P i := by
    rw [hneg]
    exact Submodule.neg_mem _ hv
  simpa [smul_smul, hDiag] using Submodule.smul_mem (priorRows P i) (U i i)⁻¹ hmem

/-- A fixed gauged column witnesses a jump in the restricted row span. -/
theorem row_not_mem_priorRows_of_fixed_column {P G : Matrix (Fin n) (Fin n) K} (i : Fin n)
    (hLower : ∀ j, j < i → G j i = 0) (hDiag : G i i ≠ 0)
    (hFix : ∀ j, (P * G) j i = G j i) : rowSuffix i (P i) ∉ priorRows P i := by
  let evalColumn : (Fin n → K) →ₗ[K] K :=
    { toFun := fun r => ∑ k, r k * G k i
      map_add' := fun r s => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a r => by simp [mul_assoc, Finset.mul_sum] }
  have hEval (j : Fin n) : evalColumn (rowSuffix i (P j)) = G j i := by
    rw [← hFix, Matrix.mul_apply]
    change (∑ k, rowSuffix i (P j) k * G k i) = _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : i ≤ k
    · simp only [rowSuffix, ite_eq_left hk]
    · rw [hLower k (lt_of_not_ge hk), mul_zero, mul_zero]
  have hKer : priorRows P i ≤ LinearMap.ker evalColumn := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change evalColumn (rowSuffix i (P j)) = 0
    rw [hEval, hLower j hj]
  intro hi
  have he := hKer hi
  change evalColumn (rowSuffix i (P i)) = 0 at he
  exact hDiag ((hEval i).symm.trans he)

/-- For a projection with the stated image gauge, precisely the occupied seats add a new row to
the restricted row span. The same test applies to a complementary projection using its gauge. -/
theorem row_not_mem_priorRows_iff_seat {P G U : Matrix (Fin n) (Fin n) K}
    (seats : Set (Fin n)) (i : Fin n)
    (hULower : ∀ j, i < j → U i j = 0) (hUDiag : U i i ≠ 0)
    (hGLower : ∀ j, j < i → G j i = 0) (hGDiag : i ∈ seats → G i i ≠ 0)
    (hZero : i ∉ seats → ∀ c, (U * P) i c = 0)
    (hFix : i ∈ seats → ∀ j, (P * G) j i = G j i) :
    rowSuffix i (P i) ∉ priorRows P i ↔ i ∈ seats := by
  constructor
  · intro hi
    by_contra hs
    exact hi (row_mem_priorRows_of_ungauged_zero i hULower hUDiag (hZero hs))
  · intro hs
    exact row_not_mem_priorRows_of_fixed_column i hGLower (hGDiag hs) (hFix hs)

end SkewRestorationTensor
