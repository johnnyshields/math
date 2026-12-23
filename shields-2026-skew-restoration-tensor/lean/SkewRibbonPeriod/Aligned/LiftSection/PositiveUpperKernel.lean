-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveUpperKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveUpperKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveUpperKernel.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The signed maximal minors form the left kernel

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:gradient-product`).

For an `(n+1) × n` matrix `M`, the vector `w_i = (-1)^i det M_{\hat i}` of signed maximal minors
(row `i` deleted) satisfies `w^T M = 0`.  Applied to the row-probe matrix at the positive section
with its last column deleted, `w_{i₀} / w_0` is the ratio of the contact cofactor to the top
cofactor (`scripts/check_positive_upper_kernel.py`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- **Signed maximal minors lie in the left kernel.** -/
theorem signedMinors_vecMul (M : Matrix (Fin (n + 1)) (Fin n) K) :
    Matrix.vecMul (fun i : Fin (n + 1) => (-1 : K) ^ (i : ℕ) * (M.submatrix i.succAbove id).det)
      M = 0 := by
  funext k
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i c => Fin.lastCases (M i k) (fun c' => M i c') c with hB
  have hdet : B.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := k.castSucc) (j := Fin.last n)
      (by simp)
    intro i
    simp [hB]
  have hsub : ∀ i : Fin (n + 1),
      B.submatrix i.succAbove (Fin.last n).succAbove = M.submatrix i.succAbove id := by
    intro i; ext a b
    simp [hB, Fin.succAbove_last]
  have hexp := Matrix.det_succ_column B (Fin.last n)
  rw [hdet] at hexp
  have hs : ∀ i : Fin (n + 1), (-1 : K) ^ ((i : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ)) *
      B i (Fin.last n) * (B.submatrix i.succAbove (Fin.last n).succAbove).det =
      (-1) ^ n * ((-1 : K) ^ (i : ℕ) * (M.submatrix i.succAbove id).det * M i k) := by
    intro i
    rw [hsub i, Fin.val_last, pow_add]
    simp only [hB, Matrix.of_apply, Fin.lastCases_last]
    ring
  simp only [hs] at hexp
  rw [← Finset.mul_sum] at hexp
  have hunit : IsUnit ((-1 : K) ^ n) := (isUnit_one.neg).pow n
  simp only [Pi.zero_apply, Matrix.vecMul, dotProduct]
  exact ((hunit.mul_right_eq_zero).1 hexp.symm)

end SkewRibbonPeriod
