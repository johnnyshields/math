/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Bordered.lean (proper square)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The determinant of a bordered square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `[z^m] V_B = χ_B`, "the last equality is the Schur complement").

For `F` on `Fin (n+1)` with proper block `P = F[succ, castSucc]` (row `0` and column `n` deleted)
invertible, `det F = (-1)^n det P · χ` with the Schur complement
`χ = F_{0,n} - F_{0,·} P⁻¹ F_{·,n}` (`det_bordered`).  The sign is the sign of the cyclic permutation
of `n + 1` columns that moves the deleted column to the front.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **The bordered determinant formula.** -/
theorem det_bordered (F : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hP : IsUnit (F.submatrix Fin.succ Fin.castSucc).det) :
    F.det = (-1) ^ n * (F.submatrix Fin.succ Fin.castSucc).det *
      (F 0 (Fin.last n) - (fun j : Fin n => F 0 j.castSucc) ⬝ᵥ
        ((F.submatrix Fin.succ Fin.castSucc)⁻¹ *ᵥ fun i : Fin n => F i.succ (Fin.last n))) := by
  set P := F.submatrix Fin.succ Fin.castSucc with hPdef
  let ρ : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} := (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)
  let κ : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} := finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)
  let B : Matrix (Fin n ⊕ PUnit.{1}) (Fin n ⊕ PUnit.{1}) K := F.submatrix ρ.symm κ.symm
  have hB : B = Matrix.fromBlocks P (Matrix.of fun (i : Fin n) (_ : PUnit.{1}) => F i.succ (Fin.last n))
      (Matrix.of fun (_ : PUnit.{1}) (j : Fin n) => F 0 j.castSucc)
      (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => F 0 (Fin.last n)) := by
    ext (i | i) (j | j) <;> simp [B, ρ, κ, hPdef, Matrix.fromBlocks]
  have : Invertible P := invertibleOfIsUnitDet P hP
  have hdetB : B.det = P.det * (F 0 (Fin.last n) - (fun j : Fin n => F 0 j.castSucc) ⬝ᵥ
      (P⁻¹ *ᵥ fun i : Fin n => F i.succ (Fin.last n))) := by
    rw [hB, Matrix.det_fromBlocks₁₁]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      invOf_eq_nonsing_inv]
    simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hψ : (κ.trans ρ.symm) = finRotate (n + 1) := by
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [κ, ρ]
    · simp [κ, ρ, finRotate_succ_apply, Fin.coeSucc_eq_succ]
  have hF : F = (B.submatrix ρ ρ).submatrix id (κ.trans ρ.symm) := by
    ext i j
    simp [B, ρ, κ]
  have h1 : F.det = Equiv.Perm.sign (κ.trans ρ.symm) * B.det := by
    rw [show F.det = ((B.submatrix ρ ρ).submatrix id (κ.trans ρ.symm)).det from congrArg Matrix.det hF,
      Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rw [h1, hψ, sign_finRotate, hdetB]
  simp
  ring

end SkewRestorationClock.Operators
