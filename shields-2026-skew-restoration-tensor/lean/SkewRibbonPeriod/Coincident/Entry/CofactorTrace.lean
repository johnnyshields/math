-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/CofactorTrace.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/CofactorTrace.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/CofactorTrace.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.DetDerivation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The cofactor sum as a trace against the inverse

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): the derivative of a determinant,
`∑_{i,j} E_{ij} cof(A)_{ij}`, equals `det A · ∑_{i,j} E_{ij} (A⁻¹)_{ji}` when `det A` is a unit, so
the clock acts on the specialized top determinant through the inverse blocks of `A`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n] {S : Type*} [CommRing S]

theorem cof_eq_adjugate (A : Matrix n n S) (i j : n) : cof A i j = A.adjugate j i := by
  unfold cof
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp

theorem adjugate_eq_det_smul_inv (A : Matrix n n S) (h : IsUnit A.det) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ h, one_smul]

theorem cof_eq_det_mul_inv (A : Matrix n n S) (h : IsUnit A.det) (i j : n) :
    cof A i j = A.det * A⁻¹ j i := by
  rw [cof_eq_adjugate, adjugate_eq_det_smul_inv A h]
  simp

/-- **The cofactor sum as a trace.** -/
theorem sum_cof_eq_det_mul_trace (A E : Matrix n n S) (h : IsUnit A.det) :
    ∑ i, ∑ j, E i j * cof A i j = A.det * ∑ i, ∑ j, E i j * A⁻¹ j i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cof_eq_det_mul_inv A h]
  ring

end SkewRibbonPeriod
