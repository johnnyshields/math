-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Anchor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Anchor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Anchor.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Border
import SkewRibbonPeriod.Contacts.Leading.Desc
import SkewRibbonPeriod.Contacts.Leading.LabelLeading

/-!
# The anchor block as a sorted board, and the forcing coefficients as determinant quotients

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `eq:contact-anchor-forcing`, `lem:contact-leading`).

The anchor block `D` of a contact system is indexed by the finite sets `anchorRows`, `anchorCols`;
reading both in decreasing order identifies it with the `n × n` matrix `gboard g u v`.  With
`D⁻¹` the transported inverse, `forcingZero` and `forcingOne` times `det D` are the determinants
of bordered boards (`forcingZero_mul_det`, `forcingOne_mul_det`).

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Matrix Finset

/-- The matrix `(g (u i) (v j))`. -/
def gboard {n : ℕ} (g : ℤ → ℤ → ℝ) (u v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g (u i) (v j)

theorem gboard_hr {n : ℕ} (hr : ℤ → ℝ) (u v : Fin n → ℤ) :
    gboard (fun a b => hr (a - b)) u v = board hr u v := rfl

/-- The enumeration of a finite set of integers as an equivalence with its subtype. -/
noncomputable def descEquiv (S : Finset ℤ) {n : ℕ} (h : S.card = n) : Fin n ≃ ↥S :=
  Equiv.ofBijective (fun i => ⟨desc S h i, desc_mem h i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => desc_injective h (congrArg Subtype.val e), by simp [h]⟩)

@[simp] theorem descEquiv_apply_val (S : Finset ℤ) {n : ℕ} (h : S.card = n) (i : Fin n) :
    (descEquiv S h i : ℤ) = desc S h i := rfl

theorem desc_descEquiv_symm (S : Finset ℤ) {n : ℕ} (h : S.card = n) (s : ↥S) :
    desc S h ((descEquiv S h).symm s) = s := by
  have := (descEquiv S h).apply_symm_apply s
  exact congrArg Subtype.val this

section Anchor

variable (g : ℤ → ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ) {n : ℕ}
  (hA : (anchorRows Rw Cl ρ τ).card = n) (hB : (anchorCols Rw Cl ρ τ).card = n)

/-- The anchor block as a matrix on the sorted labels. -/
noncomputable def anchorFin : Matrix (Fin n) (Fin n) ℝ :=
  gboard g (desc (anchorRows Rw Cl ρ τ) hA) (desc (anchorCols Rw Cl ρ τ) hB)

include hA hB in
theorem anchorBlock_eq :
    anchorBlock g Rw Cl ρ τ = (anchorFin g Rw Cl ρ τ hA hB).submatrix
      (descEquiv _ hA).symm (descEquiv _ hB).symm := by
  ext i k
  simp [anchorBlock, anchorFin, gboard, desc_descEquiv_symm]

/-- The inverse of the anchor block, transported from the sorted board. -/
noncomputable def anchorDinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ :=
  ((anchorFin g Rw Cl ρ τ hA hB)⁻¹).submatrix (descEquiv _ hB).symm (descEquiv _ hA).symm

include hA hB in
theorem anchorDinv_mul (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0) :
    anchorDinv g Rw Cl ρ τ hA hB * anchorBlock g Rw Cl ρ τ = 1 := by
  rw [anchorBlock_eq g Rw Cl ρ τ hA hB, anchorDinv, Matrix.submatrix_mul_equiv,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  exact Matrix.submatrix_one_equiv _

include hA hB in
theorem forcingZero_mul_det (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0) (a : ℤ) :
    forcingZero g Rw Cl ρ τ (anchorDinv g Rw Cl ρ τ hA hB) a *
        (anchorFin g Rw Cl ρ τ hA hB).det =
      (bord (anchorFin g Rw Cl ρ τ hA hB) (fun i => g (desc (anchorRows Rw Cl ρ τ) hA i) τ)
        (fun j => g a (desc (anchorCols Rw Cl ρ τ) hB j)) (g a τ)).det := by
  rw [det_bord _ hdet, mul_comm]
  congr 1
  unfold forcingZero anchorDinv
  congr 1
  rw [← Equiv.sum_comp (descEquiv _ hB)]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← Equiv.sum_comp (descEquiv _ hA)]
  simp

include hA hB in
theorem forcingOne_mul_det (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0)
    (hτI : τ ∈ anchorRows Rw Cl ρ τ) (a : ℤ) :
    forcingOne g Rw Cl ρ τ (anchorDinv g Rw Cl ρ τ hA hB) hτI a *
        (anchorFin g Rw Cl ρ τ hA hB).det =
      (bord (anchorFin g Rw Cl ρ τ hA hB)
        (Pi.single ((descEquiv _ hA).symm ⟨τ, hτI⟩) 1)
        (fun j => g a (desc (anchorCols Rw Cl ρ τ) hB j)) 0).det := by
  rw [det_bord _ hdet, mul_comm]
  congr 1
  unfold forcingOne anchorDinv
  rw [zero_sub, ← Equiv.sum_comp (descEquiv _ hB)]
  congr 1
  simp only [dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.submatrix_apply]

end Anchor

end Contacts

end SkewRibbonPeriod
