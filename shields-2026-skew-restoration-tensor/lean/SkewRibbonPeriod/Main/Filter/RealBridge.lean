-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/RealBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/RealBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/RealBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Numerator
import SkewRibbonPeriod.Contacts.Leading.LabelLeading

/-!
# The label forcing in an arbitrary enumeration of the anchor lists

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, `eq:local-pole-data`).

The forcing coefficient `forcingZero` of the contact system is stated against the inverse
`anchorDinv` of the anchor block on the sorted labels.  Enumerating the anchor rows and columns by
any equivalences with `Fin n` gives the same coefficient as a Schur complement
`g(z, τ) - m K⁻¹ b` of the enumerated matrix `K` (`forcingZero_eq_schur`).

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Matrix Finset

variable (g : ℤ → ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ) {n : ℕ}
  (hA : (anchorRows Rw Cl ρ τ).card = n) (hB : (anchorCols Rw Cl ρ τ).card = n)
  (eR : Fin n ≃ ↥(anchorRows Rw Cl ρ τ)) (eC : Fin n ≃ ↥(anchorCols Rw Cl ρ τ))

/-- The anchor block in the enumeration `eR`, `eC`. -/
noncomputable def enumBlock : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => g (eR j) (eC k)

include hA hB in
theorem anchorFin_eq_submatrix :
    anchorFin g Rw Cl ρ τ hA hB =
      (enumBlock g Rw Cl ρ τ eR eC).submatrix
        (fun i => eR.symm (descEquiv _ hA i)) (fun j => eC.symm (descEquiv _ hB j)) := by
  ext i j
  simp [anchorFin, gboard, enumBlock]

include hA hB in
theorem enumBlock_det_ne_zero (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0) :
    (enumBlock g Rw Cl ρ τ eR eC).det ≠ 0 := by
  intro h0
  apply hdet
  rw [anchorFin_eq_submatrix g Rw Cl ρ τ hA hB eR eC]
  set M := enumBlock g Rw Cl ρ τ eR eC
  set e1 : Equiv.Perm (Fin n) := (descEquiv _ hA).trans eR.symm
  set e2 : Equiv.Perm (Fin n) := (descEquiv _ hB).trans eC.symm
  have : M.submatrix (fun i => eR.symm (descEquiv _ hA i)) (fun j => eC.symm (descEquiv _ hB j))
      = (M.submatrix e1 id).submatrix id e2 := by ext i j; simp [e1, e2]
  rw [this, Matrix.det_permute', Matrix.det_permute, h0]
  simp

include hA hB in
theorem anchorDinv_eq (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0) :
    anchorDinv g Rw Cl ρ τ hA hB =
      ((enumBlock g Rw Cl ρ τ eR eC)⁻¹).submatrix eC.symm eR.symm := by
  set K := enumBlock g Rw Cl ρ τ eR eC with hK
  have hKdet : IsUnit K.det :=
    isUnit_iff_ne_zero.mpr (enumBlock_det_ne_zero g Rw Cl ρ τ hA hB eR eC hdet)
  have hBK : anchorBlock g Rw Cl ρ τ = K.submatrix eR.symm eC.symm := by
    ext i k; simp [anchorBlock, hK, enumBlock]
  have h0 : (K⁻¹.submatrix eC.symm eR.symm) * anchorBlock g Rw Cl ρ τ = 1 := by
    rw [hBK, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hKdet]
    exact Matrix.submatrix_one_equiv _
  have h1 := anchorDinv_mul g Rw Cl ρ τ hA hB hdet
  have hcard : Fintype.card ↥(anchorRows Rw Cl ρ τ) = Fintype.card ↥(anchorCols Rw Cl ρ τ) := by
    simp [hA, hB]
  have h2 : anchorBlock g Rw Cl ρ τ * anchorDinv g Rw Cl ρ τ hA hB = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (R := ℝ) (A := anchorDinv g Rw Cl ρ τ hA hB)
      (B := anchorBlock g Rw Cl ρ τ) (eq := hcard.symm)).mp h1
  calc anchorDinv g Rw Cl ρ τ hA hB
      = (K⁻¹.submatrix eC.symm eR.symm * anchorBlock g Rw Cl ρ τ) * anchorDinv g Rw Cl ρ τ hA hB := by
        rw [h0, Matrix.one_mul]
    _ = K⁻¹.submatrix eC.symm eR.symm := by
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]

include hA hB in
/-- **The core-contact forcing as a Schur complement of the enumerated block.** -/
theorem forcingZero_eq_schur (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0) (z : ℤ) :
    forcingZero g Rw Cl ρ τ (anchorDinv g Rw Cl ρ τ hA hB) z =
      g z τ - (fun k => g z (eC k)) ⬝ᵥ
        ((enumBlock g Rw Cl ρ τ eR eC)⁻¹ *ᵥ fun j => g (eR j) τ) := by
  unfold forcingZero
  rw [anchorDinv_eq g Rw Cl ρ τ hA hB eR eC hdet]
  congr 1
  rw [← Equiv.sum_comp eC]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Equiv.sum_comp eR]
  simp [Matrix.mulVec, dotProduct]

section Labels

variable (ρ' κ' : Fin n → ℤ) (hρi : Function.Injective ρ') (hκi : Function.Injective κ')
  (hρm : ∀ j, ρ' j ∈ anchorRows Rw Cl ρ τ) (hκm : ∀ k, κ' k ∈ anchorCols Rw Cl ρ τ)

/-- The enumeration of the anchor rows by labels. -/
noncomputable def rowEnum : Fin n ≃ ↥(anchorRows Rw Cl ρ τ) :=
  Equiv.ofBijective (fun j => ⟨ρ' j, hρm j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => hρi (congrArg Subtype.val e), by simp [hA]⟩)

/-- The enumeration of the anchor columns by labels. -/
noncomputable def colEnum : Fin n ≃ ↥(anchorCols Rw Cl ρ τ) :=
  Equiv.ofBijective (fun j => ⟨κ' j, hκm j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => hκi (congrArg Subtype.val e), by simp [hB]⟩)

include hA hB hρi hρm hκi hκm in
/-- **The contact forcing in an enumeration by labels.** -/
theorem forcingZero_eq_schur_labels
    (hdet : (anchorFin g Rw Cl ρ τ hA hB).det ≠ 0) (z : ℤ) :
    forcingZero g Rw Cl ρ τ (anchorDinv g Rw Cl ρ τ hA hB) z =
      g z τ - (fun k => g z (κ' k)) ⬝ᵥ
        ((Matrix.of fun j k => g (ρ' j) (κ' k))⁻¹ *ᵥ fun j => g (ρ' j) τ) := by
  rw [forcingZero_eq_schur g Rw Cl ρ τ hA hB
    (rowEnum Rw Cl ρ τ hA ρ' hρi hρm) (colEnum Rw Cl ρ τ hB κ' hκi hκm) hdet]
  rfl

end Labels

end Contacts

end SkewRibbonPeriod
