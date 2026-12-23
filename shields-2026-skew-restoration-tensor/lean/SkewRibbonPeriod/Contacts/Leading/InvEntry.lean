-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/InvEntry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/InvEntry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/InvEntry.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.SelfResidual
import SkewRibbonPeriod.Contacts.Leading.Unconditional

/-!
# An entry of the inverse of a board as a signed minor

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-self-limit`): `(D⁻¹)_{ij} det D = (-1)^{i+j}` times the minor with
row `j` and column `i` deleted.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Matrix Finset

theorem inv_mul_det_entry {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hD : D.det ≠ 0)
    (i j : Fin (n + 1)) :
    D⁻¹ i j * D.det =
      (-1) ^ ((i : ℕ) + (j : ℕ)) * (D.submatrix j.succAbove i.succAbove).det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul,
    mul_assoc, mul_comm _ D.det, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  rw [Matrix.det_succ_row _ j]
  rw [Finset.sum_eq_single i]
  · have e : (D.updateRow j (Pi.single i 1)).submatrix j.succAbove i.succAbove =
        D.submatrix j.succAbove i.succAbove := by
      ext a b
      simp [Matrix.updateRow_ne (Fin.succAbove_ne j a)]
    rw [e]
    simp [add_comm]
  · intro l _ hl
    simp [Matrix.updateRow_self, Pi.single_apply, Ne.symm hl]
  · simp

section Entry

variable {hr : ℤ → ℝ} {Rw Cl : Finset ℤ} {ρ τ : ℤ} {n : ℕ}

theorem anchorDinv_entry_mul_det {hA : (anchorRows Rw Cl ρ τ).card = n}
    {hB : (anchorCols Rw Cl ρ τ).card = n} {I0 C0 : Finset ℤ}
    (hI0 : anchorRows Rw Cl ρ τ = I0) (hC0 : anchorCols Rw Cl ρ τ = C0)
    (hρA : ρ ∈ anchorCols Rw Cl ρ τ) (hτI : τ ∈ anchorRows Rw Cl ρ τ)
    (hdet : (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det ≠ 0) :
    anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB ⟨ρ, hρA⟩ ⟨τ, hτI⟩ *
        (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).det =
      (-1) ^ (cG C0 ρ + cG I0 τ) * sdet hr (I0.erase τ) (C0.erase ρ) := by
  subst hI0 hC0
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
    ⟨n - 1, by have := card_pos.mpr ⟨τ, hτI⟩; omega⟩
  set kτ : Fin (n' + 1) := (descEquiv _ hA).symm ⟨τ, hτI⟩ with hkτ
  set kρ : Fin (n' + 1) := (descEquiv _ hB).symm ⟨ρ, hρA⟩ with hkρ
  have hτk : desc (anchorRows Rw Cl ρ τ) hA kτ = τ := by
    have := desc_descEquiv_symm _ hA ⟨τ, hτI⟩
    simpa [hkτ] using this
  have hρk : desc (anchorCols Rw Cl ρ τ) hB kρ = ρ := by
    have := desc_descEquiv_symm _ hB ⟨ρ, hρA⟩
    simpa [hkρ] using this
  have hentry : anchorDinv (fun a b => hr (a - b)) Rw Cl ρ τ hA hB ⟨ρ, hρA⟩ ⟨τ, hτI⟩ =
      (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB)⁻¹ kρ kτ := by
    simp [anchorDinv, hkτ, hkρ]
  rw [hentry, inv_mul_det_entry _ hdet]
  have hcA : ((anchorRows Rw Cl ρ τ).erase τ).card = n' := by
    rw [card_erase_of_mem hτI, hA]; rfl
  have hcB : ((anchorCols Rw Cl ρ τ).erase ρ).card = n' := by
    rw [card_erase_of_mem hρA, hB]; rfl
  have hu : (fun s : Fin n' => desc (anchorRows Rw Cl ρ τ) hA (kτ.succAbove s)) =
      desc ((anchorRows Rw Cl ρ τ).erase τ) hcA := by
    refine desc_unique hcA ((desc_strictAnti hA).comp_strictMono (Fin.strictMono_succAbove kτ))
      fun i => ?_
    rw [mem_erase]
    exact ⟨fun e => Fin.succAbove_ne kτ i ((desc_injective hA) (e.trans hτk.symm)), desc_mem hA _⟩
  have hv : (fun s : Fin n' => desc (anchorCols Rw Cl ρ τ) hB (kρ.succAbove s)) =
      desc ((anchorCols Rw Cl ρ τ).erase ρ) hcB := by
    refine desc_unique hcB ((desc_strictAnti hB).comp_strictMono (Fin.strictMono_succAbove kρ))
      fun i => ?_
    rw [mem_erase]
    exact ⟨fun e => Fin.succAbove_ne kρ i ((desc_injective hB) (e.trans hρk.symm)), desc_mem hB _⟩
  have hsub : (anchorFin (fun a b => hr (a - b)) Rw Cl ρ τ hA hB).submatrix kτ.succAbove
      kρ.succAbove = board hr (desc ((anchorRows Rw Cl ρ τ).erase τ) hcA)
        (desc ((anchorCols Rw Cl ρ τ).erase ρ) hcB) := by
    rw [← hu, ← hv]
    ext i j
    simp [board, anchorFin, gboard]
  rw [hsub, sdet_eq hr hcA hcB]
  have p1 : (kρ : ℕ) = cG (anchorCols Rw Cl ρ τ) ρ := by
    have := desc_pos_eq_card hB kρ
    rw [hρk] at this
    exact this
  have p2 : (kτ : ℕ) = cG (anchorRows Rw Cl ρ τ) τ := by
    have := desc_pos_eq_card hA kτ
    rw [hτk] at this
    exact this
  rw [p1, p2]

end Entry

end Contacts

end SkewRibbonPeriod
