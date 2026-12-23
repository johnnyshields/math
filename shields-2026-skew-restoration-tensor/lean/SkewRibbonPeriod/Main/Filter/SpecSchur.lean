-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/SpecSchur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/SpecSchur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/SpecSchur.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.SpecRing
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A Schur complement over the symmetric functions, read at a specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, the sign assertion).

For a square matrix `K` over `Λ` whose determinant survives a specialization `φ : Λ → ℝ`, vectors
`b`, `m` and a scalar `h`, the Schur complement `h - m K⁻¹ b` taken in `LamK` lies in `specRing φ`
and its value there is the same Schur complement of the specialized data in `ℝ`
(`schur_specEv`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Matrix

variable (φ : Lambda →+* ℝ)

/-- **A Schur complement at a specialization.** -/
theorem schur_specEv {n : Type*} [Fintype n] [DecidableEq n] (KL : Matrix n n Lambda)
    (hdet : φ KL.det ≠ 0) (bL mL : n → Lambda) (hL : Lambda) :
    ∃ hm : iota hL - (fun k => iota (mL k)) ⬝ᵥ ((iota.mapMatrix KL)⁻¹ *ᵥ fun j => iota (bL j))
        ∈ specRing φ,
      specEv φ ⟨_, hm⟩ = φ hL - (fun k => φ (mL k)) ⬝ᵥ ((φ.mapMatrix KL)⁻¹ *ᵥ fun j => φ (bL j)) := by
  have hKdet : IsUnit (iota.mapMatrix KL).det := by
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by
      have : KL.det ≠ 0 := fun h => hdet (by rw [h, map_zero])
      simpa using (IsFractionRing.injective Lambda LamK).ne this)
  have hRdet : IsUnit (φ.mapMatrix KL).det := by
    rw [← RingHom.map_det]; exact isUnit_iff_ne_zero.mpr hdet
  set S : Lambda := ((fun k => mL k) ⬝ᵥ ((KL.adjugate) *ᵥ fun j => bL j)) with hS
  have hdI : (iota.mapMatrix KL).det = iota KL.det := (RingHom.map_det iota KL).symm
  have hdR : (φ.mapMatrix KL).det = φ KL.det := (RingHom.map_det φ KL).symm
  have e1 : iota hL - (fun k => iota (mL k)) ⬝ᵥ ((iota.mapMatrix KL)⁻¹ *ᵥ fun j => iota (bL j))
      = iota hL - (iota KL.det)⁻¹ * iota S := by
    rw [Matrix.nonsing_inv_apply _ hKdet, ← RingHom.map_adjugate]
    have hu : ((↑hKdet.unit⁻¹ : LamK)) = (iota KL.det)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, hdI]
    rw [hu, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp [hS, dotProduct, mulVec, map_sum, map_mul, RingHom.mapMatrix_apply]
  have e2 : φ hL - (fun k => φ (mL k)) ⬝ᵥ ((φ.mapMatrix KL)⁻¹ *ᵥ fun j => φ (bL j))
      = φ hL - (φ KL.det)⁻¹ * φ S := by
    rw [Matrix.nonsing_inv_apply _ hRdet, ← RingHom.map_adjugate]
    have hu : ((↑hRdet.unit⁻¹ : ℝ)) = (φ KL.det)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, hdR]
    rw [hu, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp [hS, dotProduct, mulVec, map_sum, map_mul, RingHom.mapMatrix_apply]
  have hu : (iota KL.det)⁻¹ ∈ specRing φ := inv_iota_mem_specRing φ hdet
  have hmem : iota hL - (iota KL.det)⁻¹ * iota S ∈ specRing φ :=
    sub_mem (iota_mem_specRing φ hL) (mul_mem hu (iota_mem_specRing φ S))
  refine ⟨by rw [e1]; exact hmem, ?_⟩
  have hev : specEv φ ⟨(iota KL.det)⁻¹, hu⟩ = (φ KL.det)⁻¹ := by
    have h1 : specEv φ ⟨(iota KL.det)⁻¹, hu⟩ * specEv φ ⟨iota KL.det, iota_mem_specRing φ _⟩ = 1 := by
      rw [← map_mul]
      have : (⟨(iota KL.det)⁻¹, hu⟩ : specRing φ) * ⟨iota KL.det, iota_mem_specRing φ _⟩ = 1 :=
        Subtype.ext (by
          have : iota KL.det ≠ 0 := by
            have : KL.det ≠ 0 := fun h => hdet (by rw [h, map_zero])
            simpa using (IsFractionRing.injective Lambda LamK).ne this
          simp [this])
      rw [this, map_one]
    rw [specEv_iota] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hsub : specEv φ ⟨iota hL - (iota KL.det)⁻¹ * iota S, hmem⟩ =
      specEv φ ⟨iota hL, iota_mem_specRing φ _⟩ -
        specEv φ ⟨(iota KL.det)⁻¹, hu⟩ * specEv φ ⟨iota S, iota_mem_specRing φ _⟩ := by
    rw [← map_mul, ← map_sub]; rfl
  rw [e2]
  have key : ∀ (x : LamK) (hx : x ∈ specRing φ) (h : x = iota hL - (iota KL.det)⁻¹ * iota S),
      specEv φ ⟨x, hx⟩ = φ hL - (φ KL.det)⁻¹ * φ S := by
    intro x hx h
    subst h
    rw [hsub, hev, specEv_iota, specEv_iota]
  exact key _ _ e1
end SkewRibbonPeriod.Response
