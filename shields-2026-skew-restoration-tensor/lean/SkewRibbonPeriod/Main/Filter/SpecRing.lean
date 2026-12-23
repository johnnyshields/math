-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/SpecRing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/SpecRing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/SpecRing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The ring of a real specialization of the symmetric functions

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`: "every nonempty summand has a simultaneous strictly
positive specialization").

A ring homomorphism `Λ → ℝ` extends to the localization of `Λ` at the complement of its kernel, and
that localization embeds in the fraction field `LamK`.  `specRing` is the image subring `Rl` and
`specEv` the induced `Rl →+* ℝ`: it inverts every symmetric function the specialization does not
kill, so a Schur complement whose determinant survives the specialization lies in `Rl`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

section Spec

variable (φ : Lambda →+* ℝ)

instance specKerPrime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ

/-- The localization of `Λ` at the complement of the kernel of the specialization. -/
abbrev SpecLoc : Type := Localization.AtPrime (RingHom.ker φ)

theorem specLoc_unit_K (y : (RingHom.ker φ).primeCompl) :
    IsUnit (algebraMap Lambda LamK (y : Lambda)) := by
  have : (y : Lambda) ≠ 0 := fun h => y.2 (by rw [h]; exact Ideal.zero_mem _)
  exact isUnit_iff_ne_zero.mpr (by
    simpa using (IsFractionRing.injective Lambda LamK).ne this)

theorem specLoc_unit_R (y : (RingHom.ker φ).primeCompl) : IsUnit (φ (y : Lambda)) :=
  isUnit_iff_ne_zero.mpr fun h => y.2 h

/-- The embedding of the localization into the fraction field. -/
noncomputable def specEmb : SpecLoc φ →+* LamK :=
  IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (specLoc_unit_K φ)

/-- The evaluation on the localization. -/
noncomputable def specLocEv : SpecLoc φ →+* ℝ :=
  IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (g := φ) (specLoc_unit_R φ)

theorem specEmb_injective : Function.Injective (specEmb φ) := by
  rw [specEmb, IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists (RingHom.ker φ).primeCompl (SpecLoc φ)).mp h
    have hm0 : (m : Lambda) ≠ 0 := fun h => m.2 (by rw [h]; exact Ideal.zero_mem _)
    rw [mul_left_cancel₀ hm0 hm]
  · intro h
    rw [show x = y from IsFractionRing.injective Lambda LamK h]

/-- The subring of `LamK` on which the specialization is defined. -/
noncomputable def specRing : Subring LamK := (specEmb φ).range

/-- The localization is isomorphic to its image. -/
noncomputable def specEquiv : SpecLoc φ ≃+* specRing φ :=
  RingEquiv.ofBijective (specEmb φ).rangeRestrict
    ⟨fun x y h => specEmb_injective φ (Subtype.ext_iff.mp h),
      (specEmb φ).rangeRestrict_surjective⟩

/-- The specialization on its ring. -/
noncomputable def specEv : specRing φ →+* ℝ :=
  (specLocEv φ).comp (specEquiv φ).symm.toRingHom

theorem specEmb_algebraMap (a : Lambda) : specEmb φ (algebraMap Lambda (SpecLoc φ) a) = iota a := by
  rw [specEmb, IsLocalization.lift_eq]

theorem iota_mem_specRing (a : Lambda) : iota a ∈ specRing φ :=
  ⟨algebraMap Lambda (SpecLoc φ) a, specEmb_algebraMap φ a⟩

theorem specEv_iota (a : Lambda) : specEv φ ⟨iota a, iota_mem_specRing φ a⟩ = φ a := by
  have e : (specEquiv φ).symm ⟨iota a, iota_mem_specRing φ a⟩ = algebraMap Lambda (SpecLoc φ) a := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext (by
      rw [show ((specEquiv φ) (algebraMap Lambda (SpecLoc φ) a) : LamK) =
        specEmb φ (algebraMap Lambda (SpecLoc φ) a) from rfl, specEmb_algebraMap])
  simp only [specEv, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [e]
  simp [specLocEv, IsLocalization.lift_eq]

theorem inv_iota_mem_specRing {b : Lambda} (hb : φ b ≠ 0) : (iota b)⁻¹ ∈ specRing φ := by
  have hb' : b ∈ (RingHom.ker φ).primeCompl := fun h => hb h
  refine ⟨IsLocalization.mk' (SpecLoc φ) 1 ⟨b, hb'⟩, ?_⟩
  have h1 : specEmb φ (algebraMap Lambda (SpecLoc φ) b) = iota b := specEmb_algebraMap φ b
  have h2 : specEmb φ (IsLocalization.mk' (SpecLoc φ) 1 ⟨b, hb'⟩) * iota b = 1 := by
    rw [← h1, ← map_mul]
    have := IsLocalization.mk'_spec (SpecLoc φ) (1 : Lambda) ⟨b, hb'⟩
    simpa using congrArg (specEmb φ) this
  exact eq_inv_of_mul_eq_one_left h2

end Spec

end SkewRibbonPeriod.Response
