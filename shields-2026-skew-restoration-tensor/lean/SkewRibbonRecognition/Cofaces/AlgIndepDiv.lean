-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AlgIndepDiv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AlgIndepDiv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AlgIndepDiv.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Dividing independent elements by an independent element

If `z` is an algebraically independent family and `i₀` a distinguished index, the family obtained by
dividing the members of a set `T ∌ i₀` by `z i₀` is again algebraically independent.  The scaling
`X_v ↦ X_v / X_{i₀}` is an automorphism of the localization of the polynomial ring at `X_{i₀}`, with
inverse `X_v ↦ X_v X_{i₀}`.

* `algebraicIndependent_div`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial

section Loc

variable {ι : Type*} (i₀ : ι) (T : Set ι) [DecidablePred (· ∈ T)]
variable (Pl : Type*) [CommRing Pl] [Algebra (MvPolynomial ι ℚ) Pl]
  [IsLocalization.Away (MvPolynomial.X i₀ : MvPolynomial ι ℚ) Pl]

/-- The forward scaling `X_v ↦ X_v / X_{i₀}` for `v ∈ T`. -/
noncomputable def scaleFwd : MvPolynomial ι ℚ →+* Pl :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial ι ℚ) Pl).comp (MvPolynomial.C : ℚ →+* _))
    (fun v => if v ∈ T then IsLocalization.mk' Pl (MvPolynomial.X v : MvPolynomial ι ℚ)
      (⟨MvPolynomial.X i₀, Submonoid.mem_powers _⟩ : Submonoid.powers (MvPolynomial.X i₀ :
        MvPolynomial ι ℚ)) else algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X v))

/-- The backward scaling `X_v ↦ X_v X_{i₀}` for `v ∈ T`. -/
noncomputable def scaleBwd : MvPolynomial ι ℚ →+* Pl :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial ι ℚ) Pl).comp (MvPolynomial.C : ℚ →+* _))
    (fun v => if v ∈ T then algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X v) *
      algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X i₀)
      else algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X v))

theorem scaleBwd_unit (hT : i₀ ∉ T) :
    ∀ y : Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial ι ℚ),
      IsUnit (scaleBwd i₀ T Pl y) := by
  classical
  have h0 : scaleBwd i₀ T Pl (MvPolynomial.X i₀) =
      algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X i₀) := by
    unfold scaleBwd
    rw [MvPolynomial.eval₂Hom_X']
    simp [hT]
  rintro ⟨_, k, rfl⟩
  rw [map_pow, h0]
  exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i₀ : MvPolynomial ι ℚ)).pow k

/-- The backward scaling extended to the localization. -/
noncomputable def scaleHat (hT : i₀ ∉ T) : Pl →+* Pl :=
  IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial ι ℚ))
    (scaleBwd_unit i₀ T Pl hT)

theorem scaleHat_comp (hT : i₀ ∉ T) :
    (scaleHat i₀ T Pl hT).comp (scaleFwd i₀ T Pl) = algebraMap (MvPolynomial ι ℚ) Pl := by
  classical
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [RingHom.comp_apply]
    have h1 : scaleFwd i₀ T Pl (MvPolynomial.C r) =
        algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.C r) := by simp [scaleFwd]
    rw [h1, scaleHat, IsLocalization.lift_eq]
    simp [scaleBwd]
  · simp only [RingHom.comp_apply]
    by_cases hv : v ∈ T
    · have h1 : scaleFwd i₀ T Pl (MvPolynomial.X v) = IsLocalization.mk' Pl
          (MvPolynomial.X v : MvPolynomial ι ℚ)
          (⟨MvPolynomial.X i₀, Submonoid.mem_powers _⟩ : Submonoid.powers
            (MvPolynomial.X i₀ : MvPolynomial ι ℚ)) := by
        simp [scaleFwd, hv]
      rw [h1, scaleHat, IsLocalization.lift_mk'_spec]
      have h0 : scaleBwd i₀ T Pl (MvPolynomial.X i₀) =
          algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X i₀) := by
        unfold scaleBwd
        rw [MvPolynomial.eval₂Hom_X']
        simp [hT]
      simp only [h0]
      simp [scaleBwd, hv, mul_comm]
    · have h1 : scaleFwd i₀ T Pl (MvPolynomial.X v) =
          algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X v) := by simp [scaleFwd, hv]
      rw [h1, scaleHat, IsLocalization.lift_eq]
      simp [scaleBwd, hv]

end Loc

theorem algebraicIndependent_div {ι : Type*} {A : Type*} [Field A] [Algebra ℚ A]
    (z : ι → A) (hz : AlgebraicIndependent ℚ z) (i₀ : ι) (T : Set ι) [DecidablePred (· ∈ T)]
    (hT : i₀ ∉ T) :
    AlgebraicIndependent ℚ (fun v => if v ∈ T then z v / z i₀ else z v) := by
  classical
  let x0 : MvPolynomial ι ℚ := MvPolynomial.X i₀
  let Pl := Localization.Away x0
  let ιP : MvPolynomial ι ℚ →+* Pl := algebraMap (MvPolynomial ι ℚ) Pl
  have hιinj : Function.Injective ιP := by
    refine IsLocalization.injective Pl (M := Submonoid.powers x0) ?_
    rw [Submonoid.powers_le]
    exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero i₀)
  have hnu : Function.Injective (scaleFwd i₀ T Pl) := by
    have h := scaleHat_comp i₀ T Pl hT
    have : Function.Injective ((scaleHat i₀ T Pl hT) ∘ (scaleFwd i₀ T Pl)) := by
      show Function.Injective ((scaleHat i₀ T Pl hT).comp (scaleFwd i₀ T Pl))
      rw [h]; exact hιinj
    exact Function.Injective.of_comp this
  have hzinj : Function.Injective (MvPolynomial.aeval z : MvPolynomial ι ℚ →ₐ[ℚ] A) :=
    algebraicIndependent_iff_injective_aeval.mp hz
  have hz0 : IsUnit ((MvPolynomial.aeval z : MvPolynomial ι ℚ →ₐ[ℚ] A) x0) := by
    have : (MvPolynomial.aeval z : MvPolynomial ι ℚ →ₐ[ℚ] A) x0 = z i₀ := by simp [x0]
    rw [this]
    exact (hz.ne_zero i₀).isUnit
  let g : MvPolynomial ι ℚ →+* A := (MvPolynomial.aeval z : MvPolynomial ι ℚ →ₐ[ℚ] A).toRingHom
  have hg : ∀ y : Submonoid.powers x0, IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    exact hz0.pow k
  let Λ : Pl →+* A := IsLocalization.lift (M := Submonoid.powers x0) hg
  have hΛinj : Function.Injective Λ := by
    rw [IsLocalization.lift_injective_iff (M := Submonoid.powers x0) (S := Pl)]
    intro a b
    constructor
    · intro h; rw [hιinj h]
    · intro h
      exact congrArg ιP (hzinj h) 
  have hcomp : Λ.comp (scaleFwd i₀ T Pl) = ((MvPolynomial.aeval
      (fun v => if v ∈ T then z v / z i₀ else z v) : MvPolynomial ι ℚ →ₐ[ℚ] A) :
      MvPolynomial ι ℚ →+* A) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply]
      have h1 : scaleFwd i₀ T Pl (MvPolynomial.C r) =
          algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.C r) := by simp [scaleFwd]
      rw [h1]
      have := IsLocalization.lift_eq (M := Submonoid.powers x0) (S := Pl) hg (MvPolynomial.C r)
      simpa [Λ, g] using this
    · simp only [RingHom.comp_apply]
      by_cases hv : v ∈ T
      · have h1 : scaleFwd i₀ T Pl (MvPolynomial.X v) = IsLocalization.mk' Pl
            (MvPolynomial.X v : MvPolynomial ι ℚ)
            (⟨x0, Submonoid.mem_powers _⟩ : Submonoid.powers x0) := by
          simp [scaleFwd, hv, x0]
        rw [h1]
        have hz0' : z i₀ ≠ 0 := hz.ne_zero i₀
        have := (IsLocalization.lift_mk'_spec (M := Submonoid.powers x0) (S := Pl) hg
          (MvPolynomial.X v) (z v / z i₀) ⟨x0, Submonoid.mem_powers _⟩).mpr
          (by simp [g, x0]; field_simp)
        simpa [hv] using this
      · have h1 : scaleFwd i₀ T Pl (MvPolynomial.X v) =
            algebraMap (MvPolynomial ι ℚ) Pl (MvPolynomial.X v) := by simp [scaleFwd, hv]
        rw [h1]
        have := IsLocalization.lift_eq (M := Submonoid.powers x0) (S := Pl) hg
          (MvPolynomial.X v)
        simpa [Λ, g, hv] using this
  rw [algebraicIndependent_iff_injective_aeval]
  have : Function.Injective (Λ.comp (scaleFwd i₀ T Pl)) := hΛinj.comp hnu
  rw [hcomp] at this
  exact this

end SkewRibbonRecognition
