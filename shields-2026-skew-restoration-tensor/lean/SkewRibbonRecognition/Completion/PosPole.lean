-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosPole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosPole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosPole.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic

/-!
# The pole argument: a coarse relation against a low relation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (after `rt:self-reader-correction`): the relation `C X = A Z Y` between low
elements `C`, `A Z` of a field `L₀` and polynomials `X`, `Y` in an alphabet `φ` that is
algebraically independent over `L₀` forces `X = 0` unless `A Z` is a rational multiple of `C`
(`pole_core`).  At a prime `A` not dividing `C` and a cap `Z` regular at `A`, `A Z` is never a
nonzero rational multiple of `C`, and `Z = 0` gives `X = 0` outright.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial

theorem pole_core {ι K : Type*} [Field K] [Algebra ℚ K] (L0 : IntermediateField ℚ K) (φ : ι → K)
    (hφ : AlgebraicIndependent L0 φ) {C AZ : K} (hC : C ∈ L0) (hAZ : AZ ∈ L0) (hC0 : C ≠ 0)
    (hnc : ∀ q : ℚ, AZ ≠ algebraMap ℚ K q * C) (Xp Yp : MvPolynomial ι ℚ)
    (h : C * aeval φ Xp = AZ * aeval φ Yp) : Xp = 0 := by
  classical
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).1 inferInstance
  let Cl : L0 := ⟨C, hC⟩
  let Al : L0 := ⟨AZ, hAZ⟩
  let ρ : MvPolynomial ι ℚ →+* MvPolynomial ι L0 := MvPolynomial.map (algebraMap ℚ L0)
  have hmap : ∀ p : MvPolynomial ι ℚ, aeval (R := L0) φ (ρ p) = aeval (R := ℚ) φ p := fun p => by
    have : ((aeval (R := L0) φ).toRingHom.comp ρ) = (aeval (R := ℚ) φ).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ρ, IsScalarTower.algebraMap_apply ℚ L0 K]
      · simp [ρ]
    exact RingHom.congr_fun this p
  have hdiff : aeval (R := L0) φ (MvPolynomial.C Cl * ρ Xp - MvPolynomial.C Al * ρ Yp) = 0 := by
    simp only [map_sub, map_mul, hmap, aeval_C]
    rw [sub_eq_zero]
    exact h
  have h0 : MvPolynomial.C Cl * ρ Xp - MvPolynomial.C Al * ρ Yp = 0 :=
    (algebraicIndependent_iff_injective_aeval.1 hφ) (by rw [hdiff, map_zero])
  ext m
  rw [show (0 : MvPolynomial ι ℚ).coeff m = 0 from by simp]
  by_contra hx
  have hcoef := congrArg (fun q : MvPolynomial ι L0 => q.coeff m) h0
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, ρ, MvPolynomial.coeff_map] at hcoef
  rw [show (0 : MvPolynomial ι L0).coeff m = 0 from by simp] at hcoef
  have hK : C * algebraMap ℚ K (Xp.coeff m) = AZ * algebraMap ℚ K (Yp.coeff m) := by
    have := congrArg (algebraMap L0 K) (sub_eq_zero.1 hcoef)
    simpa [Cl, Al, IntermediateField.algebraMap_apply] using this
  have hxK : algebraMap ℚ K (Xp.coeff m) ≠ 0 := by
    simpa using hx
  have hyK : algebraMap ℚ K (Yp.coeff m) ≠ 0 := by
    intro hy
    rw [hy, mul_zero] at hK
    exact hC0 ((mul_eq_zero.1 hK).resolve_right hxK)
  apply hnc (Xp.coeff m / Yp.coeff m)
  rw [map_div₀]
  field_simp
  linear_combination -hK

/-- **`A Z` is not a rational multiple of `C`.**  For a prime `A` of a domain `R`, `C` not
divisible by `A`, and a nonzero `Z = N / D` with `D` not divisible by `A`. -/
theorem not_ratMultiple {R K : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Algebra ℚ K] [IsScalarTower ℚ R K] {A C N D : R}
    (hA : Prime A) (hC : ¬ A ∣ C) (hD : ¬ A ∣ D) (hD0 : D ≠ 0) (hN : N ≠ 0) (q : ℚ) :
    algebraMap R K A * (algebraMap R K N / algebraMap R K D) ≠
      algebraMap ℚ K q * algebraMap R K C := by
  intro h
  have hD' : algebraMap R K D ≠ 0 := by
    intro h0; exact hD0 ((IsFractionRing.injective R K) (by rw [h0, map_zero]))
  have h1 : algebraMap R K (A * N) = algebraMap R K (algebraMap ℚ R q * C * D) := by
    rw [map_mul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply ℚ R K]
    field_simp at h
    linear_combination h
  have h2 : A * N = algebraMap ℚ R q * C * D := (IsFractionRing.injective R K) h1
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h2
    rcases h2 with h2 | h2
    · exact hA.ne_zero h2
    · exact hN h2
  have hu : IsUnit (algebraMap ℚ R q) := (isUnit_iff_ne_zero.2 hq).map _
  have h3 : A ∣ C * D := by
    have : A ∣ algebraMap ℚ R q * (C * D) := by
      rw [← mul_assoc, ← h2]; exact dvd_mul_right _ _
    exact (hu.dvd_mul_left).1 this
  rcases hA.dvd_or_dvd h3 with h | h
  exacts [hC h, hD h]

end SkewRibbonRecognition
