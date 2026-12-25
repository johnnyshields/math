/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/KerEval.lean (the cited common cut window of the coframe paper)
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Polynomial.Content

/-!
# The kernel of evaluation at a point of a hypersurface affine in one variable

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`): the kernel of restriction to the graph `s = 0` is generated
by `s`.

Let `s ∈ ℚ[σ]` be irreducible and of degree one in a variable `j₀`, and let `ρ` evaluate at a
point `E` of the hypersurface `s = 0` at which the remaining variables occurring are
algebraically independent over `ℚ` (`ρ` is injective on polynomials free of `j₀`).  Then every
polynomial killed by `ρ` is divisible by `s`.  The proof views `ℚ[σ]` as `B[T]` over
`B = ℚ[σ ∖ {j₀}]`, where `s` is a primitive linear polynomial, and applies Gauss's lemma over
`Frac B`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open Polynomial

variable {σ : Type*}

/-- Kernel of evaluation of a linear polynomial over a polynomial ring with injective coefficient
map. -/
theorem dvd_of_eval₂_eq_zero {B : Type*} [CommRing B] [IsDomain B] [NormalizedGCDMonoid B]
    {E : Type*} [Field E] (ψ : B[X] →+* E) (hφ : Function.Injective (ψ.comp C))
    {s : B[X]} (hs : s.IsPrimitive) (hdeg : s.natDegree = 1) (hsψ : ψ s = 0) {f : B[X]}
    (hf : ψ f = 0) : s ∣ f := by
  classical
  let K := FractionRing B
  let φ : B →+* E := ψ.comp C
  let φ' : K →+* E := IsFractionRing.lift hφ
  have hφ' : Function.Injective φ' := φ'.injective
  have hs0 : s ≠ 0 := by rintro rfl; simp at hdeg
  have hc1 : s.coeff 1 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.2 hs0
    rwa [Polynomial.leadingCoeff, hdeg] at this
  set t0 : K := -(algebraMap B K (s.coeff 0)) / algebraMap B K (s.coeff 1) with ht0
  have hc1K : algebraMap B K (s.coeff 1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 hc1
  have hcomp : φ'.comp (algebraMap B K) = φ := by
    ext b; exact IsFractionRing.lift_algebraMap hφ b
  have hev : ∀ g : B[X], ψ g = (g.map (algebraMap B K)).eval₂ φ' (ψ X) := by
    intro g
    rw [Polynomial.eval₂_map, hcomp]
    have := Polynomial.hom_eval₂ g (C : B →+* B[X]) ψ X
    rw [Polynomial.eval₂_C_X] at this
    exact this
  have hlin : s.map (algebraMap B K) =
      Polynomial.C (algebraMap B K (s.coeff 1)) * (Polynomial.X - Polynomial.C t0) := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (hdeg.le : s.natDegree ≤ 1)
    conv_lhs => rw [h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rw [mul_sub, ← Polynomial.C_mul, ht0]
    rw [mul_div_cancel₀ _ hc1K]
    simp [sub_eq_add_neg]
  have hφ1 : φ' (algebraMap B K (s.coeff 1)) ≠ 0 := by
    rw [← RingHom.comp_apply, hcomp]
    intro h
    exact hc1 (hφ (by rw [map_zero]; exact h))
  have hxt : φ' t0 = ψ X := by
    have h0 := hsψ
    rw [hev s, hlin] at h0
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub, Polynomial.eval₂_X] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hφ1
    · exact (sub_eq_zero.1 h).symm
  have hroot : (f.map (algebraMap B K)).eval t0 = 0 := by
    apply hφ'
    have h1 := Polynomial.hom_eval₂ (f.map (algebraMap B K)) (RingHom.id K) φ' t0
    rw [map_zero, Polynomial.eval, h1, RingHom.comp_id, hxt, ← hev f, hf]
  have hdvd : s.map (algebraMap B K) ∣ f.map (algebraMap B K) := by
    rw [hlin]
    exact (IsUnit.mul_left_dvd (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc1K))).2
      (Polynomial.dvd_iff_isRoot.2 hroot)
  exact (hs.dvd_iff_fraction_map_dvd_fraction_map K).2 hdvd

theorem ker_eval_dvd [DecidableEq σ] (j0 : σ) {E : Type*} [Field E]
    (ρ : MvPolynomial σ ℚ →+* E)
    (hind : ∀ r : MvPolynomial σ ℚ, j0 ∉ MvPolynomial.vars r → ρ r = 0 → r = 0)
    {s : MvPolynomial σ ℚ} (hs : Irreducible s) (hdeg : MvPolynomial.degreeOf j0 s = 1)
    (hρs : ρ s = 0) {f : MvPolynomial σ ℚ} (hf : ρ f = 0) : s ∣ f := by
  classical
  have : NormalizedGCDMonoid (MvPolynomial {i // i ≠ j0} ℚ) :=
    Classical.choice inferInstance
  let e : MvPolynomial σ ℚ ≃ₐ[ℚ] (MvPolynomial {i // i ≠ j0} ℚ)[X] :=
    (MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe j0).symm).trans
      (MvPolynomial.optionEquivLeft ℚ {i // i ≠ j0})
  let ψ : (MvPolynomial {i // i ≠ j0} ℚ)[X] →+* E := ρ.comp e.symm.toRingEquiv.toRingHom
  have hψe : ∀ g, ψ (e g) = ρ g := fun g => by simp [ψ]
  have hφ : Function.Injective (ψ.comp C) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hsymm : e.symm (Polynomial.C b) = MvPolynomial.rename Subtype.val b := by
      simp [e, MvPolynomial.optionEquivLeft, MvPolynomial.rename_rename, Function.comp_def]
    have hb' : ρ (MvPolynomial.rename Subtype.val b) = 0 := by
      rw [← hsymm]; exact hb
    have hv : j0 ∉ (MvPolynomial.rename Subtype.val b).vars := by
      intro hj
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ hj)
      exact i.2 hi
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by simpa using hind _ hv hb')
  have hs' : Irreducible (e s) := hs.map e
  have hdeg' : (e s).natDegree = 1 := by
    simp only [e, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft,
      MvPolynomial.renameEquiv_apply]
    have h := MvPolynomial.degreeOf_rename_of_injective (R := ℚ) (p := s)
      (Equiv.optionSubtypeNe j0).symm.injective j0
    rw [Equiv.optionSubtypeNe_symm_self] at h
    rw [h]; exact hdeg
  have := dvd_of_eval₂_eq_zero ψ hφ (hs'.isPrimitive (by omega)) hdeg' (by rw [hψe]; exact hρs)
    (f := e f) (by rw [hψe]; exact hf)
  exact (map_dvd_iff e).1 this

end SkewCoframeRigidity.Periods
