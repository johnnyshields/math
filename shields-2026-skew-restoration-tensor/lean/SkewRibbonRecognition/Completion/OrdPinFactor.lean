-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinFactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinFactor.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinScaling
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Rat

/-!
# A substitution into the fraction field by rescaled variables is injective

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the coordinate homomorphism
of the antitranspose substitutes, for each generator `c`, a nonzero rational multiple of a
rescaled variable `x_{σ(c)} / x_{c0}^{e}`, with `σ` injective.  Such a substitution into the
fraction field of the polynomial ring is injective: it factors as a sign rescaling, the renaming
`σ`, the involutive rescaling of `OrdPinScaling`, and the embedding of the localization.

* `factorAeval_injective`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι₁ ι₂ : Type*} [DecidableEq ι₂] (c0 : ι₂) (e : ι₂ → ℕ)

/-- The embedding of the localization at `x_{c0}` into the fraction field. -/
noncomputable def scalEmb : ScalA c0 →+* FractionRing (MvPolynomial ι₂ ℚ) :=
  IsLocalization.Away.lift (X c0 : MvPolynomial ι₂ ℚ)
    (g := algebraMap (MvPolynomial ι₂ ℚ) (FractionRing (MvPolynomial ι₂ ℚ)))
    (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero c0)))

theorem scalEmb_algebraMap (p : MvPolynomial ι₂ ℚ) :
    scalEmb c0 (algebraMap (MvPolynomial ι₂ ℚ) (ScalA c0) p) =
      algebraMap (MvPolynomial ι₂ ℚ) (FractionRing (MvPolynomial ι₂ ℚ)) p :=
  IsLocalization.Away.lift_eq _ _ _

theorem scalEmb_injective : Function.Injective (scalEmb c0) := by
  unfold scalEmb
  change Function.Injective (IsLocalization.lift _)
  rw [IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap (MvPolynomial ι₂ ℚ) (ScalA c0)) :=
    IsLocalization.injective (ScalA c0) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (X_ne_zero c0))
  have h2 : Function.Injective
      (algebraMap (MvPolynomial ι₂ ℚ) (FractionRing (MvPolynomial ι₂ ℚ))) :=
    IsFractionRing.injective _ _
  exact ⟨fun h => by rw [h1 h], fun h => by rw [h2 h]⟩

/-- The sign rescaling `x_c ↦ a_c x_c` (`a_c ≠ 0`) is injective. -/
theorem signScale_injective {ι : Type*} (a : ι → ℚ) (ha : ∀ c, a c ≠ 0) :
    Function.Injective (aeval (fun c => C (a c) * X c) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ) := by
  have hinv : (aeval (fun c => C (a c)⁻¹ * X c) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ).comp
      (aeval (fun c => C (a c) * X c)) = AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun c => ?_
    simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
    change C (a c) * (C (a c)⁻¹ * X c) = X c
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ha c), map_one, one_mul]
  intro p q h
  have := congrArg (fun f => (aeval (fun c => C (a c)⁻¹ * X c) : MvPolynomial ι ℚ →ₐ[ℚ]
    MvPolynomial ι ℚ) f) h
  simpa [← AlgHom.comp_apply, hinv] using this

/-- **The substitution by signed rescaled variables is injective.**  For an injective index map `σ`
and nonzero rational signs `a_c`, the algebra map `x_c ↦ a_c · x_{σ c} / x_{c0}^{e}` (the `c0`
variable itself going to `x_{c0}^{-1}`) from `ℚ[x_c]` to the fraction field of `ℚ[y_j]` is
injective. -/
theorem factorAeval_injective (σ : ι₁ → ι₂) (hσ : Function.Injective σ) (a : ι₁ → ℚ)
    (ha : ∀ c, a c ≠ 0) :
    Function.Injective (aeval (fun c => algebraMap ℚ (FractionRing (MvPolynomial ι₂ ℚ)) (a c) *
      scalEmb c0 (scalHom c0 e (X (σ c)))) :
        MvPolynomial ι₁ ℚ →ₐ[ℚ] FractionRing (MvPolynomial ι₂ ℚ)) := by
  have hfun : ∀ p : MvPolynomial ι₁ ℚ,
      (aeval (fun c => algebraMap ℚ (FractionRing (MvPolynomial ι₂ ℚ)) (a c) *
        scalEmb c0 (scalHom c0 e (X (σ c)))) :
          MvPolynomial ι₁ ℚ →ₐ[ℚ] FractionRing (MvPolynomial ι₂ ℚ)) p =
      scalEmb c0 (scalHom c0 e (rename σ
        ((aeval (fun c => C (a c) * X c) : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ) p))) := by
    intro p
    have hq : (scalEmb c0).comp (algebraMap ℚ (ScalA c0)) =
        algebraMap ℚ (FractionRing (MvPolynomial ι₂ ℚ)) := RingHom.ext_rat _ _
    have hC : ∀ q : ℚ, scalEmb c0 (scalHom c0 e (rename σ (C q))) =
        algebraMap ℚ (FractionRing (MvPolynomial ι₂ ℚ)) q := by
      intro q
      rw [rename_C, scalHom_C]
      exact congrArg (fun f => f q) hq
    induction p using MvPolynomial.induction_on with
    | C q =>
      rw [show (C q : MvPolynomial ι₁ ℚ) = algebraMap ℚ _ q from rfl, AlgHom.commutes,
        AlgHom.commutes]
      exact (hC q).symm.trans (by rfl)
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p c hp =>
      have h1 : scalEmb c0 (scalHom c0 e (rename σ
          ((aeval (fun c => C (a c) * X c) : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ)
            (p * X c)))) = scalEmb c0 (scalHom c0 e (rename σ
          ((aeval (fun c => C (a c) * X c) : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ) p))) *
          (algebraMap ℚ (FractionRing (MvPolynomial ι₂ ℚ)) (a c) *
            scalEmb c0 (scalHom c0 e (X (σ c)))) := by
        rw [map_mul, aeval_X, map_mul, map_mul, map_mul, map_mul, rename_X, ← hC (a c)]
        simp only [map_mul]
      rw [h1, ← hp, map_mul, aeval_X]
  intro p q h
  rw [hfun p, hfun q] at h
  exact signScale_injective a ha
    ((rename_injective σ hσ) (scalHom_injective c0 e (scalEmb_injective c0 h)))

/-- `factorAeval_injective` for any `ℚ`-algebra structure on the fraction field (all agree). -/
theorem factorAeval_injective' (σ : ι₁ → ι₂) (hσ : Function.Injective σ) (a : ι₁ → ℚ)
    (ha : ∀ c, a c ≠ 0) [inst : Algebra ℚ (FractionRing (MvPolynomial ι₂ ℚ))] :
    Function.Injective (aeval (fun c => algebraMap ℚ (FractionRing (MvPolynomial ι₂ ℚ)) (a c) *
      scalEmb c0 (scalHom c0 e (X (σ c)))) :
        MvPolynomial ι₁ ℚ →ₐ[ℚ] FractionRing (MvPolynomial ι₂ ℚ)) := by
  obtain rfl : inst = OreLocalization.instAlgebra :=
    (Rat.algebra_rat_subsingleton (R := FractionRing (MvPolynomial ι₂ ℚ))).elim _ _
  exact factorAeval_injective c0 e σ hσ a ha

end SkewRibbonRecognition.Comparison
