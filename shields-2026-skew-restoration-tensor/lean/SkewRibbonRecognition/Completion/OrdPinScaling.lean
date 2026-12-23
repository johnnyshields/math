-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinScaling.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinScaling.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinScaling.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The rescaling substitution `x_i ↦ x_i / x_0` is injective

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the coordinate homomorphism
of the antitranspose sends a generator to `± y / R_0` (and the clock slot to `± 1 / R_0`).  The
substitution `x_i ↦ x_i · x_0^{-e_i}`, `x_0 ↦ x_0^{-1}`, with `e_i ∈ ℕ`, extends to the localization
at `x_0` and is an involution there, hence injective.

* `scalHom`: the substitution `MvPolynomial ι ℚ →+* Localization.Away x_0`.
* `scalHom_injective`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι : Type*} [DecidableEq ι] (c0 : ι) (e : ι → ℕ)

/-- The localization of the polynomial ring at the variable `c0`. -/
abbrev ScalA (c0 : ι) := Localization.Away (X c0 : MvPolynomial ι ℚ)

/-- The inverse of the variable `c0` in its localization. -/
noncomputable def scalInv : ScalA c0 := IsLocalization.Away.invSelf (X c0 : MvPolynomial ι ℚ)

theorem scalInv_mul : algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X c0) * scalInv c0 = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- **The substitution** `x_i ↦ x_i · x_0^{-e_i}` (`i ≠ c0`), `x_0 ↦ x_0^{-1}`. -/
noncomputable def scalHom : MvPolynomial ι ℚ →+* ScalA c0 :=
  (aeval (fun i => if i = c0 then scalInv c0
    else algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X i) * scalInv c0 ^ e i)).toRingHom

theorem scalHom_X (i : ι) : scalHom c0 e (X i) = if i = c0 then scalInv c0
    else algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X i) * scalInv c0 ^ e i := by
  simp [scalHom]

theorem scalHom_X_c0 : scalHom c0 e (X c0) = scalInv c0 := by rw [scalHom_X, if_pos rfl]

theorem scalHom_C (q : ℚ) : scalHom c0 e (C q) = algebraMap ℚ (ScalA c0) q := by
  simp [scalHom]

/-- The extension of the substitution to the localization. -/
noncomputable def scalLift : ScalA c0 →+* ScalA c0 :=
  IsLocalization.Away.lift (X c0 : MvPolynomial ι ℚ) (g := scalHom c0 e)
    (by rw [scalHom_X_c0]
        exact isUnit_iff_exists_inv.2 ⟨algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X c0),
          by rw [mul_comm]; exact scalInv_mul c0⟩)

theorem scalLift_algebraMap (p : MvPolynomial ι ℚ) :
    scalLift c0 e (algebraMap (MvPolynomial ι ℚ) (ScalA c0) p) = scalHom c0 e p :=
  IsLocalization.Away.lift_eq _ _ _

theorem scalLift_inv : scalLift c0 e (scalInv c0) =
    algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X c0) := by
  have h1 : scalLift c0 e (scalInv c0) * scalInv c0 = 1 := by
    have := congrArg (scalLift c0 e) (scalInv_mul c0)
    rw [map_mul, scalLift_algebraMap, scalHom_X_c0, map_one] at this
    rw [mul_comm]; exact this
  have h2 := scalInv_mul c0
  calc scalLift c0 e (scalInv c0)
      = scalLift c0 e (scalInv c0) *
          (algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X c0) * scalInv c0) := by rw [h2, mul_one]
    _ = (scalLift c0 e (scalInv c0) * scalInv c0) *
          algebraMap (MvPolynomial ι ℚ) (ScalA c0) (X c0) := by ring
    _ = _ := by rw [h1, one_mul]

/-- **The extension is an involution.** -/
theorem scalLift_involutive : Function.Involutive (scalLift c0 e) := by
  have key : (scalLift c0 e).comp (scalLift c0 e) = RingHom.id (ScalA c0) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (X c0 : MvPolynomial ι ℚ)) ?_
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, scalLift_algebraMap, scalHom_C, RingHom.id_apply]
      have : (scalLift c0 e).comp (algebraMap ℚ (ScalA c0)) = algebraMap ℚ (ScalA c0) :=
        RingHom.ext_rat _ _
      have h2 := congrArg (fun f => f q) this
      have hC : algebraMap (MvPolynomial ι ℚ) (ScalA c0) (C q) = algebraMap ℚ (ScalA c0) q := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [hC]
      simpa using h2
    · simp only [RingHom.comp_apply, scalLift_algebraMap, RingHom.id_apply]
      rw [scalHom_X]
      by_cases h : i = c0
      · subst h
        rw [if_pos rfl, scalLift_inv]
      · rw [if_neg h, map_mul, map_pow, scalLift_inv, scalLift_algebraMap, scalHom_X, if_neg h]
        rw [mul_assoc, ← mul_pow]
        have := scalInv_mul c0
        rw [mul_comm (scalInv c0), this, one_pow, mul_one]
  intro a
  exact congrArg (fun f => f a) key

theorem scalHom_injective : Function.Injective (scalHom c0 e) := by
  have hcomp : scalHom c0 e = (scalLift c0 e).comp (algebraMap (MvPolynomial ι ℚ) (ScalA c0)) :=
    RingHom.ext fun p => (scalLift_algebraMap c0 e p).symm
  rw [hcomp]
  refine (scalLift_involutive c0 e).injective.comp ?_
  exact IsLocalization.injective (ScalA c0) (powers_le_nonZeroDivisors_of_noZeroDivisors
    (X_ne_zero c0))

end SkewRibbonRecognition.Comparison
