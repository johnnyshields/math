-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckPsi.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckPsi.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckPsi.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckBridge
import SkewRibbonRecognition.Comparison.RationalField

/-!
# The substitution `h_k ↦ R_k / R_0` is injective

Formalizes the statement in `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, "Suppose
now that all `K_a = 0`", that equality of the grouped cofactor decks may be read after the
substitution `f_j = R_j / R_0`: for distinct coordinates `R_0, R_1, …` of a polynomial ring, the
ring map `Λ → Frac` sending `h_k` to `R_k / R_0` is injective.

* `psiMap κ`: the ring map `h_k ↦ X_{κ k} / X_{κ 0}`.
* `psiMap_injective`: it is injective when `κ` is.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Polynomial

namespace LineTail

section Psi

variable {ι : Type*} (κ : Option ℕ+ → ι)

/-- The ring map `Λ → Frac(ℚ[X_ι])`, `h_k ↦ X_{κ k} / X_{κ 0}`. -/
noncomputable def psiMap : Lambda →+* FractionRing (MvPolynomial ι ℚ) :=
  MvPolynomial.eval₂Hom (Rat.castHom _) fun k : ℕ+ =>
    algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))
      (MvPolynomial.X (κ (some k))) /
    algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (MvPolynomial.X (κ none))

theorem psiMap_X (k : ℕ+) :
    psiMap κ (MvPolynomial.X k) =
      algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))
        (MvPolynomial.X (κ (some k))) /
      algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))
        (MvPolynomial.X (κ none)) := by
  simp [psiMap]

end Psi

section Base

local notation "A0" => MvPolynomial (Option ℕ+) ℚ
local notation "K0" => FractionRing (MvPolynomial (Option ℕ+) ℚ)

/-- The substitution `X_0 ↦ T`, `X_k ↦ T Y_k` into `Λ[T]`. -/
noncomputable def thetaVar : Option ℕ+ → Lambda[X]
  | none => Polynomial.X
  | some k => Polynomial.X * Polynomial.C (MvPolynomial.X k)

/-- `h_k ↦ Y_k` followed by `T ↦ X_0`: the map `Λ[T] → Frac`. -/
noncomputable def bigPsi : Lambda[X] →+* K0 :=
  Polynomial.eval₂RingHom (psiMap id) (algebraMap A0 K0 (MvPolynomial.X none))

/-- `X_i ↦ thetaVar i`. -/
noncomputable def theta : A0 →+* Lambda[X] :=
  (MvPolynomial.aeval thetaVar : A0 →ₐ[ℚ] Lambda[X]).toRingHom

theorem bigPsi_theta : (bigPsi).comp theta = algebraMap A0 K0 := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact congrArg (fun f => f r) (RingHom.ext_rat (bigPsi.comp (theta.comp MvPolynomial.C))
      ((algebraMap A0 K0).comp MvPolynomial.C))
  · have hx : algebraMap A0 K0 (MvPolynomial.X none) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A0 K0)]
      exact MvPolynomial.X_ne_zero _
    rcases i with _ | k
    · simp [theta, thetaVar, bigPsi]
    · have h1 : theta (MvPolynomial.X (some k)) =
          Polynomial.X * Polynomial.C (MvPolynomial.X k) := by
        simp [theta, thetaVar]
      rw [RingHom.comp_apply, h1]
      have h3 : bigPsi (Polynomial.X * Polynomial.C (MvPolynomial.X k)) =
          algebraMap A0 K0 (MvPolynomial.X none) * psiMap id (MvPolynomial.X k) := by
        simp only [bigPsi, map_mul]
        rw [show (Polynomial.eval₂RingHom (psiMap id) (algebraMap A0 K0 (MvPolynomial.X none)))
          Polynomial.X = _ from Polynomial.eval₂_X _ _,
          show (Polynomial.eval₂RingHom (psiMap id) (algebraMap A0 K0 (MvPolynomial.X none)))
          (Polynomial.C (MvPolynomial.X k)) = _ from Polynomial.eval₂_C _ _]
      rw [h3, psiMap_X]
      simp only [id]
      field_simp

theorem theta_injective : Function.Injective theta := by
  intro a b h
  have := congrArg (fun f => f a) bigPsi_theta
  have h2 := congrArg bigPsi h
  apply IsFractionRing.injective A0 K0
  have e1 : bigPsi (theta a) = algebraMap A0 K0 a := congrArg (fun f => f a) bigPsi_theta
  have e2 : bigPsi (theta b) = algebraMap A0 K0 b := congrArg (fun f => f b) bigPsi_theta
  rw [← e1, ← e2, h]

/-- The extension of `theta` to the fraction fields. -/
noncomputable def thetaTilde : K0 →+* FractionRing Lambda[X] :=
  IsFractionRing.lift (A := A0) (K := K0) (L := FractionRing Lambda[X])
    (g := (algebraMap Lambda[X] (FractionRing Lambda[X])).comp theta)
    ((IsFractionRing.injective Lambda[X] (FractionRing Lambda[X])).comp theta_injective)

theorem thetaTilde_algebraMap (a : A0) :
    thetaTilde (algebraMap A0 K0 a) = algebraMap Lambda[X] (FractionRing Lambda[X]) (theta a) := by
  unfold thetaTilde
  rw [IsFractionRing.lift_algebraMap]; rfl

theorem thetaTilde_psiMap : thetaTilde.comp (psiMap (id : Option ℕ+ → Option ℕ+)) =
    (algebraMap Lambda[X] (FractionRing Lambda[X])).comp Polynomial.C := by
  have hX : algebraMap Lambda[X] (FractionRing Lambda[X]) (Polynomial.X : Lambda[X]) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective Lambda[X] (FractionRing Lambda[X]))]
    exact Polynomial.X_ne_zero
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · exact congrArg (fun f => f r) (RingHom.ext_rat
      (thetaTilde.comp ((psiMap id).comp MvPolynomial.C))
      ((algebraMap Lambda[X] (FractionRing Lambda[X])).comp
        ((Polynomial.C).comp MvPolynomial.C)))
  · rw [RingHom.comp_apply, psiMap_X, map_div₀, thetaTilde_algebraMap, thetaTilde_algebraMap]
    have e1 : theta (MvPolynomial.X (some k)) =
        Polynomial.X * Polynomial.C (MvPolynomial.X k) := by simp [theta, thetaVar]
    have e2 : theta (MvPolynomial.X none) = Polynomial.X := by simp [theta, thetaVar]
    simp only [id, e1, e2, map_mul, RingHom.comp_apply]
    field_simp

theorem psiMap_id_injective : Function.Injective (psiMap (id : Option ℕ+ → Option ℕ+)) := by
  have hinj : Function.Injective
      ((algebraMap Lambda[X] (FractionRing Lambda[X])).comp (Polynomial.C : Lambda →+* Lambda[X])) :=
    (IsFractionRing.injective Lambda[X] (FractionRing Lambda[X])).comp Polynomial.C_injective
  intro a b hab
  apply hinj
  rw [← thetaTilde_psiMap]
  simp only [RingHom.comp_apply]
  rw [hab]

end Base

section General

variable {ι : Type*} (κ : Option ℕ+ → ι)

/-- **`h_k ↦ R_k / R_0` is injective** for distinct coordinates. -/
theorem psiMap_injective (hκ : Function.Injective κ) : Function.Injective (psiMap κ) := by
  have hr : Function.Injective (MvPolynomial.rename κ : MvPolynomial (Option ℕ+) ℚ →ₐ[ℚ]
      MvPolynomial ι ℚ) := MvPolynomial.rename_injective _ hκ
  let g : MvPolynomial (Option ℕ+) ℚ →+* FractionRing (MvPolynomial ι ℚ) :=
    (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))).comp
      (MvPolynomial.rename κ : MvPolynomial (Option ℕ+) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective _ _).comp hr
  let Lf : FractionRing (MvPolynomial (Option ℕ+) ℚ) →+* FractionRing (MvPolynomial ι ℚ) :=
    IsFractionRing.lift hg
  have hL : Lf.comp (psiMap (id : Option ℕ+ → Option ℕ+)) = psiMap κ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
    · exact congrArg (fun f => f r) (RingHom.ext_rat (Lf.comp ((psiMap id).comp MvPolynomial.C))
        ((psiMap κ).comp MvPolynomial.C))
    · have hlift : ∀ a, Lf (algebraMap _ _ a) = g a := fun a => IsFractionRing.lift_algebraMap hg a
      rw [RingHom.comp_apply, psiMap_X, psiMap_X, map_div₀, hlift, hlift]
      simp [g]
  rw [← hL]
  exact (RingHom.injective Lf).comp psiMap_id_injective

end General

end LineTail

end SkewRibbonRecognition
