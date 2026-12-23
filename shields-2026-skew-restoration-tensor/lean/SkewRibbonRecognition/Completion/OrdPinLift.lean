-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinLift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinLift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinLift.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinSigma
import SkewRibbonRecognition.Completion.OrdPinPhiOut

/-!
# The coordinate homomorphism `φ` of the antitranspose

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the substitution
`x_c ↦ phiGen c` of the polynomial ring of `L.anti` into the coordinate field of `L` is injective,
hence extends to the fraction field.

* `phiAlg`, `phiAlg_injective`, `phi`, `phi_coordElt`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {L : LandingData}

/-- The substitution `x_c ↦ phiGen c` on polynomials. -/
noncomputable def phiAlg (hW : L.μ.W.Nonempty) (s t : ℕ) :
    MvPolynomial (LandingCoords (L.anti hW)) ℚ →ₐ[ℚ] CoordField (LandingCoords L) :=
  aeval (phiGen hW s t)

theorem phiAlg_injective (hW : L.μ.W.Nonempty) (s t : ℕ) :
    Function.Injective (phiAlg hW s t) := by
  classical
  have h := factorAeval_injective' (.inr (.inr (.inl (.inl s))) : LandingCoords L) (phiExp L t)
    (phiSigma hW s t) (phiSigma_injective hW s t) (phiSign hW s t) (phiSign_ne_zero hW s t)
  have hf : phiGen hW s t = fun c => algebraMap ℚ (FractionRing (MvPolynomial (LandingCoords L) ℚ))
      (phiSign hW s t c) * scalEmb (.inr (.inr (.inl (.inl s))) : LandingCoords L)
        (scalHom (.inr (.inr (.inl (.inl s))) : LandingCoords L) (phiExp L t)
          (X (phiSigma hW s t c))) := funext (phiGen_eq hW s t)
  unfold phiAlg
  rw [hf]
  exact h

/-- **The coordinate homomorphism** `φ : CoordField (LandingCoords L.anti) → CoordField
(LandingCoords L)`. -/
noncomputable def phiAnti (hW : L.μ.W.Nonempty) (s t : ℕ) :
    CoordField (LandingCoords (L.anti hW)) →+* CoordField (LandingCoords L) :=
  IsFractionRing.lift (phiAlg_injective hW s t)

theorem phi_coordElt (hW : L.μ.W.Nonempty) (s t : ℕ) (c : LandingCoords (L.anti hW)) :
    phiAnti hW s t (coordElt c) = phiGen hW s t c := by
  unfold phiAnti coordElt
  rw [IsFractionRing.lift_algebraMap]
  simp [phiAlg]

end SkewRibbonRecognition.Comparison
