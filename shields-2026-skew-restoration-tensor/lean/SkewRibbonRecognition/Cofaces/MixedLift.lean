-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedLift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedLift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedLift.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedArrayGraded

/-!
# The polynomial lift of the mixed point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` (the identity holds
as a polynomial identity in the returned letters and may be specialized): the evaluation
`landingEvMix` of the coherent polynomial ring at the mixed point factors through the polynomial
ring `K[R_ℓ : ℓ ≥ 1]` over the fine field `K`:
`landingEvMix p = eval₂ fineMap R (Λ p)`, `Λ ρ = -G'_s`, `Λ x_ℓ = R_ℓ`.

* `liftMix`, `eval₂_liftMix`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

/-- The images of the coherent coordinates in the polynomial ring of the returned letters. -/
noncomputable def graftMix (L : LandingData) (s : ℕ) :
    Option ℕ+ → MvPolynomial ℕ+ (CoordField (FineCoords L))
  | none => MvPolynomial.C (-(coordElt (clockG L s)))
  | some ℓ => MvPolynomial.X ℓ

/-- **The polynomial lift** `Λ : CoordRing → K[R_ℓ]`. -/
noncomputable def liftMix (L : LandingData) (s : ℕ) :
    CoordRing →+* MvPolynomial ℕ+ (CoordField (FineCoords L)) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Rat.castHom (CoordField (FineCoords L))))
    (graftMix L s)

theorem eval₂_liftMix (s : ℕ) (p : CoordRing) :
    MvPolynomial.eval₂ (fineMap L) (returnedLetters L) (liftMix L s p) = landingEvMix L s p := by
  have h : (MvPolynomial.eval₂Hom (fineMap L) (returnedLetters L)).comp (liftMix L s)
      = landingEvMix L s := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · exact congrArg (fun g => g r) (RingHom.ext_rat
        (((MvPolynomial.eval₂Hom (fineMap L) (returnedLetters L)).comp (liftMix L s)).comp
          MvPolynomial.C) ((landingEvMix L s).comp MvPolynomial.C))
    · cases o with
      | none =>
        have e : liftMix L s (MvPolynomial.X none) =
            MvPolynomial.C (-(coordElt (clockG L s))) := by simp [liftMix, graftMix]
        rw [RingHom.comp_apply, e, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          landingEvMix_rho, map_neg, fineMap_coordElt, fineEmb_clockG]
        rfl
      | some ℓ =>
        have e : liftMix L s (MvPolynomial.X (some ℓ)) = MvPolynomial.X ℓ := by
          simp [liftMix, graftMix]
        rw [RingHom.comp_apply, e, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
          landingEvMix_x]
        rfl
  exact congrArg (fun g => g p) h

end SkewRibbonRecognition.Comparison
