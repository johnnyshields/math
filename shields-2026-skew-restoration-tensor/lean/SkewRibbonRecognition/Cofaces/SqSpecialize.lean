-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/SqSpecialize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/SqSpecialize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/SqSpecialize.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedSpecialize
import SkewRibbonRecognition.Cofaces.MixedTwistGraded
import SkewRibbonRecognition.Children.BigTwistAgree

/-!
# The specialization of a weight component is the moved coefficient

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("`[z^p]` of the
moving homomorphism of a neutral coefficient"): the polynomial representative of the weight-`p`
component `[u^p]ψ(x)` is unique (the returned letters are independent over the fine field), reads
only the letters `R_ℓ`, `ℓ ≤ p`, and its specialization by any ring map `ν` that sends the fine
constants to `fineBigMap` and the low letters to `H_ℓ = Φ(R_ℓ)` is the coefficient
`[z^p] bigTwist x` of the whole moving substitution, for `p ≤ M`.

* `coeff_bigTwist_eq_spec`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

/-- **`ν` of the weight-`p` representative is `[z^p] bigTwist x`.** -/
theorem coeff_bigTwist_eq_spec (s : ℕ) (x : CoordField (FineCoords L))
    (ν : MvPolynomial ℕ+ (CoordField (FineCoords L)) →+* CoordField (BigCoords L))
    (hνC : ∀ a, ν (MvPolynomial.C a) = fineBigMap L a) (p : ℕ) (hp : p ≤ L.M)
    (hνX : ∀ ℓ : ℕ+, (ℓ : ℕ) ≤ p → ν (MvPolynomial.X ℓ) = landingToBig L (landingR L ℓ)) :
    ∃ P : MvPolynomial ℕ+ (CoordField (FineCoords L)),
      IsWeightedHomogeneous retWt P p ∧
      MvPolynomial.eval₂ (fineMap L) (returnedLetters L) P =
        PowerSeries.coeff p (mixedTwistMap L s x) ∧
      ν P = PowerSeries.coeff p (bigTwist L s x) := by
  obtain ⟨P, hP, hPe⟩ := graded_mixedTwistMap (L := L) s x p
  refine ⟨P, hP, hPe, ?_⟩
  rw [← bigTwist_agree L s x p hp, ← hPe]
  -- `ν = eval₂ (ν ∘ C) (ν ∘ X)`
  have hν : ν P = MvPolynomial.eval₂ (fineBigMap L) (fun ℓ => ν (MvPolynomial.X ℓ)) P := by
    have : ν = MvPolynomial.eval₂Hom (fineBigMap L) (fun ℓ => ν (MvPolynomial.X ℓ)) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun ℓ => ?_)
      · simp [hνC]
      · simp
    have h2 := congrArg (fun g => g P) this
    simp only [MvPolynomial.coe_eval₂Hom] at h2
    exact h2
  have hΦ : landingToBig L (MvPolynomial.eval₂ (fineMap L) (returnedLetters L) P) =
      MvPolynomial.eval₂ (fineBigMap L) (fun ℓ => landingToBig L (returnedLetters L ℓ)) P := by
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    ext a
    exact landingToBig_fineMap L a
  rw [hν, hΦ]
  exact eval₂_eq_of_low _ _ _ hP (fun ℓ hℓ => by
    have := hνX ℓ hℓ
    simpa [returnedLetters, retWt] using this)

end SkewRibbonRecognition
