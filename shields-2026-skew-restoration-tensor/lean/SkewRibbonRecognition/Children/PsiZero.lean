-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/PsiZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/PsiZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/PsiZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.BigTwistAgree

/-!
# `ψ₀` as an element of the neutral field and its moved image

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("there is a
potential `ψ₀` in that field and the full moving homomorphism `𝓡`"): a fine element `x`
is a point of the neutral subfield, and the moving homomorphism sends it to the truncation of
`bigTwist x`.  So `[z^p] 𝓡 ψ₀ = [z^p] bigTwist ψ₀` and, through `z^M`, this is the landing-field
image `Φ([u^p] mixedTwistMap ψ₀)` (`bigTwist_agree`).

* `neutralPoint`, `bigMoving_neutralPoint`, `coeff_bigMoving_neutralPoint`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable (L : LandingData) (s : ℕ)

/-- A fine element as a point of the neutral subfield of the enlarged chart field. -/
noncomputable def neutralPoint (x : CoordField (FineCoords L)) :
    ↥(neutralField (fineBigMap L)) :=
  ⟨fineBigMap L x, ⟨x, rfl⟩⟩

theorem bigMoving_neutralPoint (N : ℕ) (x : CoordField (FineCoords L)) :
    bigMoving L s N (neutralPoint L x) = truncMk _ N (bigTwist L s x) :=
  movingHom_apply (fineBigMap L) (bigTwist L s) N x

/-- The coefficients of the moved neutral point are those of the substitution. -/
theorem coeff_bigMoving_neutralPoint (N : ℕ) (x : CoordField (FineCoords L))
    (f : PowerSeries (CoordField (BigCoords L)))
    (hf : bigMoving L s N (neutralPoint L x) = truncMk _ N f) (p : ℕ) (hp : p < N) :
    PowerSeries.coeff p f = PowerSeries.coeff p (bigTwist L s x) := by
  rw [bigMoving_neutralPoint] at hf
  have h0 : truncMk (CoordField (BigCoords L)) N (bigTwist L s x - f) = 0 := by
    rw [map_sub, hf, sub_self]
  have := (truncMk_eq_zero_iff.mp h0) p hp
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

/-- Through `z^M` the moved neutral point is the landing-field coefficient. -/
theorem coeff_bigMoving_neutralPoint_landing (x : CoordField (FineCoords L))
    (f : PowerSeries (CoordField (BigCoords L)))
    (hf : bigMoving L s (L.M + 1) (neutralPoint L x) = truncMk _ (L.M + 1) f) (p : ℕ)
    (hp : p ≤ L.M) :
    PowerSeries.coeff p f = landingToBig L (PowerSeries.coeff p (mixedTwistMap L s x)) := by
  rw [coeff_bigMoving_neutralPoint L s (L.M + 1) x f hf p (by omega), bigTwist_agree L s x p hp]

end SkewRibbonRecognition
