-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAtlasBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAtlasBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAtlasBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedFlagsFromCoframes
import SkewRibbonRecognition.Cofaces.MatrixPowersOutcome

/-!
# The atlas bridge for `p ≠ 0` in `ph:matrix-powers`

Statement of the two inputs that `outcome_row` and `outcome_column` take from the landing.  The
second alternative of the crossed-assignment dichotomy, `G' = [H̄^p C]_{<M}` with
`H̄ = R/R₀` the normalized landing letter series, is a relation in the landing field; the atlas
relation is the statement that it is the image, under the injective map sending the independent
atlas letters `q_m`, `c_m` of `D = rotate V` to its numerator and coframe coefficients, of
`[Q^p C^{1-p}]_{<M}`.  The bridge states the consequence the outcome lemmas consume.

* `AtlasBridgeRow`, `AtlasBridgeCol`.

Statements only; no proof is claimed here.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition PowerSeries

/-- The landing letter series `R(u) = ∑ H_k u^k` at the mixed letters. -/
noncomputable def landingLetterSeries (L : LandingData) (s : ℕ) :
    PowerSeries (CoordField (LandingCoords L)) :=
  PowerSeries.mk (hMix L s)

/-- **The row bridge** (`p ≥ 1`).  If `[H̄^p C]_{<M} = G'` for the right coframe `G'` of `V'` and
the left coframe `C` of `V`, then every nonzero coefficient of the atlas series
`T = Q^{p+1} C^{-p}` of `D = rotate V` is a nonzero numerator coefficient of `V'`. -/
def AtlasBridgeRow (L : LandingData) (s : ℕ) : Prop :=
  ∀ (p : ℕ), 1 ≤ p →
    tprod L.M (fun k => coeff k (landingLetterSeries L s ^ p) /
        coeff 0 (landingLetterSeries L s ^ p))
      (coframeOf (hMix L s) (betaDiagramOf (cellProfile (SkewGluing.rotate L.V)).2)) =
      coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) →
    ∀ T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧,
      atlasC (posCols (SkewGluing.rotate L.V)) ^ p * T =
        atlasQ (nonRows (SkewGluing.rotate L.V)) ^ (p + 1) →
      ∀ n : ℕ, 0 < n → n < span L.V' → coeff n T ≠ 0 →
        cofaceP (cellProfile L.V').2 (n : ℤ) ≠ 0

/-- **The column bridge** (`p = -m ≤ -1`). -/
def AtlasBridgeCol (L : LandingData) (s : ℕ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    tprod L.M (fun k => coeff k ((landingLetterSeries L s)⁻¹ ^ m) /
        coeff 0 ((landingLetterSeries L s)⁻¹ ^ m))
      (coframeOf (hMix L s) (betaDiagramOf (cellProfile (SkewGluing.rotate L.V)).2)) =
      coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2) →
    ∀ T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧,
      atlasQ (nonRows (SkewGluing.rotate L.V)) ^ m * T =
        atlasC (posCols (SkewGluing.rotate L.V)) ^ (m + 1) →
      ∀ n : ℕ, 0 < n → n < span L.V' → coeff n T ≠ 0 →
        gfullK hΛ (cellProfile L.V').2 (n : ℤ) ≠ 0

end SkewRibbonRecognition.Comparison
