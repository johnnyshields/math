-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed2Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed2Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed2Assembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed2Euler

/-!
# The mixed shape of a landing from the finite block and the coherent degree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`): at a
mixed landing the first response satisfies `F_{1,P} = 0` and `F_{1,G} = A_{GG} x_G + b_1`.

The two inputs of the proposition are named and kept separate:

* `MixedGOutsideConstant`: the output of the finite block on the `G` entries, namely that
  `F_{1,G} - A_{GG} x_G` is independent of every outside coordinate (`ph:killing`, outside
  constancy and skewness of the first-order part).
* `MixedNumeratorStationary`: the numerator entries of `F_1` are stationary along every numerator
  coordinate, outside (the `P` rows of the first matrix vanish) and low (the mate aliases).

From these, `F_{1,P} = 0` is the coherent-degree argument of `landingF₁_inl_eq_zero_of_stationary`.

* `mixedFiniteBlock_of_landing`: `MixedFiniteBlock` from the two inputs and the invertibility of
  the fixed block of the wave-free alphabet.
* `mixedShape_of_landing`: `MixedShape`, the field `mixedShape` of
  `LandingFirstResponseIdentities`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

attribute [local instance] Classical.propDecidable

/-- The algebra structure the partial derivations of the coordinate field are written against. -/
noncomputable local instance (priority := 2000) oreAlgM2A {ι : Type*} :
    Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- **The finite block on the `G` entries of a mixed landing**, first order: `F_{1,G} - A_{GG} x_G`
is independent of every outside coordinate. -/
def MixedGOutsideConstant (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  ∀ (g : OutsideG L.μ.E L.μ.width) k, outsideDer (landingPC L) (landingGC L) k
    (landingF₁ L s t σ (.inr g) - ∑ g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') *
        outsideCoord (landingPC L) (landingGC L) (.inr g')) = 0

/-- The numerator entries of the first response are stationary along every numerator coordinate. -/
def MixedNumeratorStationary (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  ∀ (p : OutsideP L.μ.E L.μ.width), ∀ c ∈ mixedEulerSet L,
    partialField c (landingF₁ L s t σ (.inl p)) = 0

/-- **`MixedFiniteBlock` from the finite block and the coherent degree.** -/
theorem mixedFiniteBlock_of_landing (hmix : L.μ.case.IsMixed) {s t : ℕ}
    {σ : Fin (landingRows L).card}
    (hD : IsUnit (fixedBlock (landingBaseAlphabet L s t) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card)).det)
    (hG : MixedGOutsideConstant L s t σ) (hP : MixedNumeratorStationary L s t σ) :
    MixedFiniteBlock L s t σ :=
  ⟨fun p => landingF₁_inl_eq_zero_of_stationary hmix s t σ hD p (hP p), hG⟩

/-- **`MixedShape` at a mixed landing**, the field `mixedShape` of `LandingFirstResponseIdentities`:
from the mate implications, the invertibility of the fixed block of the wave-free alphabet, the
finite block on the `G` entries, and the stationarity of the numerator entries. -/
theorem mixedShape_of_landing (hM : Mates L.E L.w L.Q) (hmix : L.μ.case.IsMixed) {s t : ℕ}
    {σ : Fin (landingRows L).card}
    (hD : IsUnit (fixedBlock (landingBaseAlphabet L s t) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card)).det)
    (hG : MixedGOutsideConstant L s t σ) (hP : MixedNumeratorStationary L s t σ) :
    SkewRibbonRecognition.MixedShape L s t σ :=
  mixedShape_of_block hM hmix (mixedFiniteBlock_of_landing hmix hD hG hP)

end SkewRibbonRecognition.Comparison
