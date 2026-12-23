/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The second response of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`, `ph:two-copy-equation`: the
response vector of the actual chart at order `n`, the coefficient of `u^n` of the response series
at each outside position.  `landingF₁` is the case `n = 1`; `landingF₂` is the second response
whose active entries `ph:vanishing` shows to vanish at a private active pair.

* `nthResponse`, `landingFn`, `landingF₂`.
* `firstResponse_eq_nth`, `landingFn_one`: the first response is the case `n = 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

/-- The response vector at order `n`: the coefficient of `u^n` of the response at each position. -/
noncomputable def nthResponse {K : Type*} [CommRing K] {ιP ιG : Type*} (n : ℕ)
    (FP FG : ℤ → PowerSeries K) (posP : ιP → ℤ) (posG : ιG → ℤ) : ιP ⊕ ιG → K :=
  Sum.elim (fun p => PowerSeries.coeff n (FP (posP p))) (fun g => PowerSeries.coeff n (FG (posG g)))

theorem firstResponse_eq_nth {K : Type*} [CommRing K] {ιP ιG : Type*}
    (FP FG : ℤ → PowerSeries K) (posP : ιP → ℤ) (posG : ιG → ℤ) :
    firstResponse FP FG posP posG = nthResponse 1 FP FG posP posG := rfl

variable (L : LandingData)

/-- The response vector of the actual chart at phases `(s, t)` and order `n`. -/
noncomputable def landingFn (n s t : ℕ) (σ : Fin (landingRows L).card) :
    OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width → CoordField (LandingCoords L) :=
  let h := landingBaseAlphabet L s t
  let k := (landingRows L).card
  let B₀ := listOf (landingRows L) k
  if L.μ.case.IsMixed then
    let C₀ := listOf (landingColsMix L s t) k
    nthResponse n (mixedFP h L.μ.period.toNat B₀ C₀ σ L.δ) (mixedFG h L.μ.period.toNat B₀ C₀ σ L.δ)
      (outsidePosP L.μ.E L.μ.width) (outsidePosG L.μ.E L.μ.width)
  else
    let C₀ := listOf (landingColsOrd L t) k
    nthResponse n (ordinaryFP h L.μ.period.toNat s L.δ B₀ C₀)
      (ordinaryFG h L.μ.period.toNat s L.δ B₀ C₀)
      (outsidePosP L.μ.E L.μ.width) (outsidePosG L.μ.E L.μ.width)

/-- The second response vector of the actual chart. -/
noncomputable def landingF₂ (s t : ℕ) (σ : Fin (landingRows L).card) :
    OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width → CoordField (LandingCoords L) :=
  landingFn L 2 s t σ

theorem landingFn_one (s t : ℕ) (σ : Fin (landingRows L).card) :
    landingFn L 1 s t σ = landingF₁ L s t σ := by
  unfold landingFn landingF₁ nthResponse firstResponse
  rfl

end SkewRibbonRecognition.Comparison
