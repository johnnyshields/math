-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryGIntercept.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryGIntercept.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryGIntercept.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.EmptyGIntercept

/-!
# The returned intercept of a denominator input, from the clock-freedom of `F_0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:intercept-exclusion`, `ph:coface-data`:
the whole twist moves only the clock, so if `F_0` at a denominator input has no clock dependence
it is a constant of the twist, the constant part of the whole response at the first order
vanishes (with `fineB_inr_eq_zero`), and the first response is its linearization in the outside
coordinates.

* `ordinaryGInterceptZero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Polynomial

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOGI {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

section Whole

variable {L : LandingData} {s t : ℕ} {M : ℕ}

theorem ordinaryGInterceptZero (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hm : FineMates L s t) (hM : 2 ≤ M)
    (hA1 : ∀ o j j', partialField (inFine L j') (fineA t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) o j) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp' : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0)
    (hclock : partialField (clockCoord L s) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 (.inr g)) = 0) :
    landingF₁ L s t σ (.inr g) - ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
      (.inr g) j * outsideCoord (landingPC L) (landingGC L) j = 0 := by
  classical
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 2 o) = 0 := fun o j =>
    d.hmid 2 le_rfl hM o j
  have hb0 := fineB_inr_eq_zero d.lists d.hD d.hin hm d.hs hF2 hA1 d.hb g hp'
  have hw : 0 ≤ L.μ.width := by positivity
  have hconst : wholeConst L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 (.inr g) = 0 := by
    have e : (Finset.range (1 + 1)).erase 1 = {0} := by decide
    unfold wholeConst
    rw [e, Finset.sum_singleton]
    have h0' : wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) ((0 : ℕ) : ℤ) (.inr g)) =
        PowerSeries.C (fineMap L (fineF L t L.μ.period.toNat s L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t) (landingRows L).card) ((0 : ℕ) : ℤ) (.inr g))) :=
      wholeTwistMap_of_partial_clock s _ (by simpa using hclock)
    rw [h0', hb0]
    simp
  have hmat := wholeResp_one_matrix d (.inr g)
  have h1 := landingF₁_eq_wholeResp d.hmix hw s t σ (.inr g)
  have h2 : ∀ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) j =
      partialField (inCoord L j) (wholeResp L s t L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) 1 (.inr g)) := fun j => by
    unfold firstMatrix
    rw [outsideDer_eq, h1]
  rw [h1, Finset.sum_congr rfl fun j _ => by rw [h2 j]]
  rw [hconst] at hmat
  linear_combination hmat

end Whole

end SkewRibbonRecognition
