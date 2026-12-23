-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFirstRespShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFirstRespShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFirstRespShape.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC4Final
import SkewRibbonRecognition.Cofaces.ResponseCoface
import SkewRibbonRecognition.Comparison.GradientCurl

/-!
# The ordinary shape of the first response from the whole data and the gradient equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:killing` and `ph:gradient`
(`ph:first-response`): at an ordinary landing, the first matrix of the actual chart is the
substituted first matrix of the fine block, skew and outside constant; the diagonal gradient
equation, through its curl, kills the `PP` and `GG` blocks.  The result is `OrdinaryShape`, the
field `ordinaryShape` of `LandingFirstResponseIdentities`.

* `firstMatrix_landing_eq`: the first matrix of the actual chart is `fineMap` of `fineA`.
* `wholeResp_one_eq`: the whole response at the first order is the first order of the
  substituted neutral order plus the image of the fine first response.
* `ordinaryShape_of_gradient`: `OrdinaryShape` from the whole data, the skew symmetry of the fine
  first matrix and `LandingGradientEq`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData}

theorem inCoord_injective : Function.Injective (inCoord L) := fun a b h => by
  have := congrArg (fun c => c) h
  rw [← fineEmb_inFine, ← fineEmb_inFine] at this
  exact inFine_injective (fineEmb_injective L this)

theorem partialField_inCoord_fineMap (k : OutIn L) (x : CoordField (FineCoords L)) :
    partialField (inCoord L k) (fineMap L x) = fineMap L (partialField (inFine L k) x) := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  rw [← fineEmb_inFine]
  exact partialField_coordMap _ _ _ x

variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **The whole response at the first order.** -/
theorem wholeResp_one_eq (d : WholeData L s t δ B₀ C₀ M) (o : OutIn L) :
    wholeResp L s t δ B₀ C₀ 1 o
      = PowerSeries.coeff 1 (wholeTwistMap L s
          (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o))
        + fineMap L (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o) := by
  unfold wholeResp
  rw [wholeF_eq_twist s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD _ _ (d.hin o) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wholeTwistMap]
  rfl

/-- The skew symmetry and the outside constancy of the fine first matrix (the third and fourth
conclusions of `landing_finite_block`). -/
structure FineKilling (L : LandingData) (s t : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) :
    Prop where
  skew : ∀ i j : OutIn L,
    fineA t L.μ.period.toNat s δ B₀ C₀ i j = -fineA t L.μ.period.toNat s δ B₀ C₀ j i
  const : ∀ i j j' : OutIn L,
    partialField (inFine L j') (fineA t L.μ.period.toNat s δ B₀ C₀ i j) = 0

/-- **The first matrix of the actual chart is the image of the fine first matrix.** -/
theorem firstMatrix_eq_fineMap (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M) (i j : OutIn L) :
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j
      = fineMap L (fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) i j) := by
  unfold firstMatrix
  rw [outsideDer_eq, landingF₁_eq_wholeResp d.hmix hw s t σ]
  exact partialField_wholeResp_one d i j

/-- **`ph:killing` and `ph:gradient`, ordinary shape.**  At an ordinary landing with the whole
data of the native lists, the killing conclusions on the fine first matrix and the diagonal
gradient equation, the first matrix of the actual chart is pure `PG`, skew, outside constant,
with `F₁ - A x` outside constant. -/
theorem ordinaryShape_of_gradient (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hgrad : LandingGradientEq L s t σ) : OrdinaryShape L s t σ := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set B₀ := listOf (landingRows L) (landingRows L).card
  set C₀ := listOf (landingColsOrd L t) (landingRows L).card
  have hfm := firstMatrix_eq_fineMap hw σ d
  have hskew' : ∀ i j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j
      = -firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) j i := fun i j => by
    rw [hfm, hfm, hk.skew i j, map_neg]
  have hconst : ∀ k i j, outsideDer (landingPC L) (landingGC L) k
      (firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j) = 0 := fun k i j => by
    rw [hfm, outsideDer_eq, partialField_inCoord_fineMap, hk.const, map_zero]
  obtain ⟨H, J, Φ, S, hH, hJ, hHc, hJc, hΦ, heq⟩ := hgrad
  have hcurl := curl_of_gradient (outsideDer (landingPC L) (landingGC L))
    (outsideCoord (landingPC L) (landingGC L))
    (outsideDer_coord (inCoord_injective (L := L)))
    (fun i j f => outsideDer_comm i j f) (firstMatrix (landingPC L) (landingGC L)
      (landingF₁ L s t σ)) hskew' H J (fun k i j => hconst k i j) hHc hJc Φ S hΦ heq
  refine ⟨fun p p' => (mul_eq_zero.mp (hcurl.1 p p')).resolve_left hH,
    fun g g' => (mul_eq_zero.mp (hcurl.2 g g')).resolve_left hJ, hskew', fun i k => ?_⟩
  have hrem : landingF₁ L s t σ i - ∑ j, firstMatrix (landingPC L) (landingGC L)
        (landingF₁ L s t σ) i j * outsideCoord (landingPC L) (landingGC L) j
      = PowerSeries.coeff 1 (wholeTwistMap L s
          (fineF L t L.μ.period.toNat s L.δ B₀ C₀ 0 i))
        + fineMap L (fineB t L.μ.period.toNat s L.δ B₀ C₀ i) := by
    rw [landingF₁_eq_wholeResp d.hmix hw s t σ, wholeResp_one_eq d, fineB, map_sub, map_sum]
    have : ∀ j, outsideCoord (landingPC L) (landingGC L) j
        = fineMap L (coordElt (inFine L j)) := fun j => by
      rw [fineMap_coordElt, fineEmb_inFine, ← coordElt_inCoord]
    simp only [hfm, this, map_mul]
    ring
  rw [hrem, map_add, outsideDer_eq, outsideDer_eq, der_coeff_wholeTwistMap, d.h0, map_zero, map_zero,
    zero_add, partialField_inCoord_fineMap, d.hb, map_zero]

end SkewRibbonRecognition.Comparison
