-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryInterceptDischarge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryInterceptDischarge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryInterceptDischarge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinaryInterceptWhole
import SkewRibbonRecognition.Cofaces.OrdinaryPairLinear
import SkewRibbonRecognition.Comparison.LandingFirstRespShape
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows
import SkewRibbonRecognition.Cofaces.OrdinaryPairIndex

/-!
# The absence of the returned intercept at an ordinary numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: "Pure `PG`, actual weights,
and the absence of an active returned intercept".  The intercept of the first response of the chart,
`F_1 - A x`, is the constant part `wholeConst 1` of the whole response, the sum of the first-order
part of the substituted neutral response `F_0` and the substituted fine intercept `b_1`.  At a
numerator input `p` with vanishing `PP` row and `p ≠ s + r + δ`:

* `F_0` does not depend on the clock (`partialField_clock_fineF_zero`), so its substitution is a
  constant and contributes nothing at order one;
* `b_1` vanishes (`fineB_inl_eq_zero`).

* `ordinaryInterceptZero_of_whole`: `OrdinaryInterceptZero L s t σ p`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {L : LandingData} {s t : ℕ} {k : ℕ} {M : ℕ}

theorem ordinaryInterceptZero_of_whole (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hm : FineMates L s t) (hM : 2 ≤ M)
    (hA1 : ∀ o j j', partialField (inFine L j') (fineA t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) o j) = 0)
    (p : OutsideP L.μ.E L.μ.width)
    (hPP : ∀ p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0)
    (hp : (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0) :
    OrdinaryInterceptZero L s t σ p := by
  classical
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 2 o) = 0 := fun o j =>
    d.hmid 2 le_rfl hM o j
  have hPPf : ∀ p', fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0 := fun p' => by
    have h := hPP p'
    rw [firstMatrix_eq_fineMap hw σ d] at h
    exact (fineMap_injective (L := L)) (h.trans (map_zero _).symm)
  have hb0 := fineB_inl_eq_zero d.lists d.hD d.hin hm d.hs hF2 hA1 d.hb p hp
  have hF0 := partialField_clock_fineF_zero d.lists d.hD d.hin hm d.hs d.h0 p hPPf
  have hconst : wholeConst L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 (.inl p) = 0 := by
    have e : (Finset.range (1 + 1)).erase 1 = {0} := by decide
    unfold wholeConst
    rw [e, Finset.sum_singleton]
    have hF0' : wholeTwistMap L s (fineF L t L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) ((0 : ℕ) : ℤ) (.inl p)) =
        PowerSeries.C (fineMap L (fineF L t L.μ.period.toNat s L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t) (landingRows L).card) ((0 : ℕ) : ℤ) (.inl p))) :=
      wholeTwistMap_of_partial_clock s _ (by simpa using hF0)
    rw [hF0', hb0]
    simp
  have hmat := wholeResp_one_matrix d (.inl p)
  unfold OrdinaryInterceptZero
  have h1 := landingF₁_eq_wholeResp d.hmix hw s t σ (.inl p)
  have h2 : ∀ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) j =
      partialField (inCoord L j) (wholeResp L s t L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) 1 (.inl p)) := fun j => by
    unfold firstMatrix
    rw [outsideDer_eq, h1]
  rw [h1, Finset.sum_congr rfl fun j _ => by rw [h2 j]]
  rw [hconst] at hmat
  linear_combination hmat

/-- **An active numerator input is not the protected input** `p = r + s + δ`, where the response is
the constant `-1`. -/
theorem ordinary_active_ne_protected (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    (s : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
  intro h
  obtain ⟨hr1, -⟩ := period_span L.legal
  obtain ⟨hp0, -⟩ := ordinary_active_index L hW p g
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hpv : p.val = L.μ.period + s + L.δ := by omega
  have h1 := landingF₁_protected_row (s := (s : ℤ)) (t := (t : ℤ)) hc hph hW (σ := σ) p hpv
  simp only [Int.toNat_natCast] at h1
  apply hne
  unfold firstMatrix
  rw [h1]
  simp [outsideDer]

end SkewRibbonRecognition
