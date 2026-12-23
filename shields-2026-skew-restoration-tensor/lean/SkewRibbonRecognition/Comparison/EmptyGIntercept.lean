-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/EmptyGIntercept.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/EmptyGIntercept.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/EmptyGIntercept.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinarySecondFineG
import SkewRibbonRecognition.Cofaces.OrdinaryInterceptDischarge

/-!
# The returned intercept of a denominator input vanishes at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:intercept-exclusion`, empty finer
(`v = s = t = 0`): the fine response `F_0` at a denominator input has no coordinate beyond the
clock (the low positions are empty), has Euler degree `1`, and has a weight different from the
clock's, hence vanishes.  With `fineB_inr_eq_zero` the constant of the whole response at the first
order is zero, and the first response at a denominator input equals its linearization in the
outside coordinates.

* `partialField_fineF_of_ne_clock_empty`, `fineF_zero_inr_eq_zero_empty`.
* `emptyGInterceptZero`: `F_{1,g} = ∑_j A_{g j} x_j`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Polynomial

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgEGI {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

section Fine

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem partialField_fineF_of_ne_clock_empty (hw0 : L.μ.width = 0) (hs0 : s = 0) (ht0 : t = 0)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (n : ℤ)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (hout : ∀ j, c ≠ inFine L j) (o : OutIn L) :
    partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ n o) = 0 := by
  rcases c with (p | g) | w | k₀ | k₀
  · exact absurd rfl (hout (.inl p))
  · exact absurd rfl (hout (.inr g))
  · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]) n o
  · by_cases hk : k₀ ∈ lowPPositions L
    · exfalso
      have : k₀ < L.μ.width + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk0 : k₀ = s := by omega
      exact hc (by rw [hk0]; rfl)
    · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h)
        (by simp [gSet]) n o
  · by_cases hk : k₀ ∈ lowGPositions L t
    · exfalso
      have h1 := Finset.mem_filter.mp hk
      have : k₀ < L.μ.width + 1 := Finset.mem_range.mp h1.1
      exact h1.2.1 (by omega)
    · exact partialField_fineF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
        (by simp [gSet]; exact fun h => hk h) n o

theorem fineF_zero_inr_eq_zero_empty (hw0 : L.μ.width = 0) (hs0 : s = 0) (ht0 : t = 0)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hs : s ∈ lowPPositions L)
    (h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp : (0 : ℤ) < (g.val.toNat : ℤ) - δ) :
    fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inr g) = 0 := by
  set o : OutIn L := .inr g with ho
  have hpar : ∀ c, c ≠ clockCoord L s →
      partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0 := fun c hc => by
    by_cases hout : ∃ j, c = inFine L j
    · obtain ⟨j, rfl⟩ := hout
      exact h0 o j
    · push Not at hout
      exact partialField_fineF_of_ne_clock_empty hw0 hs0 ht0 hD 0 c hc hout o
  have hEul : fineEuler L (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) =
      fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o := by
    rw [fineEuler_fineF t _ s δ B₀ C₀ hD 0 o]
    have hk : inKind L o = false := rfl
    rw [hk]; simp
  obtain ⟨q, hq⟩ := eq_rat_mul_clock hs _ hpar hEul
  refine eq_zero_of_weight_clock (t := t) hs _ q hq
    ((s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 0) ?_ ?_
  · have := fineWeight_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD 0 o
    push_cast at this ⊢
    exact this
  · have : (inPos L o : ℤ) = (g.val.toNat : ℤ) := rfl
    rw [this]
    intro h; subst ht0; omega

end Fine

section Whole

variable {L : LandingData} {s t : ℕ} {M : ℕ}

theorem emptyGInterceptZero (hw0 : L.μ.width = 0) (hs0 : s = 0) (ht0 : t = 0)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hm : FineMates L s t) (hM : 2 ≤ M)
    (hA1 : ∀ o j j', partialField (inFine L j') (fineA t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) o j) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp : (0 : ℤ) < (g.val.toNat : ℤ) - L.δ)
    (hp' : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0) :
    landingF₁ L s t σ (.inr g) - ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
      (.inr g) j * outsideCoord (landingPC L) (landingGC L) j = 0 := by
  classical
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 2 o) = 0 := fun o j =>
    d.hmid 2 le_rfl hM o j
  have hb0 := fineB_inr_eq_zero d.lists d.hD d.hin hm d.hs hF2 hA1 d.hb g hp'
  have hF0 := fineF_zero_inr_eq_zero_empty hw0 hs0 ht0 d.hD d.hs d.h0 g hp
  have hw : 0 ≤ L.μ.width := by positivity
  have hconst : wholeConst L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 (.inr g) = 0 := by
    have e : (Finset.range (1 + 1)).erase 1 = {0} := by decide
    unfold wholeConst
    rw [e, Finset.sum_singleton]
    have : fineF L t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) ((0 : ℕ) : ℤ) (.inr g) = 0 := by
      simpa using hF0
    rw [this, hb0]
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
