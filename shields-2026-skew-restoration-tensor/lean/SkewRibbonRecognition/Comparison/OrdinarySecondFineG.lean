-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinarySecondFineG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinarySecondFineG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinarySecondFineG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinarySecondFine

/-!
# The second fine response at a denominator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the possible
`R₂d₀ + R₁d₁` terms are absent"), denominator side: at a denominator input `g` the fine response
has coherent degree `1`, depends on the clock alone, hence is a rational multiple of the clock
`R₀`, and its weight forces the multiple to vanish unless the weight of the input equals that of
`R₀`.

* `eq_rat_mul_clock`: a clock-only element of Euler degree `1` is `q R₀`.
* `eq_zero_of_weight_clock`: such an element of another weight vanishes.
* `fineF_two_inr_eq_zero`: `F_{2,g} = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOSG {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem eq_rat_mul_clock (hs : s ∈ lowPPositions L) (f : CoordField (FineCoords L))
    (hpar : ∀ c, c ≠ clockCoord L s → partialField c f = 0) (hEul : fineEuler L f = f) :
    ∃ q : ℚ, f = (q : CoordField (FineCoords L)) * coordElt (clockCoord L s) := by
  have hcl : (coordElt (clockCoord L s) : CoordField (FineCoords L)) ≠ 0 := coordElt_ne_zero' _
  have hc1 : coordElt (clockCoord L s) * partialField (clockCoord L s) f = f := by
    rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
    · exact hEul
    · intro c _ hc
      rw [hpar c hc, mul_zero]
    · intro hn
      exact absurd (lowPC_mem_eulerSet hs) hn
  set g := f * (coordElt (clockCoord L s))⁻¹ with hg
  have hgf : g * coordElt (clockCoord L s) = f := by rw [hg]; field_simp
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero g fun c => by
    have h := congrArg (partialField c) hgf
    rw [Derivation.leibniz] at h
    simp only [smul_eq_mul] at h
    by_cases hc : c = clockCoord L s
    · subst hc
      rw [partialField_coordElt, if_pos rfl] at h
      have h3 : partialField (clockCoord L s) g * (coordElt (clockCoord L s) *
          coordElt (clockCoord L s)) = 0 := by
        linear_combination (coordElt (clockCoord L s) : CoordField (FineCoords L)) * h + hc1 - hgf
      exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hcl hcl)
    · rw [partialField_coordElt, if_neg hc, hpar c hc, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hcl
  exact ⟨q, by rw [← hgf, hq]⟩


theorem eq_zero_of_weight_clock (hs : s ∈ lowPPositions L) (f : CoordField (FineCoords L))
    (q : ℚ) (hq : f = (q : CoordField (FineCoords L)) * coordElt (clockCoord L s)) (w : ℤ)
    (hw : fineWeight L t f = (w : CoordField (FineCoords L)) * f)
    (hne : w ≠ (s : ℤ) - t) : f = 0 := by
  have hm : clockCoord L s ∈ weightSet L t := lowPC_mem_weightSet hs
  have hcw : fineCoordWeight L t (clockCoord L s) = (s : ℤ) - t := rfl
  have h1 : fineWeight L t f = (q : CoordField (FineCoords L)) *
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) * coordElt (clockCoord L s) := by
    rw [hq, Derivation.leibniz, fineWeight_rat, fineWeight_coordElt, if_pos hm, hcw]
    simp only [smul_eq_mul]; ring
  rw [h1, hq] at hw
  have h2 : ((q : CoordField (FineCoords L)) * coordElt (clockCoord L s)) *
      (((s : ℤ) - t : ℤ) - w : ℤ) = 0 := by
    push_cast at hw ⊢; linear_combination hw
  have hne' : ((((s : ℤ) - t : ℤ) - w : ℤ) : CoordField (FineCoords L)) ≠ 0 := by
    have := charZero_coordField (FineCoords L)
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
  rw [hq]
  exact (mul_eq_zero.mp h2).resolve_right hne'


/-- **The second fine response at a denominator input.** -/
theorem fineF_two_inr_eq_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 3 o) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp : (2 * L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ ≠ 0) :
    fineF L t L.μ.period.toNat s δ B₀ C₀ 2 (.inr g) = 0 := by
  set o : OutIn L := .inr g with ho
  have hpar : ∀ c, c ≠ clockCoord L s →
      partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0 := fun c hc => by
    by_cases hout : ∃ j, c = inFine L j
    · obtain ⟨j, rfl⟩ := hout
      exact hF2 o j
    · push Not at hout
      exact partialField_fineF_of_ne_clock hl hD hin hm 2 (by simpa using hF3) c hc hout o
  have hEul : fineEuler L (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) =
      fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o := by
    rw [fineEuler_fineF t _ s δ B₀ C₀ hD 2 o]
    simp [o, inKind]
  obtain ⟨q, hq⟩ := eq_rat_mul_clock hs _ hpar hEul
  refine eq_zero_of_weight_clock (t := t) hs _ q hq
    ((s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2) ?_ ?_
  · have := fineWeight_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD 2 o
    push_cast at this ⊢
    exact this
  · have : (inPos L o : ℤ) = (g.val.toNat : ℤ) := rfl
    rw [this]
    intro h; apply hp; linarith

/-- **The intercept at a denominator input vanishes off the protected input.** -/
theorem fineB_inr_eq_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ ≠ 0) :
    fineB t L.μ.period.toNat s δ B₀ C₀ (.inr g) = 0 := by
  set o : OutIn L := .inr g with ho
  have hpar : ∀ c, c ≠ clockCoord L s →
      partialField c (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0 := fun c hc =>
    partialField_fineB_of_ne_clock hl hD hin hm hF2 hA1 hb c hc o
  have hEul : fineEuler L (fineB t L.μ.period.toNat s δ B₀ C₀ o) =
      fineB t L.μ.period.toNat s δ B₀ C₀ o := by
    have hk : inKind L o = false := rfl
    have hterm : ∀ j : OutIn L, fineEuler L (fineA t L.μ.period.toNat s δ B₀ C₀ o j *
        coordElt (inFine L j)) = fineA t L.μ.period.toNat s δ B₀ C₀ o j * coordElt (inFine L j) :=
      fun j => by
      rw [Derivation.leibniz, fineEuler_fineA t _ s δ B₀ C₀ hD o j, fineEuler_coordElt, hk]
      by_cases hj : inKind L j = true
      · rw [if_pos ((inFine_mem_eulerSet_iff j).mpr hj), if_pos hj]
        simp [mul_comm]
      · have hj' : inKind L j = false := by simpa using hj
        rw [if_neg (fun h => hj ((inFine_mem_eulerSet_iff j).mp h)), if_neg hj]
        simp [hj', mul_comm]
    unfold fineB
    rw [map_sub, fineEuler_fineF t _ s δ B₀ C₀ hD 1 o, hk, if_neg (by simp), map_sum,
      Finset.sum_congr rfl fun j _ => hterm j]
  obtain ⟨q, hq⟩ := eq_rat_mul_clock hs _ hpar hEul
  refine eq_zero_of_weight_clock (t := t) hs _ q hq ((s + L.μ.period.toNat + δ - (inPos L o : ℤ) : ℤ)) ?_ ?_
  · exact fineWeight_fineB (s := s) (δ := δ) (B₀ := B₀) (C₀ := C₀) hD o
  · have : (inPos L o : ℤ) = (g.val.toNat : ℤ) := rfl
    rw [this]
    intro h; apply hp; linarith


/-- **The clock does not move the first response at a denominator input.** -/
theorem partialField_clock_fineF_one_inr (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ ≠ 0)
    (hGGf : ∀ g', fineA t L.μ.period.toNat s δ B₀ C₀ (.inr g) (.inr g') = 0) :
    partialField (clockCoord L s) (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 (.inr g)) = 0 := by
  have hb0 := fineB_inr_eq_zero hl hD hin hm hs hF2 hA1 hb g hp
  unfold fineB at hb0
  have hF1 : fineF L t L.μ.period.toNat s δ B₀ C₀ 1 (.inr g) =
      ∑ j, fineA t L.μ.period.toNat s δ B₀ C₀ (.inr g) j * coordElt (inFine L j) :=
    sub_eq_zero.mp hb0
  rw [hF1, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hjc : clockCoord L s ≠ inFine L j := fun h => inFine_ne_clock s j h.symm
  rw [Derivation.leibniz, partialField_coordElt, if_neg hjc]
  have hA0 : partialField (clockCoord L s)
      (fineA t L.μ.period.toNat s δ B₀ C₀ (.inr g) j) = 0 := by
    rcases j with p | g'
    · have hEul := fineEuler_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD (.inr g) (.inl p)
      have hk : inKind L (.inl p : OutIn L) = true := rfl
      have hk' : inKind L (.inr g : OutIn L) = false := rfl
      rw [hk, hk', if_pos rfl, if_neg (by simp)] at hEul
      simp only [sub_self, zero_mul] at hEul
      rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
      · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
      · intro c _ hc
        rw [partialField_fineA_of_ne_clock hl hD hin hm hF2 hA1 c hc (.inr g) (.inl p), mul_zero]
      · intro hn
        exact absurd (lowPC_mem_eulerSet hs) hn
    · rw [hGGf g', map_zero]
  rw [hA0]
  simp

/-- **The second response of the chart with waves at a denominator input.** -/
theorem wave_second_denominator {M : ℕ} (d : WholeData L s t δ B₀ C₀ M) (hm : FineMates L s t)
    (hM : 3 ≤ M)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (g : OutsideG L.μ.E L.μ.width)
    (hp1 : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ ≠ 0)
    (hp2 : (2 * L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ ≠ 0)
    (hGGf : ∀ g', fineA t L.μ.period.toNat s δ B₀ C₀ (.inr g) (.inr g') = 0)
    (h0 : fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inr g) = 0) :
    coeffZ 2 (kindF (inKind L (.inr g)) (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀
        (inPos L (.inr g)))
      = ∑ j : OutIn L, fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ (.inr g) j) *
          PowerSeries.coeff 1 (waveTail L j) := by
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0 :=
    fun o j => d.hmid 2 le_rfl (by omega) o j
  have hF3 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 3 o) = 0 :=
    fun o j => d.hmid 3 (by omega) hM o j
  have e2 := fineF_two_inr_eq_zero d.lists d.hD d.hin hm d.hs hF2 hF3 g hp2
  have e1 := partialField_clock_fineF_one_inr d.lists d.hD d.hin hm d.hs hF2 hA1 d.hb g hp1 hGGf
  rw [wave_second_response d (.inr g) h0, e2, e1]
  simp

end SkewRibbonRecognition.Comparison
