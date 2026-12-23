-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryInterceptFine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryInterceptFine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryInterceptFine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Avan
import SkewRibbonRecognition.Comparison.PairWeightLine

/-!
# The order-one intercept of the fine response at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:coface-data`:
`F_1 = A x + b_1`, where `b_{1,P} = c_P` is a rational constant and "the only potential `P` intercept
at order one is beyond `N_J` because `s > w`".

* `partialField_fineF_one_of_ne_clock`: a coordinate that is neither outside nor the clock does not
  move `F_1` (a low coordinate moves `F_1` as its high mate moves `F_2`, which is outside constant).
* `partialField_fineB_of_ne_clock`: the intercept `b_1 = F_1 - A x` depends on the clock alone.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOIF {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **A coordinate that is neither outside nor the clock does not move `F_1`.** -/
theorem partialField_fineF_one_of_ne_clock (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (hout : ∀ j, c ≠ inFine L j) (o : OutIn L) :
    partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o) = 0 := by
  rcases c with (p | g) | w | k₀ | k₀
  · exact absurd rfl (hout (.inl p))
  · exact absurd rfl (hout (.inr g))
  · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]) 1 o
  · by_cases hk : k₀ ∈ lowPPositions L
    · have hks : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
      obtain ⟨p, hp⟩ := hm.lowP k₀ hk hks
      have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
        (partial_P_lowP hk) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)) n)
      have hP1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
        (partial_P_outP p) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
      rw [hp] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowPC k₀ : FineCoords L)
        (outPC p) k₀ _ hP0 hP1 1 o
      have h2 : (1 : ℤ) + 1 = 2 := by norm_num
      rw [← hal, h2]
      exact hF2 o (.inl p)
    · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h)
        (by simp [gSet]) 1 o
  · by_cases hk : k₀ ∈ lowGPositions L t
    · obtain ⟨g, hg⟩ := hm.lowG k₀ hk
      have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
        (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
      have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
        (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
      rw [hg] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowGC k₀ : FineCoords L)
        (outGC g) k₀ _ hP0 hP1 1 o
      have h2 : (1 : ℤ) + 1 = 2 := by norm_num
      rw [← hal, h2]
      exact hF2 o (.inr g)
    · exact partialField_fineF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
        (by simp [gSet]; exact fun h => hk h) 1 o

/-- **The order-one intercept depends on the clock alone.** -/
theorem partialField_fineB_of_ne_clock (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (o : OutIn L) :
    partialField c (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0 := by
  by_cases hout : ∃ j, c = inFine L j
  · obtain ⟨j, rfl⟩ := hout
    exact hb o j
  · push Not at hout
    unfold fineB
    rw [map_sub, partialField_fineF_one_of_ne_clock hl hD hin hm hF2 c hc hout o, zero_sub,
      neg_eq_zero, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, partialField_fineA_of_ne_clock hl hD hin hm hF2 hA1 c hc o j,
      partialField_coordElt, if_neg (hout j)]
    simp

/-- **The intercept has weight `s + r + δ - i_o`.** -/
theorem fineWeight_fineB
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det) (o : OutIn L) :
    fineWeight L t (fineB t L.μ.period.toNat s δ B₀ C₀ o)
      = ((s + L.μ.period.toNat + δ - (inPos L o : ℤ) : ℤ) : CoordField (FineCoords L)) *
          fineB t L.μ.period.toNat s δ B₀ C₀ o := by
  unfold fineB
  rw [map_sub, fineWeight_fineF t _ s δ B₀ C₀ hD 1 o, map_sum]
  have hj : ∀ j : OutIn L, fineWeight L t (fineA t L.μ.period.toNat s δ B₀ C₀ o j *
      coordElt (inFine L j)) =
      ((s + L.μ.period.toNat + δ - (inPos L o : ℤ) : ℤ) : CoordField (FineCoords L)) *
        (fineA t L.μ.period.toNat s δ B₀ C₀ o j * coordElt (inFine L j)) := fun j => by
    have hm : inFine L j ∈ weightSet L t := by
      cases j
      · exact outPC_mem_weightSet _
      · exact outGC_mem_weightSet _
    have hw : fineCoordWeight L t (inFine L j) = (inPos L j : ℤ) - t := by
      cases j <;> simp [fineCoordWeight, inFine, inPos]
    rw [Derivation.leibniz, fineWeight_fineA t _ s δ B₀ C₀ hD o j, fineWeight_coordElt, if_pos hm, hw]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum]
  push_cast
  ring

/-- **The intercept at a numerator input vanishes off the protected input.**  The intercept is a
function of the clock alone (`partialField_fineB_of_ne_clock`) of coherent degree `0` (the scaling of
the numerator coordinates), hence a rational constant; its weight `s + r + δ - i_o` then forces it to
vanish unless `i_o = s + r + δ`. -/
theorem fineB_inl_eq_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (p : OutsideP L.μ.E L.μ.width)
    (hp : (s : ℤ) + L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0) :
    fineB t L.μ.period.toNat s δ B₀ C₀ (.inl p) = 0 := by
  set o : OutIn L := .inl p with ho
  set b := fineB t L.μ.period.toNat s δ B₀ C₀ o with hbdef
  have hpar : ∀ c, c ≠ clockCoord L s → partialField c b = 0 := fun c hc =>
    partialField_fineB_of_ne_clock hl hD hin hm hF2 hA1 hb c hc o
  -- the coherent scaling of the numerator coordinates kills the intercept
  have hEul : fineEuler L b = 0 := by
    have hk : inKind L o = true := rfl
    unfold fineB at hbdef
    rw [hbdef, map_sub, fineEuler_fineF t _ s δ B₀ C₀ hD 1 o, if_pos hk, map_sum, sub_eq_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [Derivation.leibniz, fineEuler_fineA t _ s δ B₀ C₀ hD o j, fineEuler_coordElt]
    by_cases hj : inKind L j = true
    · rw [if_pos ((inFine_mem_eulerSet_iff j).mpr hj), if_pos hk, if_pos hj]
      simp only [smul_eq_mul]
      push_cast
      ring
    · have hj' : inKind L j = false := by simpa using hj
      rw [if_neg (fun h => hj ((inFine_mem_eulerSet_iff j).mp h)), if_pos hk, if_neg hj]
      simp
  have hclock : partialField (clockCoord L s) b = 0 := by
    rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
    · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
    · intro c _ hc
      rw [hpar c hc, mul_zero]
    · intro hn
      exact absurd (lowPC_mem_eulerSet hs) hn
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero b fun c => by
    by_cases hc : c = clockCoord L s
    · rw [hc]; exact hclock
    · exact hpar c hc
  have hw := fineWeight_fineB (s := s) (δ := δ) (B₀ := B₀) (C₀ := C₀) hD o
  rw [← hbdef, hq, fineWeight_rat] at hw
  have hne : (((s : ℤ) + L.μ.period.toNat + δ - (inPos L o : ℤ) : ℤ) :
      CoordField (FineCoords L)) ≠ 0 := by
    have : (inPos L o : ℤ) = (p.val.toNat : ℤ) := rfl
    rw [this]
    exact_mod_cast hp
  rw [hq]
  have := (mul_eq_zero.mp hw.symm).resolve_left hne
  rw [this]

end SkewRibbonRecognition.Comparison
