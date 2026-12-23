-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinarySecondFine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinarySecondFine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinarySecondFine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinaryInterceptFine
import SkewRibbonRecognition.Comparison.OrdinaryInterceptWhole
import SkewRibbonRecognition.Comparison.PairWeightLine
import SkewRibbonRecognition.Comparison.LandingWaveSecond

/-!
# The second fine response at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the possible
`R₂d₀ + R₁d₁` terms are absent at these private active rows"): at a numerator input `p` the order-two
fine response `F_{2,p}` depends on the clock alone, has coherent degree `0`, hence is a rational
constant, and its weight `s + 2r + δ - p` forces it to vanish unless `p = s + 2r + δ`.

* `partialField_fineF_of_ne_clock`: a coordinate that is neither outside nor the clock does not
  move `F_n`, given the outside constancy of `F_{n+1}`.
* `fineF_two_inl_eq_zero`: `F_{2,p} = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOSF {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **A coordinate that is neither outside nor the clock does not move `F_n`**, given that `F_{n+1}`
is outside constant. -/
theorem partialField_fineF_of_ne_clock (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t) (n : ℤ)
    (hFn : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ (n + 1) o) = 0)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (hout : ∀ j, c ≠ inFine L j) (o : OutIn L) :
    partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ n o) = 0 := by
  rcases c with (p | g) | w | k₀ | k₀
  · exact absurd rfl (hout (.inl p))
  · exact absurd rfl (hout (.inr g))
  · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]) n o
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
        (outPC p) k₀ _ hP0 hP1 n o
      rw [← hal]
      exact hFn o (.inl p)
    · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h)
        (by simp [gSet]) n o
  · by_cases hk : k₀ ∈ lowGPositions L t
    · obtain ⟨g, hg⟩ := hm.lowG k₀ hk
      have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
        (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
      have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
        (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
      rw [hg] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowGC k₀ : FineCoords L)
        (outGC g) k₀ _ hP0 hP1 n o
      rw [← hal]
      exact hFn o (.inr g)
    · exact partialField_fineF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
        (by simp [gSet]; exact fun h => hk h) n o

/-- **The second fine response at a numerator input vanishes off the protected input.** -/
theorem fineF_two_inl_eq_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 3 o) = 0)
    (p : OutsideP L.μ.E L.μ.width)
    (hp : (s : ℤ) + 2 * L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0) :
    fineF L t L.μ.period.toNat s δ B₀ C₀ 2 (.inl p) = 0 := by
  set o : OutIn L := .inl p with ho
  set b := fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o with hbdef
  have hpar : ∀ c, c ≠ clockCoord L s → partialField c b = 0 := fun c hc => by
    by_cases hout : ∃ j, c = inFine L j
    · obtain ⟨j, rfl⟩ := hout
      exact hF2 o j
    · push Not at hout
      exact partialField_fineF_of_ne_clock hl hD hin hm 2 (by simpa using hF3) c hc hout o
  have hEul : fineEuler L b = 0 := by
    have hk : inKind L o = true := rfl
    rw [hbdef, fineEuler_fineF t _ s δ B₀ C₀ hD 2 o, if_pos hk]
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
  have hw := fineWeight_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD 2 o
  rw [← hbdef, hq, fineWeight_rat] at hw
  have hne : (((s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2 : ℤ) :
      CoordField (FineCoords L)) ≠ 0 := by
    have : (inPos L o : ℤ) = (p.val.toNat : ℤ) := rfl
    rw [this]
    have : (s : ℤ) - ((p.val.toNat : ℤ) - δ) + L.μ.period.toNat * 2 =
        (s : ℤ) + 2 * L.μ.period.toNat + δ - (p.val.toNat : ℤ) := by ring
    rw [this]
    exact_mod_cast hp
  rw [hq]
  have := (mul_eq_zero.mp hw.symm).resolve_left hne
  rw [this]


/-- **The clock does not move the first response at a numerator input.** -/
theorem partialField_clock_fineF_one_inl (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (p : OutsideP L.μ.E L.μ.width)
    (hp : (s : ℤ) + L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0)
    (hPPf : ∀ p', fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) (.inl p') = 0) :
    partialField (clockCoord L s) (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 (.inl p)) = 0 := by
  have hb0 := fineB_inl_eq_zero hl hD hin hm hs hF2 hA1 hb p hp
  unfold fineB at hb0
  have hF1 : fineF L t L.μ.period.toNat s δ B₀ C₀ 1 (.inl p) =
      ∑ j, fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) j * coordElt (inFine L j) :=
    sub_eq_zero.mp hb0
  rw [hF1, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hjc : clockCoord L s ≠ inFine L j := fun h => inFine_ne_clock s j h.symm
  rw [Derivation.leibniz, partialField_coordElt, if_neg hjc]
  have hA0 : partialField (clockCoord L s)
      (fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) j) = 0 := by
    rcases j with p' | g
    · rw [hPPf p', map_zero]
    · have hEul := fineEuler_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD (.inl p) (.inr g)
      have hk : inKind L (.inl p : OutIn L) = true := rfl
      have hk' : inKind L (.inr g : OutIn L) = false := rfl
      rw [hk, hk', if_pos rfl, if_neg (by simp), sub_self, zero_mul, fineEuler_apply,
        Finset.sum_eq_single (clockCoord L s)] at hEul
      · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
      · intro c _ hc
        rw [partialField_fineA_of_ne_clock hl hD hin hm hF2 hA1 c hc (.inl p) (.inr g), mul_zero]
      · intro hn
        exact absurd (lowPC_mem_eulerSet hs) hn
  rw [hA0]
  simp


/-- **The second response of the chart with waves at a numerator input.**  Away from the two
protected inputs, `u²` of the response is the first-matrix term alone. -/
theorem wave_second_numerator {M : ℕ} (d : WholeData L s t δ B₀ C₀ M) (hm : FineMates L s t)
    (hM : 3 ≤ M)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (p : OutsideP L.μ.E L.μ.width)
    (hp1 : (s : ℤ) + L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0)
    (hp2 : (s : ℤ) + 2 * L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0)
    (hPPf : ∀ p', fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) (.inl p') = 0)
    (h0 : fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inl p) = 0) :
    coeffZ 2 (kindF (inKind L (.inl p)) (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀
        (inPos L (.inl p)))
      = ∑ j : OutIn L, fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) j) *
          PowerSeries.coeff 1 (waveTail L j) := by
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0 :=
    fun o j => d.hmid 2 le_rfl (by omega) o j
  have hF3 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 3 o) = 0 :=
    fun o j => d.hmid 3 (by omega) hM o j
  have e2 := fineF_two_inl_eq_zero d.lists d.hD d.hin hm d.hs hF2 hF3 p hp2
  have e1 := partialField_clock_fineF_one_inl d.lists d.hD d.hin hm d.hs hF2 hA1 d.hb p hp1 hPPf
  rw [wave_second_response d (.inl p) h0, e2, e1]
  simp

end SkewRibbonRecognition.Comparison
