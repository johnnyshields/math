-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplMid.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplMid.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplMid.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueMin

/-!
# The middle fine responses vanish

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: for `2 ≤ m` with
`∂_{outside} F_{m+1} = 0`, every partial of `F_m` other than the clock partial vanishes (outside
coordinates by outside constancy, low coordinates through the mate alias onto `F_{m+1}`), so
`F_m` is a rational constant (numerator row) or a rational multiple of the clock (denominator row),
and a nonzero weight kills it (`fineF_mid_eq_zero`).  These are the order-`≥ 2` constants of the
whole response, the middle piece `ConstResidueMid`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSMid {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- Every non-clock partial of `F_m` vanishes, given the outside constancy of `F_m` and `F_{m+1}`. -/
theorem partialField_fineF_mid_of_ne_clock (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (m : ℕ)
    (hOut : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ m o) = 0)
    (hOut1 : ∀ o j, partialField (inFine L j)
      (fineF L t L.μ.period.toNat s δ B₀ C₀ ((m : ℤ) + 1) o) = 0)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (o : OutIn L) :
    partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ m o) = 0 := by
  rcases c with (p | g) | w | k₀ | k₀
  · exact hOut o (.inl p)
  · exact hOut o (.inr g)
  · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]) _ o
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
        (outPC p) k₀ _ hP0 hP1 (m : ℤ) o
      rw [← hal]
      exact hOut1 o (.inl p)
    · exact partialField_fineF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h)
        (by simp [gSet]) _ o
  · by_cases hk : k₀ ∈ lowGPositions L t
    · obtain ⟨g, hg⟩ := hm.lowG k₀ hk
      have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
        (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
      have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
        (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
      rw [hg] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowGC k₀ : FineCoords L)
        (outGC g) k₀ _ hP0 hP1 (m : ℤ) o
      rw [← hal]
      exact hOut1 o (.inr g)
    · exact partialField_fineF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
        (by simp [gSet]; exact fun h => hk h) _ o

/-- **A middle fine response vanishes.**  For a numerator row, the weight
`s - (i - δ) + r m` is nonzero; for a denominator row it differs from the clock weight `s - t`. -/
theorem fineF_mid_eq_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L) (m : ℕ)
    (hOut : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ m o) = 0)
    (hOut1 : ∀ o j, partialField (inFine L j)
      (fineF L t L.μ.period.toNat s δ B₀ C₀ ((m : ℤ) + 1) o) = 0)
    (o : OutIn L)
    (hw : (inKind L o = true → (s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * m ≠ 0) ∧
      (inKind L o = false → (s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * m ≠ (s : ℤ) - t)) :
    fineF L t L.μ.period.toNat s δ B₀ C₀ m o = 0 := by
  have hpar := fun c hc => partialField_fineF_mid_of_ne_clock hl hD hin hm m hOut hOut1 c hc o
  have hwt := fineWeight_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD (m : ℤ) o
  have hEul := fineEuler_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD (m : ℤ) o
  cases hk : inKind L o
  · rw [hk] at hEul
    simp only [if_false, Bool.false_eq_true] at hEul
    obtain ⟨q, hq⟩ := eq_rat_mul_clock hs _ hpar hEul
    exact eq_zero_of_weight_clock (t := t) hs _ q hq
      ((s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * m)
      (by simpa using hwt) (hw.2 hk)
  · rw [hk] at hEul
    simp only [if_true] at hEul
    have hclk : partialField (clockCoord L s)
        (fineF L t L.μ.period.toNat s δ B₀ C₀ m o) = 0 := by
      rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
      · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
      · intro c _ hc
        rw [hpar c hc, mul_zero]
      · intro hn
        exact absurd (clockCoord_mem_eulerSet hs) hn
    obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero
      (fineF L t L.μ.period.toNat s δ B₀ C₀ m o) fun c => by
      by_cases hc : c = clockCoord L s
      · rw [hc]; exact hclk
      · exact hpar c hc
    have hw' := hwt
    rw [hq, fineWeight_rat] at hw'
    have hne : ((((s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * m : ℤ)) :
        CoordField (FineCoords L)) ≠ 0 := by
      have := charZero_coordField (FineCoords L)
      exact_mod_cast hw.1 hk
    rw [hq]
    exact (mul_eq_zero.mp hw'.symm).resolve_left hne

end SkewRibbonRecognition.Comparison
