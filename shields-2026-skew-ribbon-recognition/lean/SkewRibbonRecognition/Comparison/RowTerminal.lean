/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.LandingFirstOrdFull
import SkewRibbonRecognition.Comparison.LandingStageC2Fine
import SkewRibbonRecognition.Comparison.SplBaselineGrad
import SkewRibbonRecognition.Comparison.SplRowValueWhole
/-!
# Terminal coefficient of the pinched row value

Formalizes the terminal coefficient in `ph:gradient` and `ph:row-value` of
`shields-2026-skew-ribbon-recognition.tex`, preserving both carry cases.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing PowerSeries Finset

attribute [local instance] Classical.propDecidable

private theorem fineGz_above_span {L : LandingData} (t : ℕ) (ht : t ≤ L.μ.width)
    {z : ℤ} (hz : (span L.μ.E : ℤ) ≤ z) : fineGz L t z = 0 := by
  unfold fineGz
  split_ifs with hz0
  · rw [coeff_fineBaseG]
    have hspan := (period_span L.legal).2
    have hr := L.legal.period_pos
    have hzt : z.toNat ≠ t := by omega
    have hg (g : OutsideG L.μ.E L.μ.width) : z.toNat ≠ g.val.toNat := by
      have h := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
      omega
    have hj (j : ℕ) (hj : j ∈ lowGPositions L t) : z.toNat ≠ j := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp (show j ∈
        (Finset.range (L.μ.width + 1)).filter _ from hj)).1
      omega
    rw [ite_eq_right hzt, Finset.sum_eq_zero (fun j h => ite_eq_right (hj j h)),
      Finset.sum_eq_zero (fun g _ => ite_eq_right (hg g))]
    simp
  · rfl

private theorem terminal_of_finite_baseline {K : Type*} [Field K] (J T : ℕ → K)
    {a b : ℕ} (hab : a ≤ b) (hJ : J 2 ≠ 0)
    (h : ∑ n ∈ Icc a b, J (b - n + 2) * T n = 0)
    (hT : ∀ n, a ≤ n → n < b → T n = 0) : T b = 0 := by
  rw [Finset.sum_eq_single_of_mem b (mem_Icc.mpr ⟨hab, le_rfl⟩) (fun n hn hne => by
    have hn' := mem_Icc.mp hn
    rw [hT n hn'.1 (lt_of_le_of_ne hn'.2 hne), mul_zero]), Nat.sub_self, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hJ

/-- The terminal row value from the whole baseline, for either carry in `ph:row-value`.
All earlier baseline terms vanish already, since their prescribed denominator indices
lie above the span. -/
theorem fine_row_top_of_baseline {L : LandingData} {s t τ β k : ℕ}
    (B C : Fin k → ℕ) (hτ : τ ≤ 1) (ht : t ≤ L.μ.width) (hδ : 0 < L.δ)
    (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hl : WholeLists L s (fun b => (B b : ℤ)) (fun c => (C c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B b : ℤ))
      (fun c => (C c : ℤ))).det)
    (hJ1 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1 = 0)
    (hJ2 : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0)
    (hBase : BaselineJ (landingArray L s) (landingR L)
      (landingRecord L s t L.μ.period.toNat B C β) L.M τ)
    (hE : ∀ m ≤ L.M - 2 + τ, fineE L t L.μ.period.toNat s L.δ
      (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) β τ m = 0) :
    fineE L t L.μ.period.toNat s L.δ (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) β τ
      (L.M - 1 + τ) = 0 := by
  obtain ⟨hr, hrz⟩ := period_toNat_pos L
  have hv : (L.μ.width : ℤ) < L.μ.period := L.legal.2.2.1.2
  have hM : 3 ≤ L.M := L.span_ge
  have hspan := (period_span L.legal).2
  let N := L.M - 1 + τ
  have hz (m : ℕ) (hm : 2 + τ ≤ m) :
      fineGz L t (((m : ℤ) - τ) * L.μ.period.toNat + L.δ + t) = 0 := by
    apply fineGz_above_span t ht
    have hm' : (2 : ℤ) ≤ (m : ℤ) - τ := by omega
    have hr' : (0 : ℤ) ≤ L.μ.period.toNat := by positivity
    have h := mul_le_mul_of_nonneg_right hm' hr'
    omega
  have hlow (m : ℕ) (hm : m < N) :
      landingRecord L s t L.μ.period.toNat B C β m =
        -fineMap L (fineGz L t (((m : ℤ) - τ) * L.μ.period.toNat + L.δ + t)) :=
    landingRecord_eq_neg_fineMap hmix hs hr.ne' B C β τ (L.M - 2 + τ) hl hD hE m
      (by dsimp [N] at hm; omega)
  have hlowZero (m : ℕ) (hm : 2 + τ ≤ m) (hmN : m < N) :
      landingRecord L s t L.μ.period.toNat B C β m = 0 := by
    rw [hlow m hmN, hz m hm, map_zero, neg_zero]
  let J := fun b => jacobiForm (landingArray L s)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b
  have hB : ∑ n ∈ Icc (2 + τ) N, J (N - n + 2) * landingRecord L s t L.μ.period.toNat B C β n = 0 := by
    rcases (show τ = 0 ∨ τ = 1 by omega) with rfl | rfl
    · have h := baselineJ_zero_range (landingArray L s) (landingR L)
        (landingRecord L s t L.μ.period.toNat B C β) L.M hM hBase hJ1
      simp only [N, add_zero] at h ⊢
      refine Eq.trans (Finset.sum_congr rfl fun n hn => ?_) h
      have hn' := mem_Icc.mp hn
      change J _ * _ = J _ * _
      rw [show L.M - 1 - n + 2 = L.M - n + 1 by omega]
    · simpa [N, show L.M - 1 + 1 = L.M by omega, J] using
        baselineJ_one_range (landingArray L s) (landingR L)
          (landingRecord L s t L.μ.period.toNat B C β) L.M hM hBase
  have hTop := terminal_of_finite_baseline J _ (show 2 + τ ≤ N by dsimp [N]; omega) hJ2 hB hlowZero
  have htw := landingRecord_eq_twist s t hmix hs hr.ne' B C β hl hD N
  rw [hTop] at htw
  rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_wholeTwistMap] at htw
  have hsum : (∑ m ∈ range N, PowerSeries.coeff (N - m) (wholeTwistMap L s
      (PowerSeries.coeff m (rowRecordAt (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ)
        (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) (β : ℤ))))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := mem_range.mp hm
    have hmE := hE m (by dsimp [N] at hm'; omega)
    unfold fineE fineRec at hmE
    rw [eq_neg_of_add_eq_zero_left hmE, map_neg, wholeTwistMap_fineGz, map_neg,
      PowerSeries.coeff_C, ite_eq_right (by omega), neg_zero]
  rw [hsum, zero_add] at htw
  change fineE L t L.μ.period.toNat s L.δ (fun b => (B b : ℤ)) (fun c => (C c : ℤ)) β τ N = 0
  unfold fineE fineRec
  rw [hz N (by dsimp [N]; omega), add_zero]
  exact (fineMap_injective (L := L)) (htw.symm.trans (map_zero _).symm)

end SkewRibbonRecognition.Comparison
