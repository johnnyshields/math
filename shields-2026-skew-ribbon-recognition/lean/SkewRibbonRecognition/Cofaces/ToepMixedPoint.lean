/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ToepMixedExist
import SkewRibbonRecognition.Cofaces.AmpLambdaPoint2Spec

/-!
# A point of the mixed amplified chart with the coherent letters through `2r + v`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` ("the actual dense
chart"): over the coherent field there is a point of the chart of a case-(d) finer at horizon
two, with the returned series in the denominator, at which the constant term of the denominator
is nonzero and the alphabet `P / G` is `cohH` through degree `2r + v`.  Its denominator
coordinates are the baseline solution `g` on `mixCols`, and the depth-one wave of an outside
column `o` is `g (r + o)`.

* `lambda_point_amp_mixed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCofactorIndependence SkewCoframeRigidity
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℕ}
  (hph : μ.HasPhases (s : ℤ) (t : ℤ))
include hl hc hph

set_option maxHeartbeats 1600000 in
theorem lambda_point_amp_mixed :
    ∃ (g : ℤ → CohField) (c : AmpCoords μ 2 → CohField),
      (∀ y, y ∉ mixCols μ (s : ℤ) (t : ℤ) → g y = 0) ∧
      (∀ x ∈ mixRows μ, cohH (x - t) + ∑ y ∈ mixCols μ (s : ℤ) (t : ℤ), g y * cohH (x - y) = 0) ∧
      ((t : ℤ) ≠ 0 → g 0 ≠ 0) ∧
      (ampGcm μ 2 c s t).coeff 0 ≠ 0 ∧ (∀ n : ℕ, (n : ℤ) ≤ 2 * μ.period + μ.width →
        PowerSeries.coeff n ((ampPcm μ 2 c s : PowerSeries CohField) *
          (ampGcm μ 2 c s t : PowerSeries CohField)⁻¹) = cohH n) ∧
      (∀ o : OutsideG μ.E μ.width, c (.inr (.inl (⟨1, by omega⟩, .inr o))) =
        g ((μ.period.toNat : ℤ) + o.val)) := by
  classical
  have hlam : ∀ n : ℕ, PowerSeries.coeff n (lambdaK cohH) = cohH n := fun n => coeff_lambdaK cohH n
  have hneg : ∀ m < 0, cohH m = 0 := fun m hm => cohH_neg m hm
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨g, hg0, hrow0, hgnz⟩ := mixed_fixed_solution hl hc hph
  have hCnn : ∀ y ∈ mixCols μ (s : ℤ) (t : ℤ), 0 ≤ y := fun y hy => mixCols_nonneg hl hc hph hy
  have hRnn : ∀ x ∈ mixRows μ, 0 ≤ x := fun x hx => mixRows_nonneg hl hc hph hx
  obtain ⟨Gt, hGtg⟩ : ∃ Gt : ℕ → CohField, ∀ e : ℕ, Gt e = g e := ⟨fun e => g e, fun _ => rfl⟩
  obtain ⟨Gp, hGpdef⟩ : ∃ Gp : PowerSeries CohField, Gp =
      PowerSeries.X ^ t + ∑ e ∈ (mixCols μ (s : ℤ) (t : ℤ)).image Int.toNat,
        PowerSeries.C (Gt e) * PowerSeries.X ^ e := ⟨_, rfl⟩
  have himg : ∀ (F : ℕ → CohField),
      ∑ e ∈ (mixCols μ (s : ℤ) (t : ℤ)).image Int.toNat, F e =
        ∑ y ∈ mixCols μ (s : ℤ) (t : ℤ), F y.toNat := fun F =>
    Finset.sum_image fun y hy y' hy' h => by
      have := hCnn y hy; have := hCnn y' hy'; omega
  have hrow : ∀ x ∈ mixRows μ, PowerSeries.coeff x.toNat (Gp * lambdaK cohH) = 0 := by
    intro x hx
    have hx0 := hRnn x hx
    rw [hGpdef, add_mul, Finset.sum_mul, map_add, map_sum, coeff_X_pow_mul_lambdaK cohH hneg, himg]
    have hc' : ∀ y ∈ mixCols μ (s : ℤ) (t : ℤ), PowerSeries.coeff x.toNat
        (PowerSeries.C (Gt y.toNat) * PowerSeries.X ^ y.toNat * lambdaK cohH) =
          g y * cohH (x - y) :=
      fun y hy => by
        have := hCnn y hy
        rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaK cohH hneg]
        rw [hGtg, Int.toNat_of_nonneg this, Int.toNat_of_nonneg hx0]
    rw [Finset.sum_congr rfl hc', Int.toNat_of_nonneg hx0]
    exact hrow0 x hx
  set Pt : ℕ → CohField := fun e => PowerSeries.coeff e (Gp * lambdaK cohH) with hPtdef
  set Rt : ℕ → CohField := fun m => if m = 1 then -Gt (s + μ.period.toNat) else
    if m = 2 then -Gt (s + 2 * μ.period.toNat) else 0 with hRtdef
  have hR1 : Rt 1 = -Gt (s + μ.period.toNat) := by simp [hRtdef]
  have hR2 : Rt 2 = -Gt (s + 2 * μ.period.toNat) := by simp [hRtdef]
  have hrows : ∀ x ∈ mixRows μ, Pt x.toNat = 0 := hrow
  have hsupp : ∀ y : ℕ, (y : ℤ) ∉ mixCols μ (s : ℤ) (t : ℤ) → Gt y = 0 := fun y hy => by
    rw [hGtg]; exact hg0 y hy
  have hGp : ∀ e : ℕ, PowerSeries.coeff e Gp = (if e = t then 1 else 0) + Gt e := by
    intro e
    rw [hGpdef, coeff_X_pow_add_sum, add_right_inj]
    by_cases he : (e : ℤ) ∈ mixCols μ (s : ℤ) (t : ℤ)
    · rw [ite_eq_left (Finset.mem_image.mpr ⟨_, he, by simp⟩)]
    · rw [hsupp e he, ite_self]
  have hG : ∀ e : ℕ, (e : ℤ) ≤ 2 * μ.period + μ.width →
      (ampGcm μ 2 (ampSpec μ 2 Pt Gt Rt) s t).coeff e = PowerSeries.coeff e Gp := by
    intro e he
    rw [mixed_denom_coeff hl hc hph hph Pt Gt Rt hsupp hR1 hR2 he, hGp]
  have hGc : (ampGcm μ 2 (ampSpec μ 2 Pt Gt Rt) s t).coeff 0 ≠ 0 := by
    rw [hG 0 (by omega), hGp]
    by_cases ht : (t : ℤ) = 0
    · have h0 : (0 : ℤ) ∉ mixCols μ (s : ℤ) (t : ℤ) := by
        intro h
        exact t_notMem_mixCols hl hc hph (by convert h using 1)
      have ht' : 0 = t := by exact_mod_cast ht.symm
      rw [if_pos ht']
      rw [hsupp 0 (by simpa using h0), add_zero]
      exact one_ne_zero
    · have ht' : 0 ≠ t := fun h => ht (by exact_mod_cast h.symm)
      rw [if_neg ht', zero_add, hGtg]
      exact hgnz ht
  have hG0 : PowerSeries.constantCoeff
      (ampGcm μ 2 (ampSpec μ 2 Pt Gt Rt) s t : PowerSeries CohField) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hGc
  have hconv : ∀ e : ℕ, e < (2 * μ.period + μ.width).toNat + 1 →
      PowerSeries.coeff e ((ampPcm μ 2 (ampSpec μ 2 Pt Gt Rt) s : PowerSeries _)) =
        PowerSeries.coeff e
          ((ampGcm μ 2 (ampSpec μ 2 Pt Gt Rt) s t : PowerSeries _) * lambdaK cohH) := by
    intro e he
    have he' : (e : ℤ) ≤ 2 * μ.period + μ.width := by omega
    rw [Polynomial.coeff_coe, mixed_numer_coeff hl hc hph hph Pt Gt Rt hrows he']
    simp only [hPtdef]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Polynomial.coeff_coe, hG p.1 (by omega)]
  refine ⟨g, ampSpec μ 2 Pt Gt Rt, hg0, hrow0, hgnz, hGc, fun n hn => ?_, fun o => ?_⟩
  · rw [coeff_div_of_trunc hG0 hconv (show n < (2 * μ.period + μ.width).toNat + 1 by omega),
      coeff_lambdaK]
  · have hoo : (0 : ℤ) ≤ o.val := by
      have := availableCols_pos' μ o.val o.2; omega
    simp only [ampSpec]
    rw [hGtg]
    congr 1
    have : (2 - 1) * μ.period.toNat + o.val.toNat = ((μ.period.toNat : ℤ) + o.val).toNat := by omega
    omega

end SkewRibbonRecognition
