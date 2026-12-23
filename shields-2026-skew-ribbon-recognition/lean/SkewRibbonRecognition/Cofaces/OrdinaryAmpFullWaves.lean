/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.AmpLambdaPoint2Spec
import SkewRibbonRecognition.Cofaces.AmpCoeffMatchH

/-!
# The physical numerator wave in the amplified chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`:
The exact convolution at the private numerator wave, before division by the own mark.

* `lambda_point_amp2_full_waves`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison
open scoped Matrix

section Ord

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hneg hdetK hl hc hph

set_option maxHeartbeats 800000 in
-- the coefficient bookkeeping over the two blocks is large
theorem lambda_point_amp2_full_waves :
    ∃ (g : ℤ → K) (c : AmpCoords μ 2 → K),
      (∀ y, y ∉ ampCols μ t t → g y = 0) ∧
      (∀ x ∈ ampRows μ s, hk (x - t) + ∑ y ∈ ampCols μ t t, g y * hk (x - y) = 0) ∧
      (t ≠ 0 → g 0 ≠ 0) ∧
      (ampGc μ 2 c s.toNat t.toNat).coeff 0 ≠ 0 ∧ (∀ n : ℕ, (n : ℤ) ≤ 2 * μ.period + μ.width →
        PowerSeries.coeff n ((ampPc μ 2 c s.toNat : PowerSeries K) *
          (ampGc μ 2 c s.toNat t.toNat : PowerSeries K)⁻¹) = hk n) ∧
      (∀ o : OutsideG μ.E μ.width, c (.inr (.inl (⟨1, by omega⟩, .inr o))) =
        g ((μ.period.toNat : ℤ) + o.val)) ∧
      (∀ o : OutsideP μ.E μ.width, c (.inr (.inl (⟨1, by omega⟩, .inl o))) =
        hk (μ.period + o.val - t) +
          ∑ y ∈ ampCols μ t t, g y * hk (μ.period + o.val - y)) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ :=
    ordWordsH hl hc hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hY := mem_betaY_iff_Yw hJ
  have htY : t ∈ betaY μ.E := (hY t).mpr ⟨ht0, by omega, hYt⟩
  obtain ⟨g, hg0, hrow0, hgnz⟩ := fixed_solution_ampH hk hdetK hl hc hph htY
  obtain ⟨hR, hC, hB, hCp⟩ := amp_boundsH hl hc hph (s := s) (t := t)
  have hCnn : ∀ y ∈ ampCols μ t t, 0 ≤ y := fun y hy => by
    rcases Finset.mem_union.mp hy with h | h
    · exact (hC t y h).1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      have := hCp z hz; omega
  have hRnn : ∀ x ∈ ampRows μ s, 0 ≤ x := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact (hR x h).1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      have := hB z hz; omega
  obtain ⟨Gt, hGtg⟩ : ∃ Gt : ℕ → K, ∀ e : ℕ, Gt e = g e := ⟨fun e => g e, fun _ => rfl⟩
  obtain ⟨Gp, hGpdef⟩ : ∃ Gp : PowerSeries K, Gp =
      PowerSeries.X ^ t.toNat + ∑ e ∈ (ampCols μ t t).image Int.toNat,
        PowerSeries.C (Gt e) * PowerSeries.X ^ e := ⟨_, rfl⟩
  have himg : ∀ (F : ℕ → K),
      ∑ e ∈ (ampCols μ t t).image Int.toNat, F e =
        ∑ y ∈ ampCols μ t t, F y.toNat := fun F =>
    Finset.sum_image fun y hy y' hy' h => by
      have := hCnn y hy; have := hCnn y' hy'; omega
  have hrow : ∀ x ∈ ampRows μ s, PowerSeries.coeff x.toNat (Gp * lambdaK hk) = 0 := by
    intro x hx
    have hx0 := hRnn x hx
    rw [hGpdef, add_mul, Finset.sum_mul, map_add, map_sum, coeff_X_pow_mul_lambdaK hk hneg, himg]
    have hc' : ∀ y ∈ ampCols μ t t, PowerSeries.coeff x.toNat
        (PowerSeries.C (Gt y.toNat) * PowerSeries.X ^ y.toNat * lambdaK hk) = g y * hk (x - y) :=
      fun y hy => by
        have := hCnn y hy
        rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaK hk hneg]
        rw [hGtg, Int.toNat_of_nonneg this, Int.toNat_of_nonneg hx0]
    rw [Finset.sum_congr rfl hc', Int.toNat_of_nonneg hx0, htz]
    exact hrow0 x hx
  set Pt : ℕ → K := fun e => PowerSeries.coeff e (Gp * lambdaK hk) with hPtdef
  set Rt : ℕ → K := fun m => if m = 1 then Pt (s.toNat + μ.period.toNat) else
    if m = 2 then Pt (s.toNat + 2 * μ.period.toNat) else 0 with hRtdef
  have hR1 : Rt 1 = Pt (s.toNat + μ.period.toNat) := by simp [hRtdef]
  have hR2 : Rt 2 = Pt (s.toNat + 2 * μ.period.toNat) := by simp [hRtdef]
  have hrows : ∀ x ∈ ampRows μ s, Pt x.toNat = 0 := hrow
  have hsupp : ∀ y : ℕ, (y : ℤ) ∉ ampCols μ t t → Gt y = 0 := fun y hy => by
    rw [hGtg]; exact hg0 y hy
  have hGp : ∀ e : ℕ, PowerSeries.coeff e Gp = (if e = t.toNat then 1 else 0) + Gt e := by
    intro e
    rw [hGpdef, coeff_X_pow_add_sum, add_right_inj]
    by_cases he : (e : ℤ) ∈ ampCols μ t t
    · rw [ite_eq_left (Finset.mem_image.mpr ⟨_, he, by simp⟩)]
    · rw [hsupp e he, ite_self]
  have hG : ∀ e : ℕ, (e : ℤ) ≤ 2 * μ.period + μ.width →
      (ampGc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat t.toNat).coeff e = PowerSeries.coeff e Gp := by
    intro e he
    rw [amp_denom_coeffH hl hc hph Pt Gt Rt hsupp he, hGp]
  have hGc : (ampGc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat t.toNat).coeff 0 ≠ 0 := by
    rw [hG 0 (by omega), hGp]
    by_cases ht : t = 0
    · have h0 : (0 : ℤ) ∉ ampCols μ t t := by
        simp only [ampCols, fixedColsA, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
          privY, Finset.mem_filter, not_or]
        refine ⟨⟨fun h => h.1 (by omega), ?_⟩, ?_⟩
        · rintro ⟨z, hz, hzn⟩; have := hz.2; omega
        · rintro ⟨z, hz, hzn⟩; have := hCp z hz; omega
      rw [ite_eq_left (by omega)]
      rw [hsupp 0 (by simpa using h0), add_zero]
      exact one_ne_zero
    · rw [ite_eq_right (by omega), zero_add, hGtg]
      exact hgnz ht
  have hG0 : PowerSeries.constantCoeff
      (ampGc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat t.toNat : PowerSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hGc
  have hconv : ∀ e : ℕ, e < (2 * μ.period + μ.width).toNat + 1 →
      PowerSeries.coeff e ((ampPc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat : PowerSeries _)) =
        PowerSeries.coeff e
          ((ampGc μ 2 (ampSpec μ 2 Pt Gt Rt) s.toNat t.toNat : PowerSeries _) * lambdaK hk) := by
    intro e he
    have he' : (e : ℤ) ≤ 2 * μ.period + μ.width := by omega
    rw [Polynomial.coeff_coe, amp_numer_coeffH hl hc hph Pt Gt Rt hrows hR1
      hR2 he']
    simp only [hPtdef]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Polynomial.coeff_coe, hG p.1 (by omega)]
  refine ⟨g, ampSpec μ 2 Pt Gt Rt, hg0, hrow0, hgnz, hGc, fun n hn => ?_, (fun o => ?_), fun o => ?_⟩
  · rw [coeff_div_of_trunc hG0 hconv (show n < (2 * μ.period + μ.width).toNat + 1 by omega),
      coeff_lambdaK]
  · have hoo : (0 : ℤ) ≤ o.val := by
      have := availableCols_pos' μ o.val o.2; omega
    simp only [ampSpec]
    rw [hGtg]
    congr 1
    have : (2 - 1) * μ.period.toNat + o.val.toNat = ((μ.period.toNat : ℤ) + o.val).toNat := by omega
    omega
  · have ho0 : 0 ≤ o.val := by have := availableRows_pos' μ o.val o.2; omega
    let x : ℤ := μ.period + o.val
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hix : (2 - 1) * μ.period.toNat + o.val.toNat = x.toNat := by dsimp [x]; omega
    change Pt ((2 - 1) * μ.period.toNat + o.val.toNat) = _
    rw [hix]
    change PowerSeries.coeff x.toNat (Gp * lambdaK hk) = _
    rw [hGpdef, add_mul, Finset.sum_mul, map_add, map_sum,
      coeff_X_pow_mul_lambdaK hk hneg, himg, Int.toNat_of_nonneg hx, htz]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaK hk hneg, hGtg,
      Int.toNat_of_nonneg (hCnn y hy), Int.toNat_of_nonneg hx]

end Ord

end SkewRibbonRecognition
