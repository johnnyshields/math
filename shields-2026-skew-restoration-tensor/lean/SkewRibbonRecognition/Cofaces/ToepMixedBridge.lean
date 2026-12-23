-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedLam
import SkewRibbonRecognition.Cofaces.ChartAmpEmbed
import SkewRibbonRecognition.Cofaces.LandingBasePoint
import SkewRibbonRecognition.Cofaces.MixedF1Eval

/-!
# The wave-free mixed alphabet at an amplified point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`: the horizon-two mixed
numerator and denominator `ampPcm`, `ampGcm` differ from the wave-free chart at the embedded point
only by the outside waves, whose lowest exponent is `r + v + 1`.  The quotients therefore agree in
every coefficient up to `N_J = r + v`.

* `chartBase_quot_ampEmbed_mixed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

section Wave

variable {K : Type*} [Field K]

theorem wave_sum_dvd (hM : 2 ≤ L.M) {ι : Type} [Fintype ι] (N : ℕ) (w : ι → ℕ)
    (hw : ∀ o, L.μ.width + 1 ≤ w o) (hN : N = L.μ.period.toNat + L.μ.width)
    (cw : Fin 2 → ι → K) :
    ∃ a : K[X], (∑ a : Fin 2, ∑ o : ι, if 1 ≤ a.val then
        C (cw a o) * X ^ ((2 - a.val) * L.μ.period.toNat + w o) else 0 : K[X]) = X ^ (N + 1) * a := by
  refine ⟨∑ a : Fin 2, ∑ o : ι, if 1 ≤ a.val then
      C (cw a o) * X ^ ((2 - a.val) * L.μ.period.toNat + w o - (N + 1)) else 0, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h1 : 1 ≤ a.val
  · rw [if_pos h1, if_pos h1]
    have ha : a.val = 1 := by have := a.isLt; omega
    have : N + 1 ≤ (2 - a.val) * L.μ.period.toNat + w o := by
      have := hw o; rw [ha]; omega
    rw [← mul_assoc, mul_comm (X ^ (N + 1)) (C _), mul_assoc, ← pow_add]
    congr 2; omega
  · rw [if_neg h1, if_neg h1, mul_zero]

/-- The embedded wave-free numerator and denominator are the horizon-two ones up to the outside
waves. -/
theorem ampPcm_sub_chartBaseP (hc : L.μ.case = .d) (hM : 2 ≤ L.M) (c0 : AmpCoords L.μ 2 → K)
    (s : ℕ) :
    ampPcm L.μ 2 c0 s - chartBaseP L (ampEmbed L hM c0) s =
      ∑ a : Fin 2, ∑ o : OutsideP L.μ.E L.μ.width, if 1 ≤ a.val then
        C (c0 (.inr (.inl (a, Sum.inl o)))) * X ^ ((2 - a.val) * L.μ.period.toNat + o.val.toNat)
      else 0 := by
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  unfold ampPcm ampPc chartBaseP
  rw [if_pos hmix]
  have e : ampLowP L.μ = lowPPositions L := rfl
  simp only [ampEmbed, landingPC, add_zero, e]
  abel

theorem ampGcm_sub_chartBaseG (hc : L.μ.case = .d) (hM : 2 ≤ L.M) (c0 : AmpCoords L.μ 2 → K)
    (s t : ℕ) :
    ampGcm L.μ 2 c0 s t - chartBaseG L (ampEmbed L hM c0) s t =
      ∑ a : Fin 2, ∑ o : OutsideG L.μ.E L.μ.width, if 1 ≤ a.val then
        C (c0 (.inr (.inl (a, Sum.inr o)))) * X ^ ((2 - a.val) * L.μ.period.toNat + o.val.toNat)
      else 0 := by
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  unfold ampGcm ampGc chartBaseG
  rw [if_pos hmix, returnedShift_ampEmbed hM]
  have e : ampLowG L.μ t = lowGPositions L t := rfl
  simp only [ampEmbed, landingGC, e]
  abel

theorem quot_eq_of_wave_dvd {N : ℕ} (p0 g0 p1 g1 a b : PowerSeries K)
    (hp : p1 = p0 + PowerSeries.X ^ (N + 1) * a) (hg : g1 = g0 + PowerSeries.X ^ (N + 1) * b)
    (h1 : PowerSeries.constantCoeff g1 ≠ 0) (n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (p1 * g1⁻¹) = PowerSeries.coeff n (p0 * g0⁻¹) := by
  have hX : PowerSeries.constantCoeff (PowerSeries.X ^ (N + 1) * b) = 0 := by
    simp [map_mul, map_pow]
  have h0 : PowerSeries.constantCoeff g0 ≠ 0 := by
    have := h1; rw [hg, map_add, hX, add_zero] at this; exact this
  have key : p1 * g1⁻¹ = p0 * g0⁻¹ + PowerSeries.X ^ (N + 1) * ((a * g0 - p0 * b) * (g1⁻¹ * g0⁻¹)) := by
    have e0 : g0 * g0⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h0
    have e1 : g1 * g1⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h1
    subst hp
    rw [hg] at e1 ⊢
    linear_combination (-((p0 + PowerSeries.X ^ (N + 1) * a) * (g0 + PowerSeries.X ^ (N + 1) * b)⁻¹)) * e0 + (p0 * g0⁻¹) * e1
  rw [key, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]

end Wave

/-- **The wave-free alphabet at an embedded amplified point agrees with the amplified quotient
up to `N_J`.** -/
theorem chartBase_quot_ampEmbed_mixed {K : Type*} [Field K] (hc : L.μ.case = .d) (hM : 2 ≤ L.M)
    (c0 : AmpCoords L.μ 2 → K) (s t : ℕ) (hG0 : (ampGcm L.μ 2 c0 s t).coeff 0 ≠ 0) (n : ℕ)
    (hn : (n : ℤ) ≤ span L.μ.E) :
    PowerSeries.coeff n ((chartBaseP L (ampEmbed L hM c0) s : PowerSeries K) *
        (chartBaseG L (ampEmbed L hM c0) s t : PowerSeries K)⁻¹) =
      PowerSeries.coeff n ((ampPcm L.μ 2 c0 s : PowerSeries K) *
        (ampGcm L.μ 2 c0 s t : PowerSeries K)⁻¹) := by
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpos : ∀ (x : ℤ), x ∈ Finset.Ioo (L.μ.width : ℤ) (span L.μ.E : ℤ) →
      L.μ.width + 1 ≤ x.toNat := fun x hx => by
    have := Finset.mem_Ioo.mp hx; omega
  obtain ⟨a, ha⟩ := wave_sum_dvd (L := L) (K := K) hM (ι := OutsideP L.μ.E L.μ.width)
    (L.μ.period.toNat + L.μ.width) (fun o => o.val.toNat)
    (fun o => hpos _ (Finset.mem_filter.mp o.property).1) rfl
    (fun a o => c0 (.inr (.inl (a, Sum.inl o))))
  obtain ⟨b, hb⟩ := wave_sum_dvd (L := L) (K := K) hM (ι := OutsideG L.μ.E L.μ.width)
    (L.μ.period.toNat + L.μ.width) (fun o => o.val.toNat)
    (fun o => hpos _ (Finset.mem_filter.mp o.property).1) rfl
    (fun a o => c0 (.inr (.inl (a, Sum.inr o))))
  have hP := ampPcm_sub_chartBaseP hc hM c0 s
  have hG := ampGcm_sub_chartBaseG hc hM c0 s t
  rw [ha] at hP
  rw [hb] at hG
  have hP' : ampPcm L.μ 2 c0 s = chartBaseP L (ampEmbed L hM c0) s +
      X ^ (L.μ.period.toNat + L.μ.width + 1) * a := by rw [← hP]; ring
  have hG' : ampGcm L.μ 2 c0 s t = chartBaseG L (ampEmbed L hM c0) s t +
      X ^ (L.μ.period.toNat + L.μ.width + 1) * b := by rw [← hG]; ring
  have hN : n ≤ L.μ.period.toNat + L.μ.width := by omega
  symm
  refine quot_eq_of_wave_dvd _ _ _ _ (a : PowerSeries K) (b : PowerSeries K) ?_ ?_ ?_ n hN
  · rw [hP']; push_cast; rfl
  · rw [hG']; push_cast; rfl
  · rw [PowerSeries.coeff_zero_eq_constantCoeff.symm]
    simpa using hG0

end SkewRibbonRecognition
