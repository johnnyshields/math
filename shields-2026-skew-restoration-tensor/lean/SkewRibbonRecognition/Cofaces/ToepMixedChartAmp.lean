-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedChartAmp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedChartAmp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedChartAmp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedBridge
import SkewRibbonRecognition.Cofaces.ChartLocalizationW
import SkewRibbonRecognition.Cofaces.ToepMixedHyps

/-!
# The full mixed chart at an embedded amplified point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`: at the landing point of a
horizon-two amplified point, the full numerator and denominator of the mixed chart (with the outside
waves) are the horizon-two `ampPcm`, `ampGcm`.

* `chartP_ampEmbed_mixed`, `chartG_ampEmbed_mixed`.
* `pointAlphabetW_ampEmbed_mixed`: the full alphabet is the amplified quotient.
* `coeff_one_waveTail`: the wave tail at order one is the depth-`M-1` wave coordinate.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

section Chart

variable {K : Type*} [Field K]

theorem chartP_ampEmbed_mixed (hc : L.μ.case = .d) (hM : 2 ≤ L.M) (c0 : AmpCoords L.μ 2 → K)
    (s : ℕ) : chartP L (ampEmbed L hM c0) s = ampPcm L.μ 2 c0 s := by
  classical
  have h := ampPcm_sub_chartBaseP (L := L) (K := K) hc hM c0 s
  have hw : chartWavesP L (ampEmbed L hM c0) =
      ∑ a : Fin 2, ∑ o : OutsideP L.μ.E L.μ.width, if 1 ≤ a.val then
        C (c0 (.inr (.inl (a, Sum.inl o)))) * X ^ ((2 - a.val) * L.μ.period.toNat + o.val.toNat)
      else 0 := by
    unfold chartWavesP
    exact waves_ampEmbed (ι := OutsideP L.μ.E L.μ.width) hM L.μ.period.toNat
      (fun o => (outsidePosP L.μ.E L.μ.width o).toNat)
      (fun a o => ampEmbed L hM c0 (.inr (.inl (a, .inl o))))
      (fun a o => c0 (.inr (.inl (a, .inl o)))) (fun a o => rfl)
  rw [chartP_eq_base_add, hw]
  linear_combination -h

theorem chartG_ampEmbed_mixed (hc : L.μ.case = .d) (hM : 2 ≤ L.M) (c0 : AmpCoords L.μ 2 → K)
    (s t : ℕ) : chartG L (ampEmbed L hM c0) s t = ampGcm L.μ 2 c0 s t := by
  classical
  have h := ampGcm_sub_chartBaseG (L := L) (K := K) hc hM c0 s t
  have hw : chartWavesG L (ampEmbed L hM c0) =
      ∑ a : Fin 2, ∑ o : OutsideG L.μ.E L.μ.width, if 1 ≤ a.val then
        C (c0 (.inr (.inl (a, Sum.inr o)))) * X ^ ((2 - a.val) * L.μ.period.toNat + o.val.toNat)
      else 0 := by
    unfold chartWavesG
    exact waves_ampEmbed (ι := OutsideG L.μ.E L.μ.width) hM L.μ.period.toNat
      (fun o => (outsidePosG L.μ.E L.μ.width o).toNat)
      (fun a o => ampEmbed L hM c0 (.inr (.inl (a, .inr o))))
      (fun a o => c0 (.inr (.inl (a, .inr o)))) (fun a o => rfl)
  rw [chartG_eq_base_add, hw]
  linear_combination -h

end Chart

theorem pointAlphabetW_ampEmbed_mixed {K : Type*} [Field K] (hc : L.μ.case = .d) (hM : 2 ≤ L.M)
    (c0 : AmpCoords L.μ 2 → K) (s t : ℕ) (m : ℤ) :
    pointAlphabetW L (ampEmbed L hM c0) s t m =
      if m < 0 then 0 else
        PowerSeries.coeff m.toNat ((ampPcm L.μ 2 c0 s : PowerSeries K) *
          (ampGcm L.μ 2 c0 s t : PowerSeries K)⁻¹) := by
  unfold pointAlphabetW
  rw [chartP_ampEmbed_mixed hc hM, chartG_ampEmbed_mixed hc hM]

theorem coeff_one_waveTail (hM : 2 ≤ L.M)
    (j : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    PowerSeries.coeff 1 (waveTail L j) = landingX L (.inr (.inl (⟨L.M - 1, by omega⟩, j))) := by
  classical
  unfold waveTail
  rw [map_sum, Finset.sum_eq_single (⟨L.M - 1, by omega⟩ : Fin L.M)]
  · have h1 : 1 ≤ L.M - 1 := by omega
    simp only [Fin.val_mk]
    rw [if_pos h1, PowerSeries.coeff_C_mul_X_pow, if_pos (by omega)]
  · intro a _ ha
    by_cases h1 : 1 ≤ a.val
    · rw [if_pos h1, PowerSeries.coeff_C_mul_X_pow, if_neg]
      intro h
      apply ha; apply Fin.ext; simp only [Fin.val_mk]; have := a.2; omega
    · rw [if_neg h1, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end SkewRibbonRecognition
