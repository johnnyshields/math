-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedColumn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedColumn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedColumn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepLowBlockGJ
import SkewRibbonRecognition.Cofaces.ToepMixedBridge
import SkewRibbonRecognition.Cofaces.ToepMixedChartAmp
import SkewRibbonRecognition.Cofaces.ToepLamKernel

/-!
# The proper column of `Z` at an outside denominator input, and the point's constant block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`:

* `Z_properCol_wave`: an outside denominator input `g_k` of `J` with `g_k < r` gives a proper
  column of `Z` at `r + g_k`.
* `pointAlphabetW_constBlock_det_ne_zero`: at an amplified point whose alphabet agrees with `hΛ`
  through `2r + v`, the constant block of the point alphabet on the native lists is nonsingular.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

section Col

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem Z_properCol_wave {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩)
    (gk : OutsideG ω.E ω.width) (hgk : (gk.val : ℤ) < ω.period) :
    ∃ jk : Fin n, properCols P jk = (ω.period.toNat : ℤ) + gk.val := by
  obtain ⟨hr1, hsp⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hJ : IsConnectedSkew ω.E := hl.1.1
  have hrz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hmem, hY⟩ := Finset.mem_filter.mp gk.property
  obtain ⟨hv, hN⟩ := Finset.mem_Ioo.mp hmem
  have hYw := ((mem_betaY_iff_Yw hJ _).mp hY).2.2
  have hcm : gk.val ∈ ordCm ω := mem_ordCm.mpr ⟨⟨hv, hgk⟩, hYw⟩
  have hmc : (ω.period : ℤ) + gk.val ∈ mixCols ω s t := by
    rw [mem_mixCols hl hc hph]
    exact Or.inr (Or.inl (Or.inl (by rw [add_sub_cancel_left]; exact hcm)))
  have hZY : (ω.period : ℤ) + gk.val ∈ betaY (twoCopy ω) := by
    rw [betaY_twoCopy_d_eq hl hc hph]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hmc⟩)
  obtain ⟨i, hi⟩ := (mem_betaY_profile hP _).mp hZY
  rcases Fin.eq_castSucc_or_eq_last i with ⟨jk, rfl⟩ | rfl
  · exact ⟨jk, by rw [hrz]; exact hi⟩
  · rw [Profile.zeta_last] at hi; omega

end Col

section Const

variable {L : LandingData} {s t : ℕ}

attribute [local instance] Classical.propDecidable

theorem pointAlphabetW_constBlock_det_ne_zero (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM2 : 2 ≤ L.M)
    {K : Type*} [Field K] (c0 : AmpCoords L.μ 2 → FractionRing Lambda)
    (hlet : ∀ m : ℕ, (m : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff m ((ampPcm L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGcm L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ m) :
    (Matrix.of fun b c => pointAlphabetW L (ampEmbed L hM2 c0) s t
      (listOf (landingRows L) (landingRows L).card b -
        listOf (landingColsMix L s t) (landingRows L).card c)).det ≠ 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hsp⟩ := period_span hl
  obtain ⟨hρi, hκi, hρ, hκ⟩ := LamPort.landing_listing_facts hc hph
  simp only [Int.toNat_natCast] at hρi hκi hρ hκ
  have hag : ∀ m, m ≤ 2 * L.μ.period + L.μ.width →
      pointAlphabetW L (ampEmbed L hM2 c0) s t m = hΛ m := by
    intro m hm
    rw [pointAlphabetW_ampEmbed_mixed hc hM2]
    by_cases hm0 : m < 0
    · rw [if_pos hm0, hΛ_of_neg hm0]
    · rw [if_neg hm0]
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm0)
      simpa using hlet m' hm
  have hnd := LamPort.native_det_coh_ne_zero hl hc hph
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) hρi hκi hρ hκ
  have hm : (Matrix.of fun b c => pointAlphabetW L (ampEmbed L hM2 c0) s t
      (listOf (landingRows L) (landingRows L).card b -
        listOf (landingColsMix L s t) (landingRows L).card c)) =
      jtG hΛ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) := by
    ext b c
    simp only [Matrix.of_apply, jtG]
    apply hag
    have h1 := Finset.mem_filter.mp ((hρ _).mpr ⟨b, rfl⟩)
    have h2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase ((hκ _).mpr ⟨c, rfl⟩))
    have h3 := ((mem_betaY_iff_Yw hJ _).mp h2.1).1
    have h4 := h1.2
    omega
  rw [hm]; exact hnd

end Const

end SkewRibbonRecognition
