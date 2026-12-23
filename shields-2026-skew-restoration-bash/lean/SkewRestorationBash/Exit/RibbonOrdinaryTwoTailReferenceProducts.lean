/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailPhysicalReference
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapWords

/-!
# Reference products of the original pair, two tails, nonspanning zero board

TODO-COPIED from `ordinary_one_tail_original_reference_products`.  The vanishing of the two
quadratic coefficient of the mate comes from `ordinary_two_tail_pinch_of_cellSchur_eq` instead of the
vanishing source slope of one tail.  Sector: native zero board nonspanning.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

section Physical

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Kphys" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Kphys
local notation "Mat" => Matrix Seat Seat Kphys

private theorem tt_reference_raw_nonzero (hw : 0 < w) (α : Low) :
    ordinaryBalancedRaw w α ≠ 0 := by
  intro h
  apply X_sub_C_ne_zero α
  apply marked_cap_raw_eval_injective hw
  rw [map_sub, map_zero,
    show markedCapRawEval w X = physicalCoframeLetters w from Polynomial.aeval_X _,
    show markedCapRawEval w (C α) = algebraMap Low Kphys α from
      Polynomial.aeval_C (physicalCoframeLetters w) α]
  exact h


set_option maxHeartbeats 800000 in
/-- The same original paired affine identity gives both cap products and
both inclusive vanishing quadratic coefficients at the actual selected raw. -/
theorem two_tail_original_reference_products {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {s t : ℤ}
    (hph : χ.ω.IsPhases s t) (hshort : s < χ.ω.widthZ) (htpos : 0 < t)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (α : markedCapLowerField χ.ω.width) :
    let w := χ.ω.width
    let g (D : Diagram) := (directedMarkedCap D w : PS)
    let R (D : Diagram) := ordinaryMappedCapCenter D w α
    let d (D : Diagram) := ordinaryMappedCapSlope D w
    ordinaryBalancedRaw w α ≠ 0 ∧
    BalancedCapBandEq w (g H * g (rotate H)) (g F * g (rotate F)) ∧
    BalancedCapBandEq w (R H * R (rotate H)) (R F * R (rotate F)) ∧
    (∀ k ≤ w, PowerSeries.coeff k (d H * d (rotate H)) = 0) := by
  intro w g R d
  obtain ⟨hM, hw, hp, hFspan, hHspan, gf, gfr, gh, ghr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hwhole
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hspanF : w < span F := by
    have h := Nat.mul_pos (show 0 < span χ.D by omega)
      (show 0 < χ.ω.period.toNat by omega)
    change χ.ω.width < span F
    omega
  have hspanH : w < span H := by rw [← span_eq_of_cellSchur_eq hF hH hwhole]; exact hspanF
  have hpin (D : Diagram) (hD : IsConnectedSkew D) (hDw : w < span D)
      (c : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat w) : hwd D w = 1 := by
    apply (physical_square_cut_after_iff_word_height hD hDw).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using c.2 0 (show 0 < span χ.D by omega)
  have f := hpin F hF hspanF gf
  have fr := hpin (rotate F) (isConnectedSkew_rotate hF) (by rwa [span_rotate]) gfr
  have h := hpin H hH hspanH gh
  have hr := hpin (rotate H) (isConnectedSkew_rotate hH) (by rwa [span_rotate]) ghr
  have ha := ordinary_asymmetric_actual_centered_product hF hH hwhole hw hspanF f fr h hr α
  obtain ⟨h₀, _⟩ := ordinary_affine_product_linear_parts ha
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hper : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨v, hv⟩ := hχ.2.1
  have hwhole0 : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rwa [hv, cellSchur_translate] at hwhole
  have hpinch := ordinary_two_tail_pinch_of_cellSchur_eq hω hHH hper hph hshort htpos hχ.1.1 hH
    hwhole0 hnon α
  have hq : ∀ k ≤ w, (directedMarkedCapSlope H w * directedMarkedCapSlope (rotate H) w).coeff k = 0 :=
    fun k hk => (hpinch k hk).2
  refine ⟨tt_reference_raw_nonzero hw α, ?_, ?_, mapped_ordinary_pinch_quad_zero hq⟩
  · intro k hk
    exact (ordinary_balanced_cap_product_of_original hF hH hwhole hspanF f fr h hr k hk).symm
  · intro k hk
    change PowerSeries.coeff k (ordinaryMappedCapCenter H w α *
      ordinaryMappedCapCenter (rotate H) w α) =
      PowerSeries.coeff k (ordinaryMappedCapCenter F w α *
        ordinaryMappedCapCenter (rotate F) w α)
    simp only [ordinaryMappedCapCenter, ← Polynomial.coe_mul, ← Polynomial.map_mul,
      Polynomial.coeff_coe, Polynomial.coeff_map]
    exact congrArg (algebraMap (markedCapLowerField w) Kphys) (by
      simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using (h₀ k hk).symm)


end Physical

end SkewRestorationBash
