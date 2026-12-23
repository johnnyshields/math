/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPrivateBridge
import SkewRestorationBash.Exit.RibbonMixedShapeExit

/-!
# The balanced private stationarity on a chart shape, from the private exclusion

The derivation of `mixedBalancedStationaryCovered_of_excluded` does not use the covered shape except
to pass it to the exclusion: for any predicate `P` on charts, the exclusion of the private gradient
on the `P`-charts (`MixedShapeExcluded P`) gives the balanced branch of the private stationarity on
them (`mixedShapeBalanced_of_excluded`).  On the live shape the exclusion is the statement
`MixedLiveExcluded`, and `mixedLiveBalanced_of_excluded` follows.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The exclusion of the private gradient on the charts of a shape. -/
def MixedShapeExcluded (P : Chart → Prop) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    P χ →
    ∀ {N : ℕ} (hH : IsConnectedSkew H) (hNH : span H = N + 1),
      BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH)

set_option maxHeartbeats 1600000 in
-- The chart-level facts feeding the ordinary private stationarity are rederived in one proof.
/-- **The balanced branch of the private stationarity on a chart shape, from the exclusion.** -/
theorem mixedShapeBalanced_of_excluded {P : Chart → Prop} (hex : MixedShapeExcluded P) :
    MixedShapeBalanced P := by
  classical
  intro F H χ hχ hH hs hI hmix hshape turn s t X Y live _ _
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  obtain ⟨s₀, t₀, hph⟩ := hωn.exists_phases
  have hp : 2 ≤ χ.ω.period := by
    have hpCast := hχ.1.2.2.2.period_toNat_cast
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw, hwp, hFspan, hHspan, -⟩ := ordinary_one_tail_original_grid hχ hmix.1 hI hH hs
  have hord := ordinary_private_stationary_of_bias hωn hp hph hχ.1.1 hI hM hH hEq₀ hNF hNH
    (privateAvgGradient χ H hH hNH)
    (fun q hq => by
      simp only [privateAvgGradient]
      ring)
    (hex F H χ hχ hH hs hI hmix hshape hH hNH)
  exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn

/-- The exclusion of the private gradient on the live shapes. -/
def MixedLiveExcluded : Prop := MixedShapeExcluded MixedLiveShape

/-- **The balanced private stationarity on the live shapes, from the private exclusion.** -/
theorem mixedLiveBalanced_of_excluded (hex : MixedLiveExcluded) : MixedLiveBalanced :=
  mixedShapeBalanced_of_excluded hex

end SkewRestorationBash
