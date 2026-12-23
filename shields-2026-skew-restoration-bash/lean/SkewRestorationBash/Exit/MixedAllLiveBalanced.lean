/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveDecomp
import SkewRestorationBash.Exit.MixedAllLiveExclusion
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.LiveSiteExitUnconditional
import SkewRestorationBash.Exit.ConnectionBias

/-!
# The balanced private stationarity of the all-live mate from the band decomposition

With the band decomposition of the all-live mate (`MixedAllLiveDecomposition`) the first-row
connection difference at every interior stride is the first row of `Z - Z'`
(`connection_stride_of_bands`), which is the cap log-gradient (`mixed_all_live_gradient_link`), so the
exclusion of a change at its greatest index follows from the product birth of a changing prime at
positive offsets and the unit exclusion `MixedAllLiveUnitExcluded` at offset `0`
(`mixed_all_live_exclusion`; the two caps of the mate have the different ranks `r` and `r + 1`, so
no equal-rank argument is available), and the ordinary private stationarity from the marked bands
gives the mixed one.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The balanced branch of the private stationarity on the all-live shape, from the band
decomposition.** -/
theorem mixedAllLiveBalanced_of_decomposition (hD : MixedAllLiveDecomposition)
    (hunit : MixedAllLiveUnitExcluded) :
    MixedShapeBalanced MixedAllLiveShape := by
  classical
  intro F H χ hχ hH hs hI hmix hshape turn s t X Y live _ _
  obtain ⟨hc, hM3, hAL⟩ := hshape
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
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨Z, Z', A, A', U, X', hU, hA, hA', h0f, h0t, hband, hup⟩ :=
    hD hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hM3
  have hExcl := mixed_all_live_exclusion hunit hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hM3
    hU hA h0f hband hup
  have hord := ordinary_private_stationary_of_marked_bands_gradient hωn hp hph hχ.1.1 hI hM hH
    hEq₀ hNF hNH Z Z' U X' (fun _ => (1 : CohField))
    (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) (fun q => rfl) hband hup hExcl
  exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn

end SkewRestorationBash
