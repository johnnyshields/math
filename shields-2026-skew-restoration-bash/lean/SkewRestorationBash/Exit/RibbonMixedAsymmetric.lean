/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedCase
import SkewRestorationBash.MixedCalibratedHeadReads
import SkewRestorationBash.MixedCalibratedPrivate

/-!
# Stationary private windows from an asymmetric returned case-(d) read

When the returned directed marked windows of the mate have unequal live bits at two seats
reflected through the grid, the two actual native reads at one stride are distinct observed
options.  The distinct options give a nonzero driver contrast, and the original grid then
makes every private window repeat the first one.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The asymmetric branch of the mixed private stationarity.  The returned marked windows
and one pair of seats with unequal live bits give `MixedPrivateStationary` on the mate itself,
with no further private input.  The phases \((s_0, t_0)\) of the source mark and the phases
\((s, t)\) of the returned marked frame are independent: the source phases are used only to
read the source private words, and the returned phases only in the head options. -/
theorem mixed_d_private_stationary_of_asymmetric_return
    {ω : MarkedInner} {D H : Diagram} {s₀ t₀ s t : ℤ} {n v : ℕ} {X Y : Finset ℤ}
    {live : ℤ → Bool}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s₀ t₀)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hSize : n + 1 = span D * ω.period.toNat + ω.width)
    (hv : 0 < v) (hvM : v < span D)
    (hH₀ : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH₁ : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ (ω.width : ℤ))
    (hMark : MixedMarkedFlagProfile X Y ω.width) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hMarks : MixedDMarkedReturn H ω.period.toNat ω.width (span D) s t X Y live)
    (hAs : live (v : ℤ) ≠ live ((span D - v : ℕ) : ℤ)) :
    MixedPrivateStationary H ω.period.toNat ω.width (span D) := by
  have hF := hω.1.isConnectedSkew_compose hD
  have hw : 0 < ω.width := by
    have h : (1 : ℤ) ≤ (ω.width : ℤ) := hω.width_pos
    omega
  have hpw : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have := hω.1.period_toNat_cast
    change (ω.width : ℤ) < ω.period at h
    omega
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hspan hpw cF cFr
  obtain ⟨α, β, hne, hα, hβ⟩ := mixed_d_asymmetric_options_of_marked_return hH hH₀ hH₁
    hSize hw hpw hv hvM cH cHr ht hts hs hsFresh htMem hMark hMarks hAs
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hc := mixed_driver_contrast_of_observed_corners _ hinj ⟨H, hH₀⟩
    ⟨rotate H, hH₁⟩ hα hβ hne
  exact mixed_asymmetric_private_stationary_of_original hω hp hph hD hI hH hwhole
    hSize hv hvM hH₀ hH₁ hc

end SkewRestorationBash
