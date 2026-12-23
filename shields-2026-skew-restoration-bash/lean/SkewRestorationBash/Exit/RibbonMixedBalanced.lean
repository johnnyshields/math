/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedAsymmetricGate
import SkewRestorationBash.OrdinaryBalancedPrivateSource
import SkewRestorationBash.MixedCalibratedPrivate

/-!
# The balanced branch of the mixed private return

The mixed exit reduces to the marked return alone together with the balanced branch of
the private stationarity.  The two balanced trace identities of the original hold for a mixed
source as well, since the private windows of the source repeat in every case.  What remains
in the balanced branch is the vanishing of the bias at positive offsets, the strictly upper
increments it gives, the diagonal increments, and the detached units.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- Both balanced private trace identities hold at the original reading of a mixed mate. -/
theorem mixed_balanced_private_traces {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {N : ℕ} (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) :
    let w := χ.ω.width
    let p := χ.ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let A := fun j => noTailWindow (h false) (w + 1 + j * p) (p - w - 1)
    let c := fun u q => noTailConnection (h false) (u * p) q 0 -
      noTailConnection (h true) (u * p) q 0
    BalancedPrivateTraces A c (span χ.D) w := by
  have hpCast := hχ.1.2.2.2.period_toNat_cast
  have hp : 2 ≤ χ.ω.period := by
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s₀, t₀, hph⟩ := hωL.exists_phases
  have hF : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v', hv'⟩ := hχ.2.1
    have hw := hwhole
    rw [hv', cellSchur_translate] at hw
    exact hw
  exact ordinary_balanced_private_traces_of_compiler hωL hp hph hχ.1.1 hI
    (two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1) hH hF hNF hNH

/-- When the paired bias of the two readings vanishes at every positive offset, no strictly
upper private increment survives between consecutive grid windows.  The bias is the sum, over
the two reflected strides, of the difference of the original connection scalars; it is the
mixed cap logarithmic gradient, and it is zero exactly when the two calibrated cap determinants
agree in the positive raws.  Vanishing is a case of the balanced branch, not a consequence of it:
a nonzero bias is the other case. -/
theorem mixed_balanced_upper_increments_of_zero_bias {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {N : ℕ} (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) :
    let w := χ.ω.width
    let p := χ.ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let A := fun j => noTailWindow (h false) (w + 1 + j * p) (p - w - 1)
    let c := fun u q => noTailConnection (h false) (u * p) q 0 -
      noTailConnection (h true) (u * p) q 0
    (∀ q, 0 < q → c 1 q + c (span χ.D - 1) q = 0) →
      ∀ j, j + 1 < span χ.D → ∀ i k : Fin (p - w - 1), i < k → (A (j + 1) - A j) i k = 0 := by
  intro w p h A c hB
  exact mixed_balanced_no_positive_change_of_zero_positive_bias
    (two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1) A c
    (mixed_balanced_private_traces hχ hI hmix hH hwhole hNF hNH) hB

/-- The balanced branch of the private stationarity: the returned marked windows have the same
live bit at every reflected pair of seats. -/
def MixedBalancedStationaryGate : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    ∀ (turn : Bool) (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D) s t X Y live →
      (∀ v : ℕ, 0 < v → v < span χ.D → live (v : ℤ) = live ((span χ.D - v : ℕ) : ℤ)) →
      MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
        (span χ.D)

/-- The mixed chart exit from the marked return and the balanced branch alone: the asymmetric
branch of the private stationarity is proved. -/
theorem ribbon_mixed_exit_of_marked_return (hM : MixedMarkedReturnGate)
    (hB : MixedBalancedStationaryGate) : RibbonMixedChartExit := by
  intro F H χ hχ hH hs hI hmix
  obtain ⟨turn, s, t, X, Y, live, ht, hts, hsw, hMark, hsY, htY, hMarks⟩ :=
    hM F H χ hχ hH hs hI hmix
  refine ribbon_mixed_chart_of_returns hχ hI hH hs turn ht hts hsw hMark hsY htY hMarks ?_
  by_cases hbal : ∀ v : ℕ, 0 < v → v < span χ.D →
      live (v : ℤ) = live ((span χ.D - v : ℕ) : ℤ)
  · exact hB F H χ hχ hH hs hI hmix turn s t X Y live hMarks hbal
  · push Not at hbal
    obtain ⟨v, hv, hvM, hAs⟩ := hbal
    exact mixed_private_stationary_of_asymmetric_seats hχ hI hmix hH hs turn ht hts hsw hMark
      hsY htY hMarks hv hvM hAs

end SkewRestorationBash
