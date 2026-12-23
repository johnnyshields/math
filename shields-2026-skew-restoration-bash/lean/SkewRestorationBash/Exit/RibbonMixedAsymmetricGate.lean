/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedAsymmetric
import SkewRestorationBash.Exit.RibbonMixedGates

/-!
# The asymmetric part of the private stationarity gate

For a source-minimal chart of the mixed case on a ribbon outer, the returned marked windows of
either reading of the mate and one pair of reflected seats with unequal live bits give the
stationary private windows of that reading.  The balanced part of
`MixedPrivateStationaryGate` is the remaining input.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- Stationary private windows at an asymmetric pair of seats, in either reading. -/
theorem mixed_private_stationary_of_asymmetric_seats {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (turn : Bool) {s t : ℤ} {X Y : Finset ℤ} {live : ℤ → Bool}
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ (χ.ω.width : ℤ))
    (hMark : MixedMarkedFlagProfile X Y χ.ω.width) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hMarks : MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
      (span χ.D) s t X Y live)
    {v : ℕ} (hv : 0 < v) (hvM : v < span χ.D)
    (hAs : live (v : ℤ) ≠ live ((span χ.D - v : ℕ) : ℤ)) :
    MixedPrivateStationary (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width
      (span χ.D) := by
  have hpCast := hχ.1.2.2.2.period_toNat_cast
  have hp : 2 ≤ χ.ω.period := by
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hN, -, -⟩ := mixed_calibrated_original_grid hχ hI hp hH hwhole
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s₀, t₀, hph⟩ := hωL.exists_phases
  have hF : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v', hv'⟩ := hχ.2.1
    rw [hv', cellSchur_translate] at hwhole
    exact hwhole
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hspan' : (span (mixedCalibratedRead H turn) : ℤ) =
      (span χ.D : ℤ) * χ.ω.period.toNat + χ.ω.width := by
    cases turn
    · exact hN
    · simpa only [mixedCalibratedRead, ite_true, span_rotate] using hN
  have hspos : 1 ≤ span (mixedCalibratedRead H turn) := by
    cases turn
    · exact_mod_cast SkewGluing.span_pos hH
    · have := SkewGluing.span_pos hHr
      simpa only [mixedCalibratedRead, ite_true] using (by exact_mod_cast this : 1 ≤ span (rotate H))
  have hconn : IsConnectedSkew (mixedCalibratedRead H turn) := by
    cases turn
    · exact hH
    · exact hHr
  have hSchur : cellSchur (χ.ω.compose χ.D) = cellSchur (mixedCalibratedRead H turn) := by
    cases turn
    · exact hF
    · simpa only [mixedCalibratedRead, ite_true, cellSchur_rotate] using hF
  obtain ⟨n, hn⟩ : ∃ n, span (mixedCalibratedRead H turn) = n + 1 := ⟨_, (Nat.sub_add_cancel hspos).symm⟩
  have hSize : n + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have := hspan'
    rw [hn] at this
    exact_mod_cast this
  have h0 : (cellProfile (mixedCalibratedRead H turn)).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hconn, hn]
  have h1 : (cellProfile (rotate (mixedCalibratedRead H turn))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hconn), span_rotate, hn]
  exact mixed_d_private_stationary_of_asymmetric_return hωL hp hph hχ.1.1 hI hconn hSchur
    hSize hv hvM h0 h1 ht hts hs hMark hsFresh htMem hMarks hAs

end SkewRestorationBash
