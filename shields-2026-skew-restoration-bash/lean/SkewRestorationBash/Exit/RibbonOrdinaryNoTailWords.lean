/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLive
import SkewRestorationBash.OrdinaryNoTailsPrivateLive

/-!
# Private words of a live ordinary no-tail mate

The private field of `OrdinaryNoTailWords` for the specified mate of a source with a live
site on a non-row ribbon outer.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

/-- The private words of the mate repeat at every period, as a statement indexed by integers. -/
theorem ribbon_hh_no_tail_live_private_words {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hrow : ¬ IsRowDiagram D)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H) :
    ∀ j r : ℤ, 0 ≤ j → j < (span D : ℤ) → (ω.width : ℤ) < r →
      r < (ω.period.toNat : ℤ) →
      Xw H (j * (ω.period.toNat : ℤ) + r) = Xw H r ∧
        Yw H (j * (ω.period.toNat : ℤ) + r) = Yw H r := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hspanH : span H = span (ω.compose D) := (span_eq_of_cellSchur_eq hF hH hWhole).symm
  have hpos : 0 < span (ω.compose D) := by
    rw [hspan]
    have : 0 < span D := by have := two_le_span_of_two_le_card hD hD₂; omega
    have : 0 < ω.period.toNat := by omega
    positivity
  obtain ⟨α, g, A, ⟨P⟩, hα⟩ := ribbon_hh_no_tail_live_pole hω ha hp hph hD hI hrow
  have key := ordinary_no_tail_original_live_private_words (N := span (ω.compose D) - 1)
    hω ha hp hph hD hI hD₂ hH hWhole (by omega) (by omega) (by omega) P hα
  intro j r hj0 hjM hwr hrp
  obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ r)
  have := key j' (by exact_mod_cast hjM) r' (by exact_mod_cast hwr) (by exact_mod_cast hrp)
  simpa using this

end SkewRestorationBash
