/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTail
import SkewRestorationBash.OrdinaryNoTailsNativePair

/-!
# The live pole of an ordinary no-tail source on a non-row ribbon outer

A ribbon outer that is not a row carries a live site: an interior seam whose port value is
nonzero.  The selected live site supplies the connected marked pole and the cap gauge at its
pole, which is the input to every live comparison on the specified mate.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

/-- A non-row ribbon outer has an internal seam with nonzero port. -/
theorem exists_live_site_of_not_row {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hph : ω.IsPhases ω.widthZ 0)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hrow : ¬ IsRowDiagram D) :
    ∃ j : ℕ, 0 < j ∧ j < span D ∧ Xw D (j : ℤ) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply hrow
  rw [ordinary_no_tail_source_row_iff_no_live hω ha hph hD hI]
  intro j h0 hj
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  have h := congrArg Prod.fst (hω.ports_a hD ha hph (n : ℤ) h0.le hj.le)
  simp only [ha, portDecode] at h
  rw [h]
  exact hne n (by exact_mod_cast h0) (by exact_mod_cast hj)

/-- The live pole datum of a source with a live site: a connected marked pole for the overlap,
with its cap gauge, at a selected site. -/
theorem ribbon_hh_no_tail_live_pole {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hrow : ¬ IsRowDiagram D) :
    ∃ (α : markedCapLowerField ω.width) (g : (PowerSeries (markedCapLowerField ω.width))ˣ)
      (A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys),
      Nonempty (ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A) ∧
      noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2 := by
  obtain ⟨j, hj, hjM, he⟩ := exists_live_site_of_not_row hω ha hph hD hI hrow
  obtain ⟨hspan, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hpos : 0 < span (ω.compose D) := by
    rw [hspan]
    have : 0 < span D := by omega
    have : 0 < ω.period.toNat := by omega
    positivity
  exact ordinary_no_tail_choose_actual_source_reference (N := span (ω.compose D) - 1) hω ha hp hph
    hD hI (by omega) (by omega) hj hjM he

end SkewRestorationBash
