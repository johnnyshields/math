/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralPlacedGeometry

/-!
# The shared native scalar of an occupied terminal receipt

The complete original terminal receipt uses the monic scalar of the native
cell, although the positioned child supplying it need not be the native
cell as a diagram.
-/

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod
open SkewAreaInduction (HasDiscreteInterior)
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)

/-- Bind the terminal data from a real occupied interval to the common
physical native-cell scalar. The three original cut inputs are unchanged. -/
theorem central_pure_cell_terminal_receipt {η : MarkedInner} (hη : η.IsLegal)
    {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hD : IsConnectedSkew D)
    (hwhole : cellSchur D = cellSchur (η.compose C)) {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hSmall : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hPlaced : PlacedPositiveComponent (chartBeta D) c (c + (η.period.toNat + η.width)))
    (hNext : GridBoundaryReturn D (c + η.period.toNat) (η.period.toNat + η.width)
      η.period.toNat)
    (hCenter : GridBoundaryReturn D c (η.period.toNat + η.width) (η.width + 1))
    (hPrivate : GridBoundaryReturn D c (η.period.toNat + η.width) η.period.toNat) :
    let S := η.period.toNat + η.width
    let χ := topQuotientOf physicalLetters (chartBeta η.E)
    let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
    ∃ γ : CohField, χ = cohLetters S + γ ∧ γ ∈ centralOtherRaws S ∧ χ ≠ 0 ∧
      Nonempty (CentralHighTerminalReceipt (p := η.period.toNat) G hSmall χ) := by
  let p := η.period.toNat
  let S := p + η.width
  have hw : η.width < p := by
    have hp : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hh := hη.2.2.1.2
    change (η.width : ℤ) < η.period at hh
    omega
  obtain ⟨m, E, he, en, hS, ⟨e, hr, hc⟩, χ, γ, hχ, hAffine, hLow, hne, hReceipt⟩ :=
    central_terminal_receipt_with_physical_top hTop hw hSmall hPlaced hNext hCenter hPrivate
  obtain ⟨ha, hb, _, _, _⟩ := placed_cell_and_next_grid_cuts hw hPlaced hNext hCenter hPrivate
  have hb' : HasPhysicalSquareCutBefore D (c + (S + 1)) := by
    simpa only [S, p, Nat.add_assoc] using hb
  obtain ⟨Y, hY, hProf, hspan, _, _⟩ := central_actual_component_of_full_placement hD E
    he en hS ha hb' e hr hc
  have hpY : p ≤ span Y := by rw [hspan]; omega
  have hco := (pure_cell_high_whole_iff hη hC hC₂ hdis hD hwhole hY).mp hpY
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  have hEqual := actual_physical_top_quotient_eq hy hη.1.1 hco
  have hNative : χ = topQuotientOf physicalLetters (chartBeta η.E) := by
    rw [hχ, ← hEqual]
    change topQuotientOf physicalLetters E =
      topQuotientOf physicalLetters (SkewAreaInduction.profileBetaDiagram (cellProfile Y).2)
    rw [hProf, placed_profile_beta_eq]
  exact ⟨γ, hNative ▸ hAffine, hLow, hNative ▸ hne, hNative ▸ hReceipt⟩

end SkewRestorationClock
