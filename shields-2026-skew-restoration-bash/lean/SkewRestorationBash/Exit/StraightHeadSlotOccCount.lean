/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotCentral
import SkewRestorationBash.Exit.CellsPackedAssembly
import SkewRestorationBash.Exit.CellsSourceStarts

/-!
# The number of occupied slots is the number of cells

For the source `η.compose C` and for every mate of it, the occupied grid slots number exactly the
cells of the interior of `C`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

open scoped Classical in
theorem cellsStartIndicator_eq_ite (H : Diagram) (p S j : ℕ) :
    cellsStartIndicator H p S j =
      if PlacedPositiveComponent (chartBeta H) (j * p) (j * p + S) then 1 else 0 := by
  unfold cellsStartIndicator cellStart
  rfl

open scoped Classical in
theorem occupied_slots_card {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwH : cellSchur H = cellSchur (η.compose C))
    (hN : span H = span C * η.period.toNat + η.width) :
    ((Finset.range (span C)).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width)))).card =
      (interior C).card := by
  have hF := hη.isConnectedSkew_compose hC
  have hlow := cellsSourceStartsLower hη hC hC₂ hdis
  have hstarts := cells_mate_starts_eq hη hC hC₂ hdis hF hH rfl hwH.symm hlow.1 hlow.2
  have hsum := cells_grid_sum hη hq hC hC₂ hdis hne hH hwH hN rfl
  rw [hstarts.1] at hsum
  rw [← hsum, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => (cellsStartIndicator_eq_ite H _ _ j).symm

end SkewRestorationBash
