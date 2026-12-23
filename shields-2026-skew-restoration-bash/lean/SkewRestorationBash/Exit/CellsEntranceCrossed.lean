/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntranceChart
import SkewRestorationBash.PureCellGridCuts

/-!
# The first-grid entrance when the mate's child is the half-turn of the inner

If the end windows of the admission are those of `rotate Y`, then `Y` has the end windows of
`rotate χ.ω.E`, so the mate is read in the frame of `χ.ω.rotate`.  The source `rotate F` is the
composite of `χ.ω.rotate` with `rotate χ.D`, and the straight entrance for that pair is the crossed
entrance: the mate's lower read is compared with the source's half-turn.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction

/-- The half-turn of an outer with discrete interior has discrete interior, and a nonempty one. -/
theorem coarse_rotate_discrete {C : Diagram} (hC : IsConnectedSkew C)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    HasDiscreteInterior (rotate C) ∧ (SkewRibbonPeriod.interior (rotate C)).Nonempty := by
  classical
  constructor
  · refine (hasDiscreteInterior_iff_singleton_components (rotate C)).mpr ?_
    intro Y hY
    obtain ⟨hZ, _, _⟩ := rotate_original_cell_occurrence (isConnectedSkew_rotate hC) hY
    rw [rotate_rotate] at hZ
    have hcard := (hasDiscreteInterior_iff_singleton_components C).mp hd _ hZ
    rwa [card_translate, Chart.card_rotate] at hcard
  · obtain ⟨x, hx⟩ := hne
    have hm : x ∈ (edgeComponents (SkewRibbonPeriod.interior C)).biUnion id := by
      rwa [biUnion_edgeComponents]
    obtain ⟨Y, hY, _⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hZ, _, _⟩ := rotate_original_cell_occurrence hC hY
    obtain ⟨z, hz⟩ := component_nonempty hZ
    exact ⟨z, component_subset hZ hz⟩

set_option maxHeartbeats 3200000 in
/-- The crossed first-grid entrance at a chart setting: the mate's child has the end windows of the
half-turn of the inner.  The mate is read in the frame of `χ.ω.rotate` and compared with the source's
half-turn `rotate (χ.ω.compose χ.D)`. -/
theorem two_start_hCs_cells_exit_crossed {n m : ℕ} (hJ : SkewAreaInduction.JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hk : hasInteriorTopology χ.D .cells) (hw1 : 1 ≤ χ.ω.width)
    {Y : Diagram} (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hYs : cellSchur Y = cellSchur χ.ω.E)
    (hM : MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize (rotate Y)) 0
      (span χ.ω.E) χ.ω.width)
    (hFT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (rotate (χ.ω.compose χ.D)))).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hw : χ.ω.rotate.period.toNat + ((χ.ω.rotate.period.toNat + χ.ω.rotate.width) + 1) ≤ m + 1)
    (pH : PlacedPositiveComponent (chartBeta H) χ.ω.rotate.period.toNat
      (χ.ω.rotate.period.toNat + (χ.ω.rotate.period.toNat + χ.ω.rotate.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) χ.ω.rotate.period.toNat
      (χ.ω.rotate.period.toNat + (χ.ω.rotate.period.toNat + χ.ω.rotate.width)))
    (pF : PlacedPositiveComponent (chartBeta (rotate (χ.ω.compose χ.D))) χ.ω.rotate.period.toNat
      (χ.ω.rotate.period.toNat + (χ.ω.rotate.period.toNat + χ.ω.rotate.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate (rotate (χ.ω.compose χ.D))))
      χ.ω.rotate.period.toNat
      (χ.ω.rotate.period.toNat + (χ.ω.rotate.period.toNat + χ.ω.rotate.width)))
    (AH : CentralOccupiedGridReceipt χ.ω.rotate (c := χ.ω.rotate.period.toNat)
      (l := χ.ω.rotate.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt χ.ω.rotate (c := χ.ω.rotate.period.toNat)
      (l := χ.ω.rotate.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt χ.ω.rotate (c := χ.ω.rotate.period.toNat)
      (l := χ.ω.rotate.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt χ.ω.rotate (c := χ.ω.rotate.period.toNat)
      (l := χ.ω.rotate.width + 1) hFrT hw)
    (d : ℕ) (hd : d < χ.ω.rotate.width + 1) (i : Fin (χ.ω.rotate.width + 1)) :
    centralInfinity (χ.ω.rotate.period.toNat + χ.ω.rotate.width)
      ((((headWin hHT χ.ω.rotate.period.toNat χ.ω.rotate.width 1 -
          headWin hFT χ.ω.rotate.period.toNat χ.ω.rotate.width 1) *ᵥ
        tdVec χ.ω.rotate.width d hd
          (gapRow χ.ω.rotate.width (centralNativeCellProduct χ.ω.rotate))) i)) < 1 := by
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  obtain ⟨-, hq, -, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hωr : χ.ω.rotate.IsLegalNonempty := hωn.rotate
  have hF0 : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hwhole' : cellSchur (rotate (χ.ω.compose χ.D)) = cellSchur H := by
    rw [cellSchur_rotate]; exact hwhole
  have hYc : IsConnectedSkew Y := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have hpr : χ.ω.rotate.period = χ.ω.period := rfl
  have hp : 0 < χ.ω.rotate.period.toNat := by rw [hpr]; omega
  have hwp : χ.ω.rotate.width < χ.ω.rotate.period.toNat := by
    have h : (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1.2
    rw [hwr, hpr]; omega
  obtain ⟨hdisc', hne'⟩ := coarse_rotate_discrete hD hk.2 hk.1
  have hM' := windows_rotate hM
  rw [SkewGluing.rotate_rotate] at hM'
  have hspr : span χ.ω.rotate.E = span χ.ω.E := span_rotate
  have hwinH : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.rotate.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.rotate.E) (SkewGluing.normalize Y) 0
        (span χ.ω.rotate.E) χ.ω.rotate.width := by
    refine ⟨Y, hY, hYc, ?_, ?_⟩
    · have := component_high_of_schur hω hYc hYs
      rwa [hpr]
    · rw [hspr, hwr]
      exact hM'
  exact two_start_hCs_cells_exit_source (isConnectedSkew_rotate hF0) hH hwhole' hFT hFrT hHT hHrT
    hp hwp hw pH pHr pF pFr AH AHr AF AFr hωr hq (isConnectedSkew_rotate hD)
    (MarkedInner.rotate_compose hD.2.1 χ.ω).symm d hd i hwinH
    (by rw [Chart.card_rotate]; exact hD2) hdisc' hne'

end SkewRestorationBash
