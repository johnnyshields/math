/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEntranceSource
import SkewRestorationBash.Exit.CellsData

/-!
# The first-grid entrance at a chart setting

The entrance `two_start_hCs_cells_exit_source` for the source `χ.ω.compose χ.D` of a source-minimal
chart of the cells kind and a mate `H` of the same Schur function, with the mate's window existential
read off `uniform_original_mark_admission_windows`.  The admission gives the end windows for the
child itself or for its half-turn; this statement is the first case.
-/

namespace SkewRestorationBash

open scoped Matrix WithZero
open SkewGluing SkewAreaInduction

/-- The admission of the original mark gives end windows for a mate component or for its half-turn. -/
theorem admission_windows_dichotomy {n : ℕ} (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1) (hY : IsConnectedSkew Y)
    (hSchur : cellSchur χ.ω.E = cellSchur Y) (hw : 1 ≤ χ.ω.width) :
    MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E) χ.ω.width ∨
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize (SkewGluing.rotate Y)) 0
        (span χ.ω.E) χ.ω.width := by
  obtain ⟨Z, hZ, hM, -⟩ := uniform_original_mark_admission_windows hJ hχ hF hY hSchur
  rcases hZ with rfl | rfl
  · exact Or.inl (hM hw)
  · exact Or.inr (hM hw)

/-- A high interior component of the mate that shares the end windows of the source's inner has
the period's worth of cells at least. -/
theorem component_high_of_schur {η : MarkedInner} (hη : η.IsLegal) {Y : Diagram}
    (hY : IsConnectedSkew Y) (hYs : cellSchur Y = cellSchur η.E) :
    η.period.toNat ≤ span Y := by
  have hs := span_eq_of_cellSchur_eq hY hη.1.1 hYs
  have h := hη.1.span_eq
  have hw : (0 : ℤ) ≤ η.width := by positivity
  rw [← Int.toNat_of_nonneg hη.period_pos.le] at h
  have : span η.E = η.period.toNat + η.width := by exact_mod_cast h
  omega

set_option maxHeartbeats 3200000 in
/-- The first-grid entrance at a chart setting, in the frame where the mate's child shares its end
windows with the inner itself.  The occupied-grid receipts and placements are the first-start
inputs. -/
theorem two_start_hCs_cells_exit_chart {n m : ℕ} (hJ : SkewAreaInduction.JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hk : hasInteriorTopology χ.D .cells) (hw1 : 1 ≤ χ.ω.width)
    {Y : Diagram} (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hYs : cellSchur Y = cellSchur χ.ω.E)
    (hM : MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
      χ.ω.width)
    (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hw : χ.ω.period.toNat + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ m + 1)
    (pH : PlacedPositiveComponent (chartBeta H) χ.ω.period.toNat
      (χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) χ.ω.period.toNat
      (χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)))
    (pF : PlacedPositiveComponent (chartBeta (χ.ω.compose χ.D)) χ.ω.period.toNat
      (χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate (χ.ω.compose χ.D))) χ.ω.period.toNat
      (χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)))
    (AH : CentralOccupiedGridReceipt χ.ω (c := χ.ω.period.toNat) (l := χ.ω.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt χ.ω (c := χ.ω.period.toNat) (l := χ.ω.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt χ.ω (c := χ.ω.period.toNat) (l := χ.ω.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt χ.ω (c := χ.ω.period.toNat) (l := χ.ω.width + 1) hFrT hw)
    (d : ℕ) (hd : d < χ.ω.width + 1) (i : Fin (χ.ω.width + 1)) :
    centralInfinity (χ.ω.period.toNat + χ.ω.width)
      ((((headWin hHT χ.ω.period.toNat χ.ω.width 1 -
          headWin hFT χ.ω.period.toNat χ.ω.width 1) *ᵥ
        tdVec χ.ω.width d hd (gapRow χ.ω.width (centralNativeCellProduct χ.ω))) i)) < 1 := by
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  obtain ⟨-, hq, -, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF0 : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hYc : IsConnectedSkew Y := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hp : 0 < χ.ω.period.toNat := by omega
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h : (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1.2
    omega
  exact two_start_hCs_cells_exit_source hF0 hH hwhole hFT hFrT hHT hHrT hp hwp hw pH pHr pF pFr
    AH AHr AF AFr hωn hq hD rfl d hd i
    ⟨Y, hY, hYc, component_high_of_schur hω hYc hYs, hM⟩ hD2 hk.2 hk.1

end SkewRestorationBash
