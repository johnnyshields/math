/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/CentralSourceVacancy.lean (private
-- `relative_interior_iff`, `source_sample_interior_iff`, `component_content_of_offset`).
import SkewRestorationBash.Exit.CellsCentralNodes
import SkewRestorationBash.CentralSourceVacancy

/-!
# The paired central node at free grids of a general-child source

A grid `j` of the outer `D` is free when the content `minContent D + j` is not in the interior
of `D`.  At a free grid no positive component of the source `ω.compose D` crosses either sampled
cut `j p + (w + 1)`, `j p + p`, so both are physical square cuts and the source has an actual
central board there, with no hypothesis on the interior of `D`.  Source stationarity then gives
the paired node identity of the mate at any two grids free in both reads.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

private theorem relative_interior_iff' {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk : k < (span D : ℤ)) :
    minContent D + k ∈ contents (interior D) ↔ 2 ≤ hwd D k := by
  rw [hwd_eq_height hD hk₀ hk]
  have hspan := span_eq_of_isConnectedSkew hD
  have hc : minContent D + k ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact height_ge_two_of_interior hx
  · intro h
    obtain ⟨x, hx, he⟩ := exists_interior_of_height hD.1 hc h
    exact Finset.mem_image.mpr ⟨x, hx, he⟩

private theorem source_sample_interior_iff' {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C)
    {j z : ℤ} (hj₀ : 0 ≤ j) (hj : j < (span C : ℤ))
    (hz : z = (η.width : ℤ) ∨ z = η.period - 1) :
    minContent (η.compose C) + (j * η.period + z) ∈ contents (interior (η.compose C)) ↔
      minContent C + j ∈ contents (interior C) := by
  have hF := hη.isConnectedSkew_compose hC
  have hw : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hz₀ : 0 ≤ z := by rcases hz with rfl | rfl <;> omega
  have hzq : z < η.period := by rcases hz with rfl | rfl <;> omega
  have hk₀ : 0 ≤ j * η.period + z :=
    add_nonneg (mul_nonneg hj₀ hη.period_pos.le) hz₀
  have hk : j * η.period + z < (span (η.compose C) : ℤ) := by
    rw [MarkedInner.span_compose hC hη]
    have hm := mul_le_mul_of_nonneg_right (show j + 1 ≤ (span C : ℤ) by omega)
      hη.period_pos.le
    nlinarith
  rw [relative_interior_iff' hF hk₀ hk, relative_interior_iff' hC hj₀ hj]
  have hh := hη.hwd_compose_private hq hC hj₀ hj
  rcases hz with rfl | rfl
  · exact Iff.of_eq (congrArg (fun e : ℤ => 2 ≤ e) hh.1)
  · rw [show j * η.period + (η.period - 1) = j * η.period + η.period - 1 by ring, hh.2]

private theorem component_content_of_offset' {D Y : Diagram} (hD : IsConnectedSkew D)
    (hY : Y ∈ edgeComponents (interior D)) {k : ℤ}
    (hk₀ : 0 ≤ k) (hk : k < (span Y : ℤ)) : minContent Y + k ∈ contents Y := by
  have hc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  have hSpan := span_eq_of_isConnectedSkew hc
  exact (isConnectedSkew_iff_diagonal.mp hc).mem_contents_iff.mpr ⟨by omega, by omega⟩

/-- A grid whose content is outside the interior of the outer diagram. -/
def FreeGrid (D : Diagram) (j : ℕ) : Prop :=
  j < span D ∧ minContent D + (j : ℤ) ∉ contents (interior D)

/-- At a free grid no positive component of the source crosses either sampled cut, so both are
physical square cuts, for any outer diagram. -/
theorem source_free_grid_cut {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {j l : ℕ} (hfree : FreeGrid C j)
    (hl : l = η.width + 1 ∨ l = η.period.toNat) :
    HasPhysicalSquareCutBefore (η.compose C) (j * η.period.toNat + l) := by
  classical
  obtain ⟨hj, hjc⟩ := hfree
  let F := η.compose C
  let p := η.period.toNat
  let z := (l : ℤ) - 1
  have hF := hη.isConnectedSkew_compose hC
  have hp : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hw : η.width < p := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  have hz : z = (η.width : ℤ) ∨ z = η.period - 1 := by
    rcases hl with rfl | rfl
    · exact Or.inl (by dsimp [z]; omega)
    · exact Or.inr (by dsimp [z]; exact congrArg (· - (1 : ℤ)) hp)
  have hz₀ : 0 ≤ z := by rcases hz with h | h <;> omega
  have hl0 : 0 < l := by rcases hl with h | h <;> omega
  have hlp : l ≤ p := by rcases hl with h | h <;> omega
  have hgeo : ∀ a b, PlacedPositiveComponent (chartBeta F) a b → a < j * p + l →
      j * p + l ≤ b → False := by
    intro a b hPlaced ha hb
    obtain ⟨m, E, he, en, hlen, hbefore, hafter, e, hr, hc⟩ := hPlaced
    let T := SkewCoframeRigidity.Coframe.span E
    have hlen' : b = a + T := hlen
    have hafter' : HasPhysicalSquareCutBefore F (a + (T + 1)) := by
      change HasPhysicalSquareCutBefore F (b + 1) at hafter
      simpa only [hlen', Nat.add_assoc] using hafter
    obtain ⟨V, hV, _, hVspan, _, hVmin⟩ := central_actual_component_of_full_placement hF E he en
      (show SkewCoframeRigidity.Coframe.span E = T from rfl) hbefore hafter' e hr hc
    change minContent V - minContent F = (a : ℤ) at hVmin
    let u := (j : ℤ) * η.period + z - a
    have hu : u = ((j * p + l : ℕ) : ℤ) - 1 - a := by
      dsimp [u, z]
      rw [hp]
      ring
    have hu₀ : 0 ≤ u := by rw [hu]; omega
    have huT : u < (span V : ℤ) := by rw [hu, hVspan]; omega
    have hv := component_content_of_offset' hF hV hu₀ huT
    have hEqV : minContent V + u = minContent F + ((j : ℤ) * η.period + z) := by
      dsimp only [u]
      omega
    rw [hEqV] at hv
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp hv
    have hxF : minContent F + ((j : ℤ) * η.period + z) ∈ contents (interior F) :=
      Finset.mem_image.mpr ⟨x, component_subset hV hx, hx'⟩
    exact hjc ((source_sample_interior_iff' hη hq hC (by positivity : (0 : ℤ) ≤ j)
      (by exact_mod_cast hj) hz).mp hxF)
  have hv : ¬ PlacedPositiveComponent (chartBeta F) (j * p) (j * p + (p + η.width)) := by
    intro h
    exact hgeo _ _ h (by omega) (by omega)
  have hcut := vacant_grid_cut_of_crossing_geometry (profileBetaDiagram_connected _)
    (cellProfile F).2.zeta_last hv (L := j * p + l) (fun a b h ha hb => (hgeo a b h ha hb).elim)
  exact hcut

/-- The same for the half-turned source `rotate (η.compose C)`, free in `rotate C`. -/
theorem source_free_grid_cut_rotate {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {j l : ℕ} (hfree : FreeGrid (rotate C) j)
    (hl : l = η.width + 1 ∨ l = η.period.toNat) :
    HasPhysicalSquareCutBefore (rotate (η.compose C)) (j * η.period.toNat + l) := by
  have hrt := MarkedInner.rotate_compose hC.2.1 η
  have hper := MarkedInner.period_rotate η
  have hw := MarkedInner.width_rotate η
  have h := source_free_grid_cut (MarkedInner.isLegal_rotate hη) (by rwa [hper])
    (isConnectedSkew_rotate hC) hfree (l := l) (by rwa [hper, hw])
  rw [hrt] at h
  simpa only [hper] using h

/-- The source and its half-turn have actual central boards at a grid free in both. -/
theorem source_free_central_boards {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {n d j : ℕ} (hjF : FreeGrid C j)
    (hjR : FreeGrid (rotate C) j) (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    Nonempty (CentralReadingBoard hFT hA) ∧ Nonempty (CentralReadingBoard hFrT hA) := by
  have hend : j * η.period.toNat + (η.width + 1) + (d + 1) = j * η.period.toNat +
      η.period.toNat := by omega
  refine ⟨central_actual_free_diagonal_of_cuts hFT hA
    (source_free_grid_cut hη hq hC hjF (Or.inl rfl)) ?_,
    central_actual_free_diagonal_of_cuts hFrT hA
    (source_free_grid_cut_rotate hη hq hC hjR (Or.inl rfl)) ?_⟩
  · rw [hend]; exact source_free_grid_cut hη hq hC hjF (Or.inr rfl)
  · rw [hend]; exact source_free_grid_cut_rotate hη hq hC hjR (Or.inr rfl)

/-- The paired sum of the mate's two central windows is the same at any two grids free in both
reads, for any outer diagram. -/
theorem multiple_paired_node_free {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d j k : ℕ} (hjF : FreeGrid C j) (hjR : FreeGrid (rotate C) j)
    (hkF : FreeGrid C k) (hkR : FreeGrid (rotate C) k) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1) :
    let hHT := cells_top_of_span hH hspan
    let hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hspan)
    let Q := (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized
    let Q' := (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized
    Q.submatrix (strideWindow hA) (strideWindow hA) +
        Q'.submatrix (strideWindow hA) (strideWindow hA) =
      Q.submatrix (strideWindow hB) (strideWindow hB) +
        Q'.submatrix (strideWindow hB) (strideWindow hB) := by
  intro hHT hHrT Q Q'
  have hF := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hH hF hwhole).symm
  have hFT := cells_top_of_span hF hspanF
  have hFrT := cells_top_of_span (isConnectedSkew_rotate hF) (span_rotate.trans hspanF)
  obtain ⟨⟨Fj⟩, ⟨Fj'⟩⟩ := source_free_central_boards hη hq hC hjF hjR hp hA hFT hFrT
  obtain ⟨⟨Fk⟩, ⟨Fk'⟩⟩ := source_free_central_boards hη hq hC hkF hkR hp hB hFT hFrT
  exact original_pure_cell_paired_central_stationary hη hq hC hH hwhole.symm hjF.1 hkF.1 hp hA hB
    hFT hFrT hHT hHrT Fj Fk Fj' Fk'

end SkewRestorationBash
