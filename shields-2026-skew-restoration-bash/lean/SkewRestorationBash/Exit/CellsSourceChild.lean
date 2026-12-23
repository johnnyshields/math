/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowsRotate
import SkewRestorationBash.PureCellSynchronization

/-!
# A high interior component of the source is a copy of the inner

For the source `η.compose C` of a nonempty discrete connected outer `C`, some copy of `η.E` is a
whole edge component of the interior: an interior coarse cell and its eastern neighbor have copy
origins that differ by `eCell` (the neighbor in the other order in the ordinary case `b`), so the
copy is contained in the interior, lies in one component of span at least the period, and that
component has the Schur function of `η.E`, hence the same cell count.  The copy shares its end
windows with `η.E`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- Two coarse cells whose copy origins differ by `eCell`: an interior cell and its neighbor, in
the order the case fixes. -/
theorem origin_step {ω : MarkedInner} {C : Diagram} {z : ℤ × ℤ}
    (hz : z ∈ SkewRibbonPeriod.interior C) :
    ∃ d ∈ C, ∃ d' ∈ C, ω.origin C d' = ω.origin C d + eCell := by
  obtain ⟨hzC, hze⟩ := Finset.mem_filter.mp hz
  have he : content eCell = 0 := by simp [content, eCell]
  have h1 : eCell.1 = 1 := rfl
  have h2 : content (z + eCell) = content z := by rw [content_add, he, add_zero]
  cases hc : ω.case
  · refine ⟨z, hzC, z + eCell, hze, ?_⟩
    simp only [origin, hc, h2, Prod.fst_add, h1, add_smul, one_smul, add_assoc]
  · refine ⟨z + eCell, hze, z, hzC, ?_⟩
    simp only [origin, hc, h2, Prod.fst_add, h1]
    module
  · refine ⟨z, hzC, z + eCell, hze, ?_⟩
    simp only [origin, hc, h2, Prod.fst_add, h1, add_smul, one_smul, sub_smul, add_assoc]
    abel
  · refine ⟨z, hzC, z + eCell, hze, ?_⟩
    simp only [origin, hc, h2, Prod.fst_add, h1]
    module

/-- Some copy of the inner is a whole edge component of the interior of the source, and it is
high. -/
theorem source_child_component {η : MarkedInner} (hη : η.IsLegal)
    {C : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty) :
    ∃ v : ℤ × ℤ, translate v η.E ∈ edgeComponents (SkewRibbonPeriod.interior (η.compose C)) ∧
      η.period.toNat ≤ span (translate v η.E) := by
  classical
  obtain ⟨z, hz⟩ := hne
  obtain ⟨d, hdC, d', hd'C, hstep⟩ := origin_step (ω := η) (C := C) hz
  have hF := hη.isConnectedSkew_compose hC
  have hE : IsConnectedSkew η.E := hη.1.1
  set F := η.compose C with hFdef
  set Cp := translate (η.origin C d) η.E with hCp
  have hCpc : IsConnectedSkew Cp := isConnectedSkew_translate _ hE
  have hsub : Cp ⊆ SkewRibbonPeriod.interior F := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact (MarkedInner.mem_compose hC.2.1).mpr (Or.inl ⟨d, hdC, hy⟩)
    · refine (MarkedInner.mem_compose hC.2.1).mpr (Or.inl ⟨d', hd'C, ?_⟩)
      rw [hstep, mem_translate]
      rw [mem_translate] at hy
      have he : y + eCell - (η.origin C d + eCell) = y - η.origin C d := by abel
      rwa [he]
  obtain ⟨x, hx⟩ := hCpc.2.1
  set Y := (SkewRibbonPeriod.interior F).filter fun y => DiagReach (SkewRibbonPeriod.interior F) x y
    with hY
  have hYm : Y ∈ edgeComponents (SkewRibbonPeriod.interior F) :=
    mem_edgeComponents.mpr ⟨x, hsub hx, rfl⟩
  have hCY : Cp ⊆ Y := by
    intro y hy
    have hr : DiagReach Cp x y := hCpc.2.2 x hx y hy
    exact Finset.mem_filter.mpr ⟨hsub hy, DiagReach.mono hsub hr⟩
  have hspE : span η.E = η.period.toNat + η.width := by
    have h := hη.1.span_eq
    rw [← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  have hspY : η.period.toNat ≤ span Y := by
    have h1 : span Cp ≤ span Y := Finset.card_le_card (Finset.image_subset_image hCY)
    have h2 : span Cp = span η.E := span_translate _
    omega
  have hschur := (pure_cell_high_whole_iff hη hC hC2 hd hF rfl hYm).mp hspY
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hYm
  have hcard : Cp.card = Y.card := by
    apply card_eq_of_cellSchur_eq hYc hCpc.1
    rw [hschur, hCp, cellSchur_translate]
  have hYeq : Cp = Y := Finset.eq_of_subset_of_card_le hCY hcard.ge
  refine ⟨η.origin C d, ?_, ?_⟩
  · rw [← hCp, hYeq]; exact hYm
  · rw [← hCp, hYeq]; exact hspY

/-- The southwest normalization of a connected diagram shares its end windows with itself. -/
theorem markWindows_refl {E : Diagram} (hE : IsConnectedSkew E) {w : ℕ} (hw : 1 ≤ w)
    (h2 : 2 * w < span E) :
    MarkWindows (SkewGluing.normalize E) (SkewGluing.normalize E) 0 (span E) w := by
  have hc := isConnectedSkew_normalize hE
  have hs : sw (SkewGluing.normalize E) = (0, 0) := by
    unfold SkewGluing.normalize
    rw [sw_translate hE.2.1, add_neg_cancel]
    rfl
  have hsp : span (SkewGluing.normalize E) = span E := by
    unfold SkewGluing.normalize
    exact span_translate _
  exact ⟨hc, hc, hs, hs, hsp, hsp, hw, h2, fun x _ _ => Iff.rfl,
    fun x _ _ => by rw [SkewGluing.translate_zero], by simp [content]⟩

/-- The source has a high interior component whose end windows are those of the inner. -/
theorem source_windows {η : MarkedInner} (hη : η.IsLegal)
    {C : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hw : 1 ≤ η.width) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior (η.compose C)), IsConnectedSkew Y ∧
      η.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width := by
  obtain ⟨v, hv, hsp⟩ := source_child_component hη hC hC2 hd hne
  have hE : IsConnectedSkew η.E := hη.1.1
  have hspE : span η.E = η.period.toNat + η.width := by
    have h := hη.1.span_eq
    rw [← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  have hwp : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  refine ⟨translate v η.E, hv, isConnectedSkew_translate v hE, hsp, ?_⟩
  rw [normalize_translate hE.2.1 v]
  apply markWindows_refl hE hw
  rw [hspE]
  omega

end SkewRestorationBash
