/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.TransportFactors
import CornerGluing.ComponentOrders
import GluingCore.Lines.Rows
import SkewRestorationBash.SameChildAuxiliary
import SkewRestorationBash.NativeSelectedStarts
import SkewRestorationBash.OrdinaryPinchConsumer

/-!
# The literal whole child in the auxiliary native chart

The two coarse copies make the child a subset of the auxiliary southeast
interior. Its containing component cannot be larger: the sole coarse
interior factor accounts for every high factor of the auxiliary cofactor.
The two sampled exterior diagonals give the actual cuts around the full
closed child window, not a cut inside its own matrix.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewCornerDescent.Matrix

private theorem coarse_thickened_span {D : Diagram} (hD : IsConnectedSkew D) :
    span (thickenedCoarse D) = span D + 2 := by
  have hA := thickened_coarse_isConnectedSkew hD
  have h := span_eq_of_isConnectedSkew hA
  have hD' := span_eq_of_isConnectedSkew hD
  rw [(thickened_coarse_extrema hD).1, (thickened_coarse_extrema hD).2] at h
  omega

private theorem coarse_thickened_two_cells {D : Diagram} (hD : IsConnectedSkew D) :
    2 ≤ (thickenedCoarse D).card := by
  have h : span (thickenedCoarse D) ≤ (thickenedCoarse D).card := Finset.card_image_le
  rw [coarse_thickened_span hD] at h
  omega

/-- The literal composed child sits in the auxiliary southeast interior.
The two neighboring cells are provided by the original coarse cell and its
southeast copy, both with exactly the original horizontal origin rule. -/
theorem native_child_subset_auxiliary_interior {ω : MarkedInner} (ha : ω.case = .a)
    {D : Diagram} (hD : IsConnectedSkew D) :
    ω.compose D ⊆ CornerGluing.diagramInterior (ω.compose (thickenedCoarse D)) := by
  let A := thickenedCoarse D
  have hA := thickened_coarse_isConnectedSkew hD
  intro y hy
  rw [MarkedInner.mem_compose hD.2.1] at hy
  rcases hy with ⟨x, hx, hy⟩ | ⟨x, _, hs, _⟩
  · have hx0 : x ∈ CornerGluing.diagramInterior A := by
      change x ∈ CornerGluing.diagramInterior (thickenedCoarse D)
      rwa [thickened_coarse_interior hD]
    have hx' := Finset.mem_filter.mp hx0
    have ho : ω.origin A x = ω.origin D x := by simp only [origin, ha]
    have hoe : ω.origin A (x + eCell) = ω.origin D x + eCell := by
      have he : content eCell = 0 := by simp [content, eCell]
      simp only [origin, ha, content_add, he, add_zero, Prod.fst_add,
        show eCell.1 = 1 from rfl, add_smul, one_smul, add_assoc]
    apply Finset.mem_filter.mpr
    constructor
    · exact (MarkedInner.mem_compose hA.2.1).mpr (Or.inl ⟨x, hx'.1, ho.symm ▸ hy⟩)
    · change y + eCell ∈ ω.compose A
      apply (MarkedInner.mem_compose hA.2.1).mpr
      refine Or.inl ⟨x + eCell, hx'.2, ?_⟩
      rw [hoe, mem_translate]
      rw [mem_translate] at hy
      have he : y + eCell - (ω.origin D x + eCell) = y - ω.origin D x := by abel
      rwa [he]
  · simp [MarkedInner.SameRibbon, ha] at hs

private theorem aux_only_high_factor {ω : MarkedInner} (hω : ω.IsLegal)
    {D : Diagram} (hD : IsConnectedSkew D) {C : Diagram}
    (hC : IsConnectedSkew C) (hhigh : ω.period ≤ (span C : ℤ))
    (hdvd : CornerGluing.cellSchur C hC.1 ∣
      CornerGluing.cellSchur (CornerGluing.diagramInterior (ω.compose (thickenedCoarse D)))
        (CornerGluing.IsSkew.interior
          (hω.isConnectedSkew_compose (thickened_coarse_isConnectedSkew hD)).1)) :
    CornerGluing.cellSchur C hC.1 =
      CornerGluing.cellSchur (ω.compose D) (hω.isConnectedSkew_compose hD).1 := by
  let μ := SkewRibbonPeriod.toCornerMark ω
  let A := thickenedCoarse D
  have hA := thickened_coarse_isConnectedSkew hD
  have hμ : μ.IsLegal := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hBridge (Z : Diagram) : μ.compose Z = ω.compose Z :=
    SkewRibbonPeriod.toCornerMark_compose ω Z
  have hc : μ.period ≤ (polynomialSpan (CornerGluing.cellSchur C hC.1) : ℤ) := by
    rw [CornerGluing.polynomialSpan_cellSchur hC]
    exact hhigh
  have hdiv : CornerGluing.cellSchur C hC.1 ∣
      CornerGluing.cellSchur (CornerGluing.diagramInterior (μ.compose A))
        (hμ.connected_compose hA).1.interior := by
    have hEq : CornerGluing.cellSchur (CornerGluing.diagramInterior (μ.compose A))
        (hμ.connected_compose hA).1.interior =
        CornerGluing.cellSchur (CornerGluing.diagramInterior (ω.compose A))
          (CornerGluing.IsSkew.interior (hω.isConnectedSkew_compose hA).1) :=
      CornerGluing.cellSchur_congr (congrArg CornerGluing.diagramInterior (hBridge A)) _ _
    rwa [hEq]
  obtain ⟨U, hU⟩ := hμ.highSpan_factor_is_child hA (coarse_thickened_two_cells hD)
    (CornerGluing.irreducible_cellSchur hC) hc hdiv
  have hDc : CornerGluing.IsConnectedSkew D := hD
  have hInterior : CornerGluing.diagramInterior A = D := thickened_coarse_interior hD
  have hComponents : CornerGluing.edgeComponents (CornerGluing.diagramInterior A) = {D} := by
    rw [hInterior]
    exact CornerGluing.edgeComponents_eq_singleton hDc.2
  let W : Diagram := U.val
  have hUmem : W ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior A) := U.property
  have hUonly : W ∈ ({D} : Finset Diagram) :=
    (congrArg (fun s : Finset Diagram => W ∈ s) hComponents).mp hUmem
  have hUD : U.val = D := Finset.mem_singleton.mp hUonly
  have hcomp : μ.compose U.val = ω.compose D :=
    (congrArg μ.compose hUD).trans (hBridge D)
  apply (CornerGluing.cellSchur_eq_of_associated _ _ hU).trans
  exact CornerGluing.cellSchur_congr hcomp _ _

/-- The actual whole child is a whole edge component of the native auxiliary
interior. Geometric inclusion plus occupied area identifies the same cells,
not merely their Schur class. -/
theorem native_child_is_auxiliary_component {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) {D : Diagram} (hD : IsConnectedSkew D) :
    ω.compose D ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior (ω.compose (thickenedCoarse D))) := by
  classical
  let Y := ω.compose D
  let F := ω.compose (thickenedCoarse D)
  let E := CornerGluing.diagramInterior F
  have hY : IsConnectedSkew Y := hω.isConnectedSkew_compose hD
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose (thickened_coarse_isConnectedSkew hD)
  have hYE : Y ⊆ E := native_child_subset_auxiliary_interior ha hD
  obtain ⟨x, hx⟩ := hY.2.1
  have hx' : x ∈ (edgeComponents E).biUnion id := by
    rw [biUnion_edgeComponents]
    exact hYE hx
  obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx'
  have hYC : Y ⊆ C := by
    intro y hy
    rw [component_eq_of_mem hC hxC]
    have hr : DiagReach Y x y := hY.2.2 x hx y hy
    exact Finset.mem_filter.mpr ⟨hYE hy, SkewGluing.DiagReach.mono hYE hr⟩
  have hE : CornerGluing.IsSkew E := CornerGluing.IsSkew.interior hF.1
  have hC' : CornerGluing.IsConnectedSkew C := CornerGluing.isConnectedSkew_component hE hC
  have hs : span Y ≤ span C := Finset.card_le_card (Finset.image_subset_image hYC)
  have hp := hω.period_pos
  have hys : ω.period ≤ (span Y : ℤ) := by
    have h := MarkedInner.span_compose hD hω
    change (span Y : ℤ) = _ at h
    have hm := mul_le_mul_of_nonneg_right (span_pos hD) hp.le
    have hw : 0 ≤ (ω.width : ℤ) := by positivity
    rw [one_mul] at hm
    omega
  have hCs : ω.period ≤ (span C : ℤ) := hys.trans (by exact_mod_cast hs)
  have hEq : CornerGluing.cellSchur C hC'.1 = CornerGluing.cellSchur Y hY.1 :=
    aux_only_high_factor hω hD hC' hCs (CornerGluing.component_cellSchur_dvd hE hC)
  have hYc : CornerGluing.IsConnectedSkew Y := hY
  have hYg : GluingCore.IsConnectedSkew Y := hYc
  have hCg : GluingCore.IsSkew C := hC'.1
  have hEq' : GluingCore.cellSchur C = GluingCore.cellSchur Y :=
    (CornerGluing.cellSchur_eq_gluing C hC'.1).symm.trans
      (hEq.trans (CornerGluing.cellSchur_eq_gluing Y hYc.1))
  have hCard : C.card = Y.card := GluingCore.card_eq_of_cellSchur_eq hYg hCg hEq'
  have hCY : Y = C := Finset.eq_of_subset_of_card_le hYC hCard.le
  have hCc : C ∈ CornerGluing.edgeComponents E := hC
  change Y ∈ CornerGluing.edgeComponents E
  rw [hCY]
  exact hCc

/-- At the selected residue the auxiliary proper cofactor is regular whenever
its complete native child is strictly smaller than the selected prime. -/
theorem native_auxiliary_cofactor_regular {ω : MarkedInner} (hω : ω.IsLegal)
    {D X : Diagram} (hD : IsConnectedSkew D) {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (hhigh : ω.period ≤ (c.top : ℤ))
    (hchild : span (ω.compose D) < (c.top : ℕ)) :
    c.residueMap (CornerGluing.cellSchur
      (CornerGluing.diagramInterior (ω.compose (thickenedCoarse D)))
      (CornerGluing.IsSkew.interior
        (hω.isConnectedSkew_compose (thickened_coarse_isConnectedSkew hD)).1)) ≠ 0 := by
  intro hz
  have hd := (c.residueMap_eq_zero_iff _).mp hz
  have hspan : ω.period ≤ (span X : ℤ) := hhigh.trans_eq (by exact_mod_cast c.span_eq)
  have hEq := aux_only_high_factor hω hD hX hspan hd
  have hY := hω.isConnectedSkew_compose hD
  have hs := congrArg polynomialSpan hEq
  rw [CornerGluing.polynomialSpan_cellSchur hX, CornerGluing.polynomialSpan_cellSchur hY,
    ← c.span_eq] at hs
  exact (ne_of_lt hchild) hs.symm

/-- The auxiliary places the full literal child at a one-period start with
one native period after it. Both physical square cuts surround the closed
child window, including its first column and last row. -/
theorem native_auxiliary_child_window {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) :
    let Y := ω.compose D
    let F := ω.compose (thickenedCoarse D)
    minContent Y = minContent F + ω.period ∧
      maxContent F = maxContent Y + ω.period ∧
      span F = span Y + 2 * ω.period.toNat ∧
      HasPhysicalSquareCutBefore F ω.period.toNat ∧
      HasPhysicalSquareCutBefore F (ω.period.toNat + span Y + 1) := by
  let A := thickenedCoarse D
  let Y := ω.compose D
  let F := ω.compose A
  let p := ω.period.toNat
  let V := span Y
  have hA := thickened_coarse_isConnectedSkew hD
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hA
  have hY : IsConnectedSkew Y := hω.isConnectedSkew_compose hD
  have hp₀ := hω.period_pos
  have hpcast : (p : ℤ) = ω.period := Int.toNat_of_nonneg hp₀.le
  have hp₂ : 2 ≤ p := by omega
  have hminA : minContent A = minContent D - 1 := (thickened_coarse_extrema hD).1
  have hmaxA : maxContent A = maxContent D + 1 := (thickened_coarse_extrema hD).2
  have hminF : minContent F = minContent ω.E + (minContent D - 1) * ω.period := by
    change minContent (ω.compose A) = _
    rw [hω.minContent_compose hA, hminA]
  have hminY : minContent Y = minContent F + ω.period := by
    change minContent (ω.compose D) = _
    rw [hω.minContent_compose hD, hminF]
    ring
  have hmaxF : maxContent F = maxContent Y + ω.period := by
    change maxContent (ω.compose A) = maxContent (ω.compose D) + _
    rw [hω.maxContent_compose hA, hω.maxContent_compose hD, hmaxA]
    ring
  have hspF := span_eq_of_isConnectedSkew hF
  have hspY := span_eq_of_isConnectedSkew hY
  have hspan : span F = V + 2 * p := by
    change (span Y : ℤ) = _ at hspY
    omega
  have hdom : minContent A ≤ maxContent A := minContent_le (maxContent_mem hA.2.1)
  have hrows := thickened_coarse_end_rows hD
  have hLeftClass : minContent A ≤ minContent D - 1 ∧ minContent D - 1 ≤ maxContent A := by
    rw [← hminA]
    exact ⟨le_rfl, hdom⟩
  have hRightClass : minContent A ≤ maxContent D + 1 ∧ maxContent D + 1 ≤ maxContent A := by
    rw [← hmaxA]
    exact ⟨hdom, le_rfl⟩
  have hnL : p - 1 < span F := by rw [hspan]; omega
  have hnR : p + V < span F := by rw [hspan]; omega
  have hLpos : minContent F + ((p - 1 : ℕ) : ℤ) =
      minContent ω.E + ((minContent D - 1) * ω.period + (ω.period - 1)) := by
    rw [hminF, Nat.cast_sub (by omega : 1 ≤ p), hpcast, Nat.cast_one]
    ring
  have hRpos : minContent F + ((p + V : ℕ) : ℤ) =
      minContent ω.E + ((maxContent D + 1) * ω.period + ω.widthZ) := by
    have h : maxContent Y + 1 =
        minContent ω.E + ((maxContent D + 1) * ω.period + ω.widthZ) := by
      change maxContent (ω.compose D) + 1 = _
      rw [hω.maxContent_compose hD]
      change minContent ω.E + maxContent D * ω.period + ω.period + ω.widthZ - 1 + 1 = _
      ring
    rw [← h, Nat.cast_add, hpcast]
    change minContent F + (ω.period + (span Y : ℤ)) = _
    omega
  have hleftValid : ((p - 1 : ℕ) : ℤ) < (span F : ℤ) := by exact_mod_cast hnL
  have hrightValid : ((p + V : ℕ) : ℤ) < (span F : ℤ) := by exact_mod_cast hnR
  have hlCoarse : height A (minContent D - 1) = 1 := by
    change height (thickenedCoarse D) (minContent D - 1) = 1
    unfold height
    rw [hrows.1.1, hrows.1.2]
    ring
  have hrCoarse : height A (maxContent D + 1) = 1 := by
    change height (thickenedCoarse D) (maxContent D + 1) = 1
    unfold height
    rw [hrows.2.1, hrows.2.2]
    ring
  have hLeftPrivate : ω.widthZ ≤ ω.period - 1 := by
    have h : ω.widthZ < ω.period := hω.2.2.1.2
    omega
  have hℓ : hwd F ((p - 1 : ℕ) : ℤ) = 1 := by
    have he := hwd_eq_height hF (Int.natCast_nonneg (p - 1)) hleftValid
    rw [he, hLpos]
    have hh := horizontal_native_private_height hω ha hA hLeftClass hLeftPrivate
      (show ω.period - 1 < ω.period by omega)
    change height (ω.compose A) _ = 1
    rw [hh, hlCoarse, hω.private_singletons.2, sub_self, add_zero]
  have hᵣ : hwd F ((p + V : ℕ) : ℤ) = 1 := by
    have he := hwd_eq_height hF (Int.natCast_nonneg (p + V)) hrightValid
    rw [he, hRpos]
    have hh := horizontal_native_private_height hω ha hA hRightClass
      (show ω.widthZ ≤ ω.widthZ from le_rfl) (show ω.widthZ < ω.period from hω.2.2.1.2)
    change height (ω.compose A) _ = 1
    rw [hh, hrCoarse, hω.private_singletons.1, sub_self, add_zero]
  refine ⟨hminY, hmaxF, hspan, ?_, (physical_square_cut_after_iff_word_height hF hnR).mpr hᵣ⟩
  have hcut := (physical_square_cut_after_iff_word_height hF hnL).mpr hℓ
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using hcut

end SkewRestorationBash
