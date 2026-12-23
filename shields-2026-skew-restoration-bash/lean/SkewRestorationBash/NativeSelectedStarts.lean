/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.ComponentTranslation
import SkewCornerDescent.Matrix.OriginalHorizontalSplice
import SkewCornerDescent.Matrix.OriginalEndpointGeometry
import SkewCornerDescent.Matrix.OriginalWindowSelectedRanks
import SkewGluing.Decoder.Heights
import SkewGluing.Invariance
import SkewGluing.OlsonHarris.Plan.EdgeCase.Pieces
import SkewRestorationBash.RegularNativeStencil

/-!
# Actual high starts of a horizontal EMPTY or singleton chart

A high component cannot start at a positive private residue. In a high outer
column its predecessor is occupied; in a low outer column its span is bounded
by the vacant final private diagonal. The singleton seam is the full ordinary
class of the composite, not an imposed equality of endpoint words.
-/

namespace SkewRestorationBash

open SkewGluing

private theorem interior_content_iff_height {F : Diagram} (hF : IsSkew F) {k : ℤ}
    (hk : k ∈ contents F) :
    k ∈ contents (CornerGluing.diagramInterior F) ↔ 1 < height F k := by
  rw [mem_contents_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hh := Finset.mem_filter.mp hi
    have h₁ := (hF.mem_diag_iff.mp hh.1).2.1
    have hp : (i + 1, i + 1 + k) ∈ F := by
      have hn := hh.2
      change (i, i + k) + CornerGluing.eCell ∈ F at hn
      convert hn using 1; simp [CornerGluing.eCell]; omega
    have h₂ := (hF.mem_diag_iff.mp hp).2.2
    unfold height
    omega
  · intro h
    refine ⟨diagLo F k, Finset.mem_filter.mpr ⟨diagLo_mem hk, ?_⟩⟩
    change (diagLo F k, diagLo F k + k) + CornerGluing.eCell ∈ F
    have hp : (diagLo F k + 1, diagLo F k + 1 + k) ∈ F := by
      apply hF.mem_diag_iff.mpr
      unfold height at h
      exact ⟨hk, by omega, by omega⟩
    convert hp using 1; simp [CornerGluing.eCell]; omega

private theorem component_start_pred_absent {F C : Diagram} (hF : IsSkew F)
    (hC : C ∈ edgeComponents (CornerGluing.diagramInterior F)) :
    minContent C - 1 ∉ contents (CornerGluing.diagramInterior F) := by
  intro h
  obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp h
  obtain ⟨y, hy, hcy⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hC))
  have hxC : x ∉ C := by
    intro hm
    have hh := minContent_le (content_mem_contents hm)
    omega
  have hxx : x ∈ (edgeComponents (CornerGluing.diagramInterior F)).biUnion id := by
    rwa [biUnion_edgeComponents]
  obtain ⟨C', hC', hx'⟩ := Finset.mem_biUnion.mp hxx
  have hne : C ≠ C' := fun he => hxC (he.symm ▸ hx')
  rcases Plan.two_le_content_of_components (CornerGluing.IsSkew.interior hF) hC hC' hne hy hx'
    with ha | ha <;> omega

/-- At a private residue the inner height adds to the outer height minus one.
Here EMPTY uses its own class formula. -/
theorem horizontal_native_private_height {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) {D : Diagram} (hD : IsConnectedSkew D) {J r : ℤ}
    (hJ : minContent D ≤ J ∧ J ≤ maxContent D)
    (hr : ω.widthZ ≤ r) (hp : r < ω.period) :
    height (ω.compose D) (minContent ω.E + (J * ω.period + r)) =
      height D J + (ω.hi r - ω.lo r) := by
  have hr₀ : 0 ≤ r := hω.2.2.1.1.trans hr
  have hv : ValidClass (minContent D) (maxContent D) ω.widthZ J r := Or.inl hJ
  have hc (a : ℤ) : ω.oRowLo D a = a * ω.rowShift + diagLo D a ∧
      ω.oRowHi D a = a * ω.rowShift + diagHi D a := by
    simp [MarkedInner.oRowLo, MarkedInner.oRowHi, ha]
  have hh := hc J
  rcases Finset.eq_empty_or_nonempty ω.W with hW | hW
  · have hE : ω.IsLegalEmpty := ⟨hω, hW⟩
    have hrows := hE.classRows hD
    unfold height
    rw [hrows.diagLo_eq hr₀ hp hv, hrows.diagHi_eq hr₀ hp hv, hh.1, hh.2]
    ring
  · have hN : ω.IsLegalNonempty := ⟨hω, hW⟩
    have hmix : ¬ ω.case.IsMixed := by simp [ha, AttachCase.IsMixed]
    have hrows := MarkedInner.ord_classRows hN hD hmix
    unfold height
    rw [hrows.diagLo_eq hr₀ hp hv, hrows.diagHi_eq hr₀ hp hv]
    rw [MarkedInner.ordLo, MarkedInner.ordHi, ite_eq_left hJ, ite_eq_left hJ,
      ite_eq_right (fun h => (not_lt_of_ge hr) h.1),
      ite_eq_right (fun h => (not_lt_of_ge hr) h.1), hh.1, hh.2]
    ring

/-- The class at the marked seam contains all of the current outer diagonal's
initial rows. At width one this is the only nonprivate residue. -/
theorem horizontal_native_seam_height_ge {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) {D : Diagram} (hD : IsConnectedSkew D)
    {J : ℤ} (hJ : minContent D ≤ J ∧ J ≤ maxContent D) :
    height D J ≤ height (ω.compose D) (minContent ω.E + (J * ω.period + 0)) := by
  have hmix : ¬ ω.case.IsMixed := by simp [ha, AttachCase.IsMixed]
  have hc := MarkedInner.ord_classRows hω hD hmix
  have hv : ValidClass (minContent D) (maxContent D) ω.widthZ J 0 := Or.inl hJ
  have hwidth := hω.width_pos
  have hperiod := hω.1.period_pos
  have hbase : ω.lo 0 ≤ ω.hi 0 := hω.lo_le_hi (by omega) (by omega)
  have hlo : ω.ordLo D J 0 ≤ ω.oRowLo D J + ω.lo 0 := by
    rw [MarkedInner.ordLo, ite_eq_left hJ]
    split_ifs
    · exact min_le_left _ _
    · rfl
  have hhi : ω.oRowHi D J + ω.hi 0 ≤ ω.ordHi D J 0 := by
    rw [MarkedInner.ordHi, ite_eq_left hJ]
    split_ifs
    · exact le_max_left _ _
    · rfl
  unfold height
  rw [hc.diagLo_eq le_rfl hperiod hv, hc.diagHi_eq le_rfl hperiod hv]
  simp only [MarkedInner.oRowLo, MarkedInner.oRowHi, ha] at hlo hhi
  omega

private theorem native_content_mem {ω : MarkedInner} (hω : ω.IsLegal)
    {D : Diagram} (hD : IsConnectedSkew D) {J r : ℤ}
    (hJ : minContent D ≤ J ∧ J ≤ maxContent D) (hr : 0 ≤ r) (hpr : r < ω.period) :
    minContent ω.E + (J * ω.period + r) ∈ contents (ω.compose D) := by
  apply (isConnectedSkew_iff_diagonal.mp (hω.isConnectedSkew_compose hD)).mem_contents_iff.mpr
  rw [hω.minContent_compose hD, hω.maxContent_compose hD]
  have hw : (0 : ℤ) ≤ ω.width := by positivity
  have hp := hω.period_pos
  have h₁ := mul_le_mul_of_nonneg_right hJ.1 hp.le
  have h₂ := mul_le_mul_of_nonneg_right hJ.2 hp.le
  omega

/-- Every actual high southeast component of a horizontal EMPTY or singleton
source starts at residue zero relative to the source's true least content. -/
theorem native_high_component_start {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ edgeComponents (CornerGluing.diagramInterior (ω.compose D)))
    (hhigh : ω.period ≤ (span C : ℤ)) :
    ∃ j : ℕ, minContent C - minContent (ω.compose D) = (j : ℤ) * ω.period := by
  let F := ω.compose D
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  have hCc : IsConnectedSkew C :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hC
  let k := minContent C
  have hkC : k ∈ contents C := minContent_mem hCc.2.1
  obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hkC
  have hk := CornerGluing.interior_content_strict hF (component_subset hC hx)
  change minContent (ω.compose D) < content x ∧ content x < maxContent (ω.compose D) at hk
  rw [hcx, hω.minContent_compose hD, hω.maxContent_compose hD] at hk
  let J := (k - minContent ω.E) / ω.period
  let r := (k - minContent ω.E) % ω.period
  have hp := hω.period_pos
  have hwidth : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hr : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hrp : r < ω.period := Int.emod_lt_of_pos _ hp
  have hkPos : k = minContent ω.E + (J * ω.period + r) := by
    have hh : ω.period * J + r = k - minContent ω.E := Int.mul_ediv_add_emod _ _
    rw [mul_comm ω.period J] at hh
    omega
  have hJL : minContent D ≤ J := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right (show J + 1 ≤ minContent D by omega) hp.le
    rw [add_mul, one_mul] at hm
    omega
  suffices hrz : r = 0 by
    refine ⟨(J - minContent D).toNat, ?_⟩
    rw [hω.minContent_compose hD, Int.toNat_of_nonneg (by omega : 0 ≤ J - minContent D)]
    change k - _ = _
    rw [hkPos, hrz]
    ring
  by_contra hrz
  have hr₁ : 1 ≤ r := by omega
  have hJU : J ≤ maxContent D := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right (show maxContent D + 1 ≤ J by omega) hp.le
    rw [add_mul, one_mul] at hm
    change minContent ω.E + minContent D * ω.period < k ∧
      k < minContent ω.E + maxContent D * ω.period + ω.period + ω.widthZ - 1 at hk
    omega
  have hJ := And.intro hJL hJU
  by_cases hlarge : 1 < height D J
  · have hpred : 1 < height F (minContent ω.E + (J * ω.period + (r - 1))) := by
      by_cases hpriv : ω.widthZ ≤ r - 1
      · change 1 < height (ω.compose D) _
        rw [horizontal_native_private_height hω ha hD hJ hpriv (by omega)]
        have he : ω.lo (r - 1) ≤ ω.hi (r - 1) := by
          rcases Finset.eq_empty_or_nonempty ω.W with he | he
          · exact (show ω.IsLegalEmpty from ⟨hω, he⟩).lo_le_hi (by omega) (by omega)
          · exact (show ω.IsLegalNonempty from ⟨hω, he⟩).lo_le_hi (by omega) (by omega)
        omega
      · have hz : r - 1 = 0 := by omega
        rw [hz]
        rcases Finset.eq_empty_or_nonempty ω.W with he | he
        · have he' : ω.IsLegalEmpty := ⟨hω, he⟩
          have hzero := he'.width_zero
          omega
        · have hN : ω.IsLegalNonempty := ⟨hω, he⟩
          exact hlarge.trans_le (horizontal_native_seam_height_ge hN ha hD hJ)
    have hmem := native_content_mem hω hD hJ (r := r - 1) (by omega) (by omega)
    have hpred' := (interior_content_iff_height hF.1 hmem).mpr hpred
    have hh : minContent ω.E + (J * ω.period + (r - 1)) = k - 1 := by omega
    rw [hh] at hpred'
    exact component_start_pred_absent hF.1 hC hpred'
  · let t := minContent ω.E + (J * ω.period + (ω.period - 1))
    have ht : t ∈ contents F := native_content_mem hω hD hJ (by omega) (by omega)
    have hhi : ω.widthZ ≤ ω.period - 1 := by have := hω.2.2.1.2; omega
    have ht0 : ¬ 1 < height F t := by
      change ¬ 1 < height (ω.compose D) _
      rw [horizontal_native_private_height hω ha hD hJ hhi (by omega),
        hω.private_singletons.2, sub_self, add_zero]
      exact hlarge
    have htn : t ∉ contents (CornerGluing.diagramInterior F) :=
      fun h => ht0 ((interior_content_iff_height hF.1 ht).mp h)
    have htmin : minContent C ≤ t := by change k ≤ t; dsimp [t]; omega
    have htmax : maxContent C < t := by
      by_contra! h
      have hm := (isConnectedSkew_iff_diagonal.mp hCc).mem_contents_iff.mpr ⟨htmin, h⟩
      obtain ⟨y, hy, hcy⟩ := Finset.mem_image.mp hm
      exact htn (hcy ▸ content_mem_contents (component_subset hC hy))
    have hspan := span_eq_of_isConnectedSkew hCc
    rw [hspan] at hhigh
    change ω.period ≤ maxContent C - k + 1 at hhigh
    dsimp [t] at htmax
    omega

private theorem interior_rotate_shift (F : Diagram) :
    CornerGluing.diagramInterior (SkewGluing.rotate F) =
      translate (-CornerGluing.eCell) (SkewGluing.rotate (CornerGluing.diagramInterior F)) := by
  ext x
  rw [mem_translate, sub_neg_eq_add, mem_rotate]
  change (x ∈ (SkewGluing.rotate F).filter
      (fun z => z + CornerGluing.eCell ∈ SkewGluing.rotate F)) ↔
    -(x + CornerGluing.eCell) ∈ F.filter (fun z => z + CornerGluing.eCell ∈ F)
  simp only [Finset.mem_filter, mem_rotate]
  rw [show -(x + CornerGluing.eCell) + CornerGluing.eCell = -x by abel, and_comm]

/-- From the opposite true end the same phased start property holds. Rotation
of the southeast interior includes the southeast-to-northwest unit shift,
whose content is zero. -/
theorem native_high_component_end {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ edgeComponents (CornerGluing.diagramInterior (ω.compose D)))
    (hhigh : ω.period ≤ (span C : ℤ)) :
    ∃ j : ℕ, maxContent (ω.compose D) - maxContent C = (j : ℤ) * ω.period := by
  let F := ω.compose D
  let C' := translate (-CornerGluing.eCell) (SkewGluing.rotate C)
  have hR : C' ∈ edgeComponents
      (CornerGluing.diagramInterior (ω.rotate.compose (SkewGluing.rotate D))) := by
    rw [MarkedInner.rotate_compose hD.2.1, interior_rotate_shift, edgeComponents_translate,
      edgeComponents_rotate]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hC)
  have hc : ω.rotate.case = .a := by
    change ω.case.rotate = .a
    rw [ha]
    rfl
  have hwidth : ω.rotate.widthZ ≤ 1 := by rwa [MarkedInner.widthZ_rotate]
  have htop : ω.rotate.period ≤ (span C' : ℤ) := by
    dsimp [C']
    rwa [MarkedInner.period_rotate, span_translate, span_rotate]
  obtain ⟨j, hj⟩ := native_high_component_start (MarkedInner.isLegal_rotate hω) hc hwidth
    (isConnectedSkew_rotate hD) hR htop
  have hn := component_nonempty hC
  have hn' : (SkewGluing.rotate C).Nonempty := hn.image _
  have hz : content (-CornerGluing.eCell : ℤ × ℤ) = 0 := by
    simp [CornerGluing.eCell, content]
  rw [MarkedInner.rotate_compose hD.2.1, MarkedInner.period_rotate] at hj
  change minContent (translate (-CornerGluing.eCell) (SkewGluing.rotate C)) -
    minContent (SkewGluing.rotate F) = _ at hj
  rw [minContent_translate hn', minContent_rotate hn, hz, add_zero,
    minContent_rotate (hω.isConnectedSkew_compose hD).2.1] at hj
  have ht : -maxContent C - -maxContent (ω.compose D) = (j : ℤ) * ω.period := hj
  exact ⟨j, by omega⟩

/-- The span of a high source component is an integral number of periods plus
the original marked width. It reads both true endpoints of the same component. -/
theorem native_high_component_span {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ edgeComponents (CornerGluing.diagramInterior (ω.compose D)))
    (hhigh : ω.period ≤ (span C : ℤ)) :
    ∃ m : ℕ, 0 < m ∧ (span C : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
  obtain ⟨j, hj⟩ := native_high_component_start hω ha hw hD hC hhigh
  obtain ⟨l, hl⟩ := native_high_component_end hω ha hw hD hC hhigh
  have hF := hω.isConnectedSkew_compose hD
  have hCc := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hC
  have hFspan := span_eq_of_isConnectedSkew hF
  have hCspan := span_eq_of_isConnectedSkew hCc
  have hq : 0 < ω.period := hω.period_pos
  let m : ℤ := (span D : ℤ) - j - l
  have hm : (span C : ℤ) = m * ω.period + ω.widthZ := by
    have hnat : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
      MarkedInner.span_compose hD hω
    dsimp [m]
    linear_combination hnat + hCspan - hFspan - hj - hl
  have hpos : 0 < m := by
    by_contra! h
    have hz : m * ω.period ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    have hwidth : ω.widthZ < ω.period := hω.2.2.1.2
    have hle : m * ω.period + ω.widthZ ≤ ω.widthZ := by omega
    have hn : m * ω.period + ω.widthZ < ω.period := hle.trans_lt hwidth
    rw [hm] at hhigh
    exact (not_lt_of_ge hhigh) hn
  exact ⟨m.toNat, by omega, by rw [Int.toNat_of_nonneg hpos.le]; exact hm⟩

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

private theorem native_selected_placement {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) {D : Diagram} (hD : IsConnectedSkew D)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} {n : ℕ}
    (P : CornerGluing.Profile n) (hP : ∃ u, P.cells = translate u (ω.compose D))
    (hhigh : ω.period ≤ (span Y : ℤ)) (b : OriginalSelectedBlocks (hD := hY) P) :
    (∃ j : ℕ, P.zeta (originalColSplitEquiv (hD := hY) P (.inl (some b))) =
      (j : ℤ) * ω.period) ∧
    (∃ m : ℕ, 0 < m ∧ (span Y : ℤ) = (m : ℤ) * ω.period + ω.widthZ) := by
  obtain ⟨u, hu⟩ := hP
  let B := interiorBlockCells P b.val.val
  have hb := originalBlockSelected_nonempty P b.val b.property
  have hB : B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells) :=
    interiorBlockCells_mem_components P b.val.val hb
  have hBs : (span B : ℤ) = (span Y : ℤ) := by
    have hc : (span B : ℤ) = maxContent B - minContent B + 1 :=
      span_eq_of_isConnectedSkew (interiorBlockCells_connected P b.val.val hb)
    have he : maxContent B = minContent B + (span Y : ℤ) - 1 :=
      originalSelected_maxContent P b
    rw [hc, he]
    ring
  have hPt : P.cells = CornerGluing.translate u (ω.compose D) := hu
  rw [hPt, CornerGluing.interior_translate,
    CornerGluing.edgeComponents_translate] at hB
  obtain ⟨C, hC, he⟩ := Finset.mem_image.mp hB
  have hC' : C ∈ edgeComponents (CornerGluing.diagramInterior (ω.compose D)) := hC
  have hcspan : (span C : ℤ) = (span Y : ℤ) := by
    have htr : span (CornerGluing.translate u C) = span C := SkewGluing.span_translate u
    rw [← htr, he, hBs]
  have hn : ω.period ≤ (span C : ℤ) := hhigh.trans_eq hcspan.symm
  have hspan := native_high_component_span hω ha hw hD hC' hn
  rw [hcspan] at hspan
  refine ⟨?_, hspan⟩
  obtain ⟨j, hj⟩ := native_high_component_start hω ha hw hD hC' hn
  have hm := minContent_translate (hω.isConnectedSkew_compose hD).2.1 u
  rw [← hu] at hm
  change CornerGluing.minContent P.cells = _ at hm
  rw [P.minContent_cells] at hm
  have hbc := minContent_translate (component_nonempty hC') u
  change minContent (CornerGluing.translate u C) = _ at hbc
  rw [he] at hbc
  have hmin := interiorBlockCells_minContent P b.val.val hb
  change minContent B = _ at hmin
  rw [originalColSplitEquiv_selected]
  exact ⟨j, by omega⟩

/-- The literal least column of each actual high selected component in the
translated original source lies on the native grid. -/
theorem native_selected_start {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) {D : Diagram} (hD : IsConnectedSkew D)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} {n : ℕ}
    (P : CornerGluing.Profile n) (hP : ∃ u, P.cells = translate u (ω.compose D))
    (hhigh : ω.period ≤ (span Y : ℤ)) (b : OriginalSelectedBlocks (hD := hY) P) :
    ∃ j : ℕ, P.zeta (originalColSplitEquiv (hD := hY) P (.inl (some b))) =
      (j : ℤ) * ω.period :=
  (native_selected_placement hω ha hw hD P hP hhigh b).1

private theorem horizontal_small_native_holes {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) {s t : ℤ} (hph : ω.HasPhases s t) :
    ω.widthZ ∈ holesB ω.case s t ∧ (0 : ℤ) ∈ holesA ω.case s t := by
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨_, hph⟩
  · have hz := (show ω.IsLegalEmpty from ⟨hω, hW⟩).width_zero
    simp [ha, holesA, holesB, hz]
  · obtain ⟨hs, hsw, ht, htw, _, _⟩ := hph
    have he : s = ω.widthZ := by omega
    have hf : t = 0 := by omega
    simp [ha, holesA, holesB, he, hf]

/-- Every actual diagonal source response cut from a horizontal EMPTY or
singleton HH chart has the native forward chart of its literal numerator.
Neither selected grid starts nor their common span congruence is assumed. -/
theorem repeated_source_native_chart_of_chart {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) {D : Diagram} (hD : IsConnectedSkew D)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ}
    (P : CornerGluing.Profile n) (hP : ∃ u, P.cells = translate u (ω.compose D))
    (hhigh : ω.period ≤ (c.top : ℤ))
    (hsel : 0 < originalSelectedCount (hD := hY) P)
    (i : Fin (originalSelectedCount (hD := hY) P + 1)) :
    let Z := (repeatedResponseNumerator c P hsel i).cells
    ∃ χ : Chart, χ.ω = ω ∧ χ.IsProperLegal ∧ χ.IsChartOf Z ∧
      χ.D.card < Z.card ∧ χ.ω.E.card < Z.card ∧ Z.card < P.cells.card := by
  have ht : (c.top : ℤ) = (span Y : ℤ) := by
    have he : (c.top : ℕ) = span Y := c.span_eq
    exact_mod_cast he
  have hy := hhigh.trans_eq ht
  let b := originalSelectedEnumeration (hD := hY) P ⟨0, hsel⟩
  obtain ⟨m, hm, hm'⟩ := (native_selected_placement hω ha hw hD P hP hy b).2
  have htop := ht.trans hm'
  have hsource := native_forward_words_of_chart hω hp hph hD hP
  obtain ⟨hB, hA⟩ := horizontal_small_native_holes hω ha hw hph
  obtain ⟨χ, hχ, _, hlegal, hchart, hout, hin, hlt⟩ :=
    repeated_source_native_chart c ω hω hp hw hph hB hA P hsel i hm hsource htop
      (native_selected_start hω ha hw hD P hP hy)
  exact ⟨χ, hχ, hlegal, hchart, hout, hin, hlt⟩

end SkewRestorationBash
