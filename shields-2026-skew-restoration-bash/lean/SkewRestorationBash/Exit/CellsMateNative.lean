/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSettingNative
import SkewRestorationBash.Exit.CellsEntranceChart

/-!
# The mate half of the native data of the pure-cell setting

`placed_of_interior_component`: a component of the interior of a connected skew diagram is a maximal
run of height at least two, so it is a placed component of the diagram and of its half-turn.
`cells_mate_native_core`: the mate reads `H`, `rotate H` in the frame where a high interior
component shares the end windows of the mark `χ.ω`.  `cells_mate_native`: the two frames of the admission, the
second being the first for `rotate H`; it is the companion of `cells_source_native`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)

/-- In a skew diagram, cells at consecutive contents are joined by a chain inside the diagram. -/
theorem reach_of_consecutive_content {S : Diagram} (hS : SkewGluing.IsSkew S) {x y : ℤ × ℤ}
    (hx : x ∈ S) (hy : y ∈ S) (h : content y = content x + 1) : DiagReach S x y := by
  obtain ⟨i1, j1⟩ := x
  obtain ⟨i2, j2⟩ := y
  simp only [content] at h
  by_cases h1 : i1 ≤ i2 ∧ j1 ≤ j2
  · exact hS.reach_rect hx hy h1.1 h1.2 (i := i2) (j := j2) h1.1 le_rfl h1.2 le_rfl
  · by_cases h2 : i2 ≤ i1 ∧ j2 ≤ j1
    · exact (hS.reach_rect hy hx h2.1 h2.2 (i := i1) (j := j1) h2.1 le_rfl h2.2 le_rfl).symm
    · exfalso
      omega

/-- A cell of a skew diagram at a content adjacent to a content of a component lies in that
component. -/
theorem mem_component_of_adjacent_content {S Y : Diagram} (hS : SkewGluing.IsSkew S)
    (hY : Y ∈ edgeComponents S) {u v : ℤ × ℤ} (hu : u ∈ S) (hv : v ∈ Y)
    (h : content v = content u + 1 ∨ content u = content v + 1) : u ∈ Y := by
  have hvS : v ∈ S := component_subset hY hv
  rcases h with h | h
  · have := reach_of_consecutive_content hS hu hvS h
    exact mem_component_of_reach hY hv this.symm
  · have := reach_of_consecutive_content hS hvS hu h
    exact mem_component_of_reach hY hv this

/-- **A high interior component is placed in the beta diagram of the read, and its half-turn in
that of the half-turn.**  The contents of a component of the interior of a connected skew diagram
form a maximal run of height at least two, so the heights of the word are one just outside it. -/
theorem placed_of_interior_component {H : Diagram} (hH : IsConnectedSkew H) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior H)) :
    ∃ q q' : ℕ, 1 ≤ q ∧ 1 ≤ q' ∧ q' + q + span Y = span H ∧
      PlacedPositiveComponent (chartBeta H) q (q + span Y) ∧
      PlacedPositiveComponent (chartBeta (rotate H)) q' (q' + span Y) := by
  have hsk : SkewGluing.IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  have hYc : IsConnectedSkew Y := isConnectedSkew_component hsk hY
  have hYsub : Y ⊆ interior H := component_subset hY
  have hspY := span_pos hYc
  have hspH := span_pos hH
  have hsY := span_eq_of_isConnectedSkew hYc
  have hsH := span_eq_of_isConnectedSkew hH
  have hmcY : ∀ {j : ℤ}, j ∈ contents Y ↔ minContent Y ≤ j ∧ j ≤ maxContent Y :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hYc).mem_contents_iff (k := j)
  have hmcH : ∀ {j : ℤ}, j ∈ contents H ↔ minContent H ≤ j ∧ j ≤ maxContent H :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff (k := j)
  have cellY : ∀ c : ℤ, minContent Y ≤ c → c ≤ maxContent Y → ∃ y ∈ Y, content y = c := by
    intro c h1 h2
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (hmcY.mpr ⟨h1, h2⟩)
    exact ⟨y, hy, hyc⟩
  obtain ⟨ya, hya, hyac⟩ := cellY _ le_rfl (by have := span_pos hYc; omega)
  obtain ⟨yb, hyb, hybc⟩ := cellY (maxContent Y) (by omega) le_rfl
  have hyaH := content_mem_contents (Finset.mem_filter.mp (hYsub hya)).1
  have hybH := content_mem_contents (Finset.mem_filter.mp (hYsub hyb)).1
  rw [hyac] at hyaH
  rw [hybc] at hybH
  have ha1 := (hmcH.mp hyaH).1
  have hb2 := (hmcH.mp hybH).2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = minContent Y - minContent H :=
    ⟨(minContent Y - minContent H).toNat, by omega⟩
  have hS : ((span Y : ℕ) : ℤ) = maxContent Y - minContent Y + 1 := hsY
  have hlast : hwd H ((span H : ℤ) - 1) = 1 := by
    have s1 := hwd_succ H (k := (span H : ℤ) - 1) (by omega)
    rw [show (span H : ℤ) - 1 + 1 = span H by ring, hwd_span hH, Yw_span (by omega),
      Xw_span (by omega)] at s1
    omega
  -- heights at least two over the component
  have hhigh : ∀ k : ℕ, q ≤ k → k < q + span Y → 2 ≤ hwd H (k : ℤ) := by
    intro k hk1 hk2
    obtain ⟨y, hy, hyc⟩ := cellY (minContent H + k) (by omega) (by omega)
    rw [hwd_eq_height hH (by omega) (by omega), ← hyc]
    exact SkewRibbonPeriod.height_ge_two_of_interior (hYsub hy)
  have hq1 : 1 ≤ q := by
    by_contra h
    have h0 : q = 0 := by omega
    have := hhigh 0 (by omega) (by omega)
    rw [Nat.cast_zero, hwd_zero] at this
    omega
  have hqS : q + span Y + 1 ≤ span H := by
    by_contra h
    have h2 : q + span Y = span H := by
      have : ((span H : ℕ) : ℤ) = maxContent H - minContent H + 1 := hsH
      omega
    have := hhigh (span H - 1) (by omega) (by omega)
    have e : ((span H - 1 : ℕ) : ℤ) = (span H : ℤ) - 1 := by omega
    rw [e, hlast] at this
    omega
  -- height one just outside
  have h0 : hwd H ((q - 1 : ℕ) : ℤ) = 1 := by
    have hp := hwd_pos hH (k := ((q - 1 : ℕ) : ℤ)) (by omega) (by omega)
    by_contra hne
    have h2 : 2 ≤ hwd H ((q - 1 : ℕ) : ℤ) := by omega
    rw [hwd_eq_height hH (by omega) (by omega)] at h2
    obtain ⟨u, hu, huc⟩ := SkewRibbonPeriod.exists_interior_of_height hH.1
      (hmcH.mpr ⟨by omega, by omega⟩) h2
    have huY := mem_component_of_adjacent_content hsk hY hu hya (Or.inl (by omega))
    have := minContent_le (content_mem_contents huY)
    omega
  have h1 : hwd H ((q + span Y : ℕ) : ℤ) = 1 := by
    have hp := hwd_pos hH (k := ((q + span Y : ℕ) : ℤ)) (by omega) (by omega)
    by_contra hne
    have h2 : 2 ≤ hwd H ((q + span Y : ℕ) : ℤ) := by omega
    rw [hwd_eq_height hH (by omega) (by omega)] at h2
    obtain ⟨u, hu, huc⟩ := SkewRibbonPeriod.exists_interior_of_height hH.1
      (hmcH.mpr ⟨by omega, by omega⟩) h2
    have huY := mem_component_of_adjacent_content hsk hY hu hyb (Or.inr (by omega))
    have := le_maxContent (content_mem_contents huY)
    omega
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q' + q + span Y = span H := ⟨span H - q - span Y, by omega⟩
  have hR := isConnectedSkew_rotate hH
  have hspR : span (rotate H) = span H := span_rotate
  refine ⟨q, q', hq1, by omega, hq', placed_of_heights hH hq1 (by omega) (by omega) h0 h1 hhigh, ?_⟩
  refine placed_of_heights hR (by omega) (by omega) (by rw [hspR]; omega) ?_ ?_ ?_
  · rw [hwd_rotate hH (by omega) (by omega)]
    rw [show (span H : ℤ) - 1 - ((q' - 1 : ℕ) : ℤ) = ((q + span Y : ℕ) : ℤ) by omega]
    exact h1
  · rw [hwd_rotate hH (by omega) (by omega)]
    rw [show (span H : ℤ) - 1 - ((q' + span Y : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) + 0 by omega]
    simpa using h0
  · intro c hc1 hc2
    rw [hwd_rotate hH (by omega) (by omega)]
    have := hhigh (span H - 1 - c) (by omega) (by omega)
    rw [show (span H : ℤ) - 1 - (c : ℤ) = ((span H - 1 - c : ℕ) : ℤ) by omega]
    exact this

/-- **The native data of a pair of mate reads.**  The reads `D₁` (the frame of the mark `η`) and
`D₂` (the frame of its half-turn) are occupied at their own grids `q₁`, `q₂` with receipts; replacing the
initial blocks of the native reads `L`, `R` by the windows of the receipts keeps the pair laws; the
gauges of `L`, `R` agree with the caps of the two reads on `[0, w]`; and every high interior
component of the reads has the head words and coframe prefix of the mark, resp. its half-turn. -/
def MateNative (η : MarkedInner) {m : ℕ} (D₁ D₂ : Diagram)
    (h₁ : (cellProfile D₁).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (h₂ : (cellProfile D₂).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (L R : H8NativeRead η.width) (T : PowerSeries CohField) (c : CohField) : Prop :=
  ∃ (q₁ q₂ : ℕ) (hw₁ : q₁ + ((η.period.toNat + η.width) + 1) ≤ m + 1)
    (hw₂ : q₂ + ((η.period.toNat + η.width) + 1) ≤ m + 1)
    (A₁ : CentralOccupiedGridReceipt η (c := q₁) (l := η.width + 1) h₁ hw₁)
    (A₂ : CentralOccupiedGridReceipt η (c := q₂) (l := η.width + 1) h₂ hw₂),
    PlacedPositiveComponent (chartBeta D₁) q₁ (q₁ + (η.period.toNat + η.width)) ∧
    PlacedPositiveComponent (chartBeta D₂) q₂ (q₂ + (η.period.toNat + η.width)) ∧
    H8NativePairLaws (η.period.toNat + η.width)
      (nativeWithInitial L (A₁.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))))
      (nativeWithInitial R (A₂.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))))
      T c c ∧
    (∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D₁).2 h₁).coefficients k =
      PowerSeries.coeff k (L.gauge : PowerSeries CohField)) ∧
    (∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D₂).2 h₂).coefficients k =
      PowerSeries.coeff k (R.gauge : PowerSeries CohField)) ∧
    (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D₁), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ →
        Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x) ∧
    (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D₂), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ →
        Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x) ∧
    (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D₁), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe D₁).coeff k = (cellPhysicalCoframe Y).coeff k) ∧
    (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D₂), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe D₂).coeff k = (cellPhysicalCoframe Y).coeff k)

theorem MateNative.of_eq_right {η : MarkedInner} {m : ℕ} {D₁ D₂ D₂' : Diagram}
    {h₁ : (cellProfile D₁).2.xi 0 = ((m + 1 : ℕ) : ℤ)}
    {h₂ : (cellProfile D₂).2.xi 0 = ((m + 1 : ℕ) : ℤ)}
    {h₂' : (cellProfile D₂').2.xi 0 = ((m + 1 : ℕ) : ℤ)}
    {L R : H8NativeRead η.width} {T : PowerSeries CohField} {c : CohField} (e : D₂ = D₂')
    (h : MateNative η D₁ D₂ h₁ h₂ L R T c) : MateNative η D₁ D₂' h₁ h₂' L R T c := by
  subst e
  exact h

set_option maxHeartbeats 3200000 in
-- The proof assembles the windows, the word and coframe facts and the receipts of both mate reads.
theorem cells_mate_native_core {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {m : ℕ}
    (hHT : (cellProfile H).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    {n' : ℕ} (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {L R : H8NativeRead χ.ω.width} {T : PowerSeries CohField}
    (DN : PairBoardDataCorner (χ.ω.period.toNat + χ.ω.width) χ.ω.width L R T)
    (tL : NativeZeroTable χ.ω s t L)
    (tR : NativeZeroTable χ.ω.rotate (χ.ω.widthZ - t) (χ.ω.widthZ - s) R)
    (gL : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hFT).coefficients k =
        PowerSeries.coeff k (L.gauge : PowerSeries CohField))
    (gR : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 hFrT).coefficients k =
        PowerSeries.coeff k (R.gauge : PowerSeries CohField))
    (hwinH1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    MateNative χ.ω H (rotate H) hHT hHrT L R T (-DN.χ⁻¹ - DN.z) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hp : 0 < χ.ω.period.toNat := by omega
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h : (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1.2
    omega
  have hE : IsConnectedSkew χ.ω.E := hωn.1.1.1
  have hEr : IsConnectedSkew χ.ω.rotate.E := isConnectedSkew_rotate hE
  have hlegr : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have hspH : (span H : ℤ) = ((m + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT
  have hspF : (span (χ.ω.compose χ.D) : ℤ) = ((n' + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT
  have hspeq : span (χ.ω.compose χ.D) = span H := span_eq_of_cellSchur_eq hF hH hwhole
  have hspC : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hD2
  have hspc := MarkedInner.span_compose_Z hω hD
  have hwn' : χ.ω.width ≤ n' := by
    have : (2 : ℤ) * χ.ω.period ≤ (span χ.D : ℤ) * χ.ω.period :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hspC) (by omega)
    have h4 : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
    have h5 : (n' : ℤ) + 1 = span (χ.ω.compose χ.D) := by rw [hspF]; push_cast; ring
    omega
  have hwn : χ.ω.width ≤ m := by
    have : (m : ℤ) = n' := by
      have := hspeq
      have h5 : (m : ℤ) + 1 = span H := by rw [hspH]; push_cast; ring
      have h6 : (n' : ℤ) + 1 = span (χ.ω.compose χ.D) := by rw [hspF]; push_cast; ring
      rw [this] at h6
      omega
    omega
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hwholeH : cellSchur H = cellSchur (χ.ω.compose χ.D) := hwhole.symm
  obtain ⟨YH0, hYH0, -, hYH0span, hcutL, hcutR, hyL, hyR, hallH, -⟩ :=
    pure_cell_synchronization_of_discrete hω hq hD hD2 hdisc hne hH hwholeH
  obtain ⟨YH1, hYH1, -, hYH1sp, hMH1⟩ := hwinH1
  have hwinH := windows_all_of_one hH hYH1
    (fun W hW hsp => (hallH W hW hsp).trans (hallH YH1 hYH1 hYH1sp).symm) hMH1
  have hwinHr := windows_comps_rotate hH hwinH
  have hYH0c : IsConnectedSkew YH0 :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYH0
  obtain ⟨hpH, -, -⟩ := pure_cell_original_end_heights hω hq hD (two_le_span_of_two_le_card hD hD2)
    hH hwholeH
  have hlcut : HasPhysicalSquareCutBefore H χ.ω.period.toNat :=
    nativeCut_of_hwd_pred hH hp hpH hcutL
  have hrcut : HasPhysicalSquareCutBefore (rotate H) χ.ω.period.toNat :=
    nativeCut_of_hwd_pred hHr hp (by rwa [span_rotate]) hcutR
  have hsyncH : ∀ k ≤ χ.ω.width,
      (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe χ.ω.E).coeff k := by
    intro k hk
    have h1 := physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hlcut
      (show k < χ.ω.period.toNat by omega)
    have h2 := hyL k (show k < χ.ω.period.toNat by omega)
    have h3 := (component_coframe_of_windows hω (hwinH YH0 hYH0 hYH0c (by omega)) k hk).1
    exact h1.trans (h2.symm.trans h3)
  have hsyncHr : ∀ k ≤ χ.ω.width,
      (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe (rotate χ.ω.E)).coeff k := by
    intro k hk
    have h1 := physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hrcut
      (show k < χ.ω.period.toNat by omega)
    have h2 := hyR k (show k < χ.ω.period.toNat by omega)
    have h3 := (component_coframe_of_windows hω (hwinH YH0 hYH0 hYH0c (by omega)) k hk).2
    exact h1.trans (h2.symm.trans h3)
  have hYEH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.widthZ →
        Xw Y x = Xw χ.ω.E x ∧ Yw Y x = Yw χ.ω.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hE hYc (hwinH Y hY hYc hsp) h0 h1
  have hYEHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.rotate.widthZ →
        Xw Y x = Xw χ.ω.rotate.E x ∧ Yw Y x = Yw χ.ω.rotate.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hEr hYc (hwinHr Y hY hYc hsp) h0 h1
  have hYDH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ k ≤ χ.ω.width,
        (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hsyncH k hk).trans
      (component_coframe_of_windows hω (hwinH Y hY hYc hsp) k hk).1.symm
  have hYDHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ k ≤ χ.ω.width,
        (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hsyncHr k hk).trans
      (by
        have := (component_coframe_of_windows hlegr (hwinHr Y hY hYc hsp) k (by omega)).1
        exact this.symm)
  have hFpre := fun k (hk : k ≤ χ.ω.width) => compose_coframe_prefix hω hq hD (k := k) (by omega)
  have gH : ∀ k ≤ χ.ω.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (L.gauge : PowerSeries CohField) := by
    intro k hk
    rw [← gL k hk, whole_cap_coefficients_eq hHT, whole_cap_coefficients_eq hFT,
      cells_creation_coeff_eq_cellCoframe hH hHT hwn hk,
      cells_creation_coeff_eq_cellCoframe hF hFT hwn' hk, hsyncH k hk, (hFpre k hk).1]
  have gHr : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
        PowerSeries.coeff k (R.gauge : PowerSeries CohField) := by
    intro k hk
    rw [← gR k hk, whole_cap_coefficients_eq hHrT, whole_cap_coefficients_eq hFrT,
      cells_creation_coeff_eq_cellCoframe hHr hHrT hwn hk,
      cells_creation_coeff_eq_cellCoframe (isConnectedSkew_rotate hF) hFrT hwn' hk,
      hsyncHr k hk, (hFpre k hk).2]
  -- placement and receipts of the mate reads
  obtain ⟨qH, qHr, hqH, hqHr, hsum, pH, pHr⟩ := placed_of_interior_component hH hYH0
  rw [hYH0span] at pH pHr
  obtain ⟨-, hwH, ⟨AH⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc hne
    hH hwholeH hHT (Or.inl rfl) pH
  obtain ⟨-, hwHr, ⟨AHr⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc hne
    hHr ((cellSchur_rotate H).trans hwholeH) hHrT (Or.inl rfl) pHr
  obtain ⟨IL, IR, hIL, hIR, hlaw⟩ := mate_pair_laws_of_exit_at hωn hph DN tL tR hH hHT hHrT hp
    hwH hwHr AH AHr gH gHr hYEH hYEHr hYDH hYDHr
  have hIL' : AH.cell.window.proper.submatrix
      (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
      (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1)) = IL :=
    hIL
  have hIR' : AHr.cell.window.proper.submatrix
      (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
      (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1)) = IR :=
    hIR
  refine ⟨qH, qHr, hwH, hwHr, AH, AHr, pH, pHr, ?_, gH, gHr, hYEH, hYEHr, hYDH, hYDHr⟩
  rw [hIL', hIR']
  exact hlaw

set_option maxHeartbeats 3200000 in
-- The proof applies the core to `H` or to `rotate H` after identifying the frame.
/-- **The mate half of the native data of a pure-cell setting.**  The mate reads `H`, `rotate H` are
occupied at their own first grids, and their high interior components carry the head words of the
mark `χ.ω` or of its half-turn: the two frames of the admission.  In the first frame `H` pairs with
the source's `L` and `rotate H` with `R`; in the second, `rotate H` pairs with `L` and `H` with `R`.
In either frame the pair laws with the initial blocks replaced by the windows of the mate's own
receipts, the gauge prefixes, and the word and coframe facts of the high components hold. -/
theorem cells_mate_native {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {m : ℕ}
    (hHT : (cellProfile H).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    {n' : ℕ} (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {L R : H8NativeRead χ.ω.width} {T : PowerSeries CohField}
    (DN : PairBoardDataCorner (χ.ω.period.toNat + χ.ω.width) χ.ω.width L R T)
    (tL : NativeZeroTable χ.ω s t L)
    (tR : NativeZeroTable χ.ω.rotate (χ.ω.widthZ - t) (χ.ω.widthZ - s) R)
    (gL : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hFT).coefficients k =
        PowerSeries.coeff k (L.gauge : PowerSeries CohField))
    (gR : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 hFrT).coefficients k =
        PowerSeries.coeff k (R.gauge : PowerSeries CohField)) :
    MateNative χ.ω H (rotate H) hHT hHrT L R T (-DN.χ⁻¹ - DN.z) ∨
      MateNative χ.ω (rotate H) H hHrT hHT L R T (-DN.χ⁻¹ - DN.z) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  obtain ⟨hχ, -, hs, hn, hk⟩ := id hset
  obtain ⟨YH0, hYH0, hYH0s, hYH0span, -⟩ := pure_cell_synchronization_of_discrete hω hq hD hD2
    hdisc hne hH hwhole.symm
  have hYc : IsConnectedSkew YH0 :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYH0
  have hhigh : χ.ω.period.toNat ≤ span YH0 := component_high_of_schur hω hYc hYH0s
  rcases admission_windows_dichotomy hJ hχ hn hYc hYH0s.symm hw1 with M | M
  · left
    exact cells_mate_native_core hset hw1 hHT hHrT hFT hFrT hph DN tL tR gL gR
      ⟨YH0, hYH0, hYc, hhigh, M⟩
  · right
    have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
    have hset2 : CellsSetting n F (rotate H) χ :=
      ⟨hχ, hHr, hs.trans (cellSchur_rotate H).symm, hn, hk⟩
    have hHrrT : (cellProfile (rotate (rotate H))).2.xi 0 = ((m + 1 : ℕ) : ℤ) := by
      rw [SkewGluing.rotate_rotate]; exact hHT
    have hYstar : SkewGluing.translate (-SkewGluing.eCell) (SkewGluing.rotate YH0) ∈
        edgeComponents (SkewRibbonPeriod.interior (rotate H)) := by
      rw [interior_rotate_shift, SkewGluing.edgeComponents_translate,
        SkewGluing.edgeComponents_rotate]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨YH0, hYH0, rfl⟩, rfl⟩
    have hYstarc : IsConnectedSkew (SkewGluing.translate (-SkewGluing.eCell)
        (SkewGluing.rotate YH0)) :=
      isConnectedSkew_translate _ (isConnectedSkew_rotate hYc)
    have hn' : SkewGluing.normalize (SkewGluing.translate (-SkewGluing.eCell)
        (SkewGluing.rotate YH0)) = SkewGluing.normalize (SkewGluing.rotate YH0) :=
      SkewGluing.normalize_translate (hYc.2.1.image _) _
    have hmain := cells_mate_native_core hset2 hw1 hHrT hHrrT hFT hFrT hph DN tL tR gL gR
      ⟨_, hYstar, hYstarc, by rw [span_translate, span_rotate]; exact hhigh, by rw [hn']; exact M⟩
    exact MateNative.of_eq_right (SkewGluing.rotate_rotate) hmain

end SkewRestorationBash
