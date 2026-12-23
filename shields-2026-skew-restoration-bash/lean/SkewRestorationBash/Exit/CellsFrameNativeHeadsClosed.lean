/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeClosed
import SkewRestorationBash.Exit.CellsWindowsRotate

/-!
# The frame data with the mate's head flags derived

`mate_head_flags` derives the head flags of `H` at the first grid from the windows and the absence of
bad grids: from `singly_free_core_flags` when a child of `rotate H` starts there, and from the
double-free flags (`double_free_flags_parts`, `noBad`) when `rotate H` is free as well.  The mirror
flags of `rotate H` are the same statement for the mirror setting (`CellsSetting.rotate_mate`: half-turned
chart, source and mate), so `cells_frame_native_closed2` keeps only the windows and the two absences
of bad grids.  `cells_frame_native_closed2_rotate` is the second frame.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
/-- **The double-free head flags from the parts they use.**  The same statement as
`double_free_core_flags`, with the native read, its tables and the two gauge prefixes as separate
hypotheses instead of a frame. -/
theorem double_free_flags_parts {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (N : H8NativeRead η.width)
    (tZ : NativeZeroTable η s t N) (tO : NativeOneTable η s t N)
    (hnoBad : ∀ {k g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
      FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g)
    {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width))) :
    HeadFlagsAt H N g η.period.toNat := by
  classical
  have hF := hη.1.isConnectedSkew_compose hC
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  obtain ⟨hfF, hfFr⟩ := four_free_of_double_free hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC h1 h2 h3 h4
  have hfH : FreeAt H η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inl rfl))) h1 h2
  have hfHr : FreeAt (rotate H) η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inr rfl))) h3 h4
  have hwin := hnoBad hFT hHT hg1 hgC hfF hfFr hfH hfHr
  have hup : ∀ x y : Fin (η.width + 1), x.val ≤ y.val →
      (headWin hHT η.period.toNat η.width g - headWin hFT η.period.toNat η.width g) x y = 0 := by
    intro x y _
    rw [hwin]; simp
  obtain ⟨-, hwords⟩ := node_words_eq_of_upper hF hH hFT hHT hp0 hg1 hfit hfH hfF N.gauge gH gF hup
  have hbit := source_bit_of_free hη hph hq hC hg1 hgC hF hfF
  obtain ⟨bit, hb⟩ := h8_native_words_at_of_compiler hη hph hq hC hgC.le hbit N (fun bit => by
    cases bit
    · exact tZ
    · exact tO)
  cases bit
  · exact Or.inl (fun i => ⟨by rw [(hwords i).1]; exact (hb i).1,
      by rw [(hwords i).2]; exact (hb i).2⟩)
  · exact Or.inr (fun i => ⟨by rw [(hwords i).1]; exact (hb i).1,
      by rw [(hwords i).2]; exact (hb i).2⟩)

set_option maxHeartbeats 3200000 in
-- Both sub-cases are treated in one proof: the frame data of the source and of the mate are built once.
/-- **The head flags of `H` at the first grid, from the windows and `noBad`.**  If `H` is free at
the first grid, its closed words at the first head are the rows and columns of the zero or of the one
native table: from `singly_free_core_flags` when a child of `rotate H` starts there, and from
`double_free_flags_parts` with `noBad` when `rotate H` is free as well. -/
theorem mate_head_flags {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hnoBad : ∀ {k g : ℕ}
      (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span χ.D →
      FreeAt (χ.ω.compose χ.D) χ.ω.period.toNat χ.ω.width g →
      FreeAt (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat χ.ω.width g →
      FreeAt H χ.ω.period.toNat χ.ω.width g → FreeAt (rotate H) χ.ω.period.toNat χ.ω.width g →
      headWin hHT χ.ω.period.toNat χ.ω.width g = headWin hFT χ.ω.period.toNat χ.ω.width g) :
    MateHeadFlagsAt χ.ω χ.ω s0 t0 H := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hp : 0 < χ.ω.period.toNat := by omega
  have hspeq : span (χ.ω.compose χ.D) = span H := span_eq_of_cellSchur_eq hF hH hwhole
  obtain ⟨n', hn'⟩ : ∃ n', span (χ.ω.compose χ.D) = n' + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF; omega⟩
  have hFT := cells_top_of_span hF hn'
  have hFrT := cells_top_of_span hFr (by rw [span_rotate]; exact hn')
  have hHT := cells_top_of_span hH (by rw [← hspeq]; exact hn')
  have hHrT := cells_top_of_span hHr (by rw [span_rotate, ← hspeq]; exact hn')
  have hspC := two_le_span_of_two_le_card hD hD2
  have hfit : 1 * χ.ω.period.toNat + 0 + (χ.ω.width + 1) ≤ n' + 1 := by
    have hspc := MarkedInner.span_compose_Z hω hD
    have : (2 : ℤ) * χ.ω.period ≤ (span χ.D : ℤ) * χ.ω.period :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hspC) (by omega)
    have h4 : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
    have hpc : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg (by omega)
    have h5 : (n' : ℤ) + 1 = span (χ.ω.compose χ.D) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hn'
      simpa using this.symm
    omega
  intro hfH
  have h1 : ¬ PlacedPositiveComponent (chartBeta H) ((1 - 1) * χ.ω.period.toNat)
      ((1 - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := hfH.1.1
  have h2 : ¬ PlacedPositiveComponent (chartBeta H) (1 * χ.ω.period.toNat)
      (1 * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := by
    have h := hfH.1.2
    have e : (1 - 1) * χ.ω.period.toNat + χ.ω.period.toNat = 1 * χ.ω.period.toNat := by simp
    rw [e] at h
    exact h
  have e : ∀ i : Fin (χ.ω.width + 1), 1 * χ.ω.period.toNat + 0 + i.val =
      χ.ω.period.toNat + i.val := fun i => by omega
  by_cases hfr : FreeAt (rotate H) χ.ω.period.toNat χ.ω.width 1
  · -- both mate reads are free at the first grid
    have h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((1 - 1) * χ.ω.period.toNat)
        ((1 - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := hfr.1.1
    have h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (1 * χ.ω.period.toNat)
        (1 * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := by
      have h := hfr.1.2
      have e : (1 - 1) * χ.ω.period.toNat + χ.ω.period.toNat = 1 * χ.ω.period.toNat := by simp
      rw [e] at h
      exact h
    obtain ⟨qL, qR, hwL, hwR, AL, AR, s, t, hph, L, R, cL, cR, pL, pR, tL, oL, tR, oR, iL, iR, gL,
      gR, hT, hc, hcL, hcR, hLR, hRL, ⟨PD⟩, hYEF, hYEFr, hYDF, hYDFr⟩ :=
      cells_source_native hset hw1 hFT hFrT
    obtain ⟨hs, ht⟩ := isPhases_unique hph hph0
    subst hs ht
    obtain ⟨q₁, q₂, hw₁, hw₂, A₁, A₂, pH, pHr, hlaw, gH, gHr, -⟩ :=
      cells_mate_native_core hset hw1 hHT hHrT hFT hFrT hph PD tL tR gL gR hwin1
    have hfl := double_free_flags_parts hωn hph hq hD hD2 hdisc hne hH hwhole L tL oL hnoBad
      (g := 1) le_rfl (by omega) hFT hHT gH gL hfit h1 h2 h3 h4
    rcases hfl with h | h
    · refine Or.inl (fun i => ?_)
      have := h i
      simp only [e] at this
      exact ⟨((tL i).1.symm.trans this.1), ((tL i).2.symm.trans this.2)⟩
    · refine Or.inr (fun i => ?_)
      have := h i
      simp only [e] at this
      exact ⟨((oL i).1.symm.trans this.1), ((oL i).2.symm.trans this.2)⟩
  · -- a child of `rotate H` starts at the first grid: the mirror flags are not needed
    obtain ⟨Dc⟩ := cells_frame_core hset hw1 hph0 hwin1 (fun hf => absurd hf hfr)
    have hopp : PlacedPositiveComponent (chartBeta (rotate H)) (1 * χ.ω.period.toNat)
          (1 * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) ∨
        PlacedPositiveComponent (chartBeta (rotate H)) ((1 - 1) * χ.ω.period.toNat)
          ((1 - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := by
      by_contra hno
      push_neg at hno
      exact hfr (freeAt_of_no_start hω hq hD hD2 hdisc hne hH hwhole le_rfl
        (by omega) (Or.inr (Or.inr (Or.inr rfl))) hno.2 hno.1)
    obtain ⟨-, hfl⟩ := singly_free_core_flags hωn hph0 hq hD hD2 hdisc hne hH hwhole Dc
      (g := 1) le_rfl (by omega) hFT hFrT hHT hHrT hfit h1 h2 hopp
    rcases hfl with h | h
    · refine Or.inl (fun i => ?_)
      have := h i
      simp only [e] at this
      exact ⟨((Dc.tableZ i).1.symm.trans this.1), ((Dc.tableZ i).2.symm.trans this.2)⟩
    · refine Or.inr (fun i => ?_)
      have := h i
      simp only [e] at this
      exact ⟨((Dc.tableO i).1.symm.trans this.1), ((Dc.tableO i).2.symm.trans this.2)⟩

/-- **The absence of a bad grid** for the frame of the mark `η` with outer `C` and mate `H`: at a grid
free in the four reads, the mate's head window is the source's. -/
def NoBadAt (η : MarkedInner) (C H : Diagram) : Prop :=
  ∀ {k g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g

/-- The head flags are the same for a mark with the same period and width. -/
theorem MateHeadFlagsAt.congr {η η' ω : MarkedInner} {s t : ℤ} {X : Diagram}
    (hp : η'.period = η.period) (hw : η'.width = η.width) (h : MateHeadFlagsAt η' ω s t X) :
    MateHeadFlagsAt η ω s t X := by
  unfold MateHeadFlagsAt at h ⊢
  rw [hp, hw] at h
  exact h

/-- **The half-turned mate has the windows of the half-turned mark.** -/
theorem mate_windows_rotate {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.width := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  obtain ⟨YH0, hYH0, -, hYH0span, -, -, -, -, hallH, -⟩ :=
    pure_cell_synchronization_of_discrete hω hq hD hD2 hdisc hne hH hwhole.symm
  obtain ⟨YH1, hYH1, -, hYH1sp, hMH1⟩ := hwin1
  have hwinH := windows_all_of_one hH hYH1
    (fun W hW hsp => (hallH W hW hsp).trans (hallH YH1 hYH1 hYH1sp).symm) hMH1
  have hwinHr := windows_comps_rotate hH hwinH
  have hYH0c : IsConnectedSkew YH0 :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYH0
  have hYstar : SkewGluing.translate (-SkewGluing.eCell) (SkewGluing.rotate YH0) ∈
      edgeComponents (SkewRibbonPeriod.interior (rotate H)) := by
    rw [interior_rotate_shift, SkewGluing.edgeComponents_translate,
      SkewGluing.edgeComponents_rotate]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨YH0, hYH0, rfl⟩, rfl⟩
  have hYstarc : IsConnectedSkew (SkewGluing.translate (-SkewGluing.eCell)
      (SkewGluing.rotate YH0)) :=
    isConnectedSkew_translate _ (isConnectedSkew_rotate hYH0c)
  have hsp : χ.ω.period.toNat ≤ span (SkewGluing.translate (-SkewGluing.eCell)
      (SkewGluing.rotate YH0)) := by
    rw [span_translate, span_rotate]; omega
  have M := hwinHr _ hYstar hYstarc hsp
  rw [MarkedInner.width_rotate] at M
  exact ⟨_, hYstar, hYstarc, hsp, M⟩

/-- **The mirror setting.**  A pure-cell setting gives one with the half-turned chart, the
half-turned source and the half-turned mate. -/
theorem CellsSetting.rotate_mate {n : ℕ} {F H : Diagram} {χ : Chart} (h : CellsSetting n F H χ) :
    CellsSetting n (SkewGluing.rotate F) (SkewGluing.rotate H) χ.rotate := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := id h
  obtain ⟨h1, -, h3, h4, h5⟩ := h.rotate
  exact ⟨h1, isConnectedSkew_rotate hH, (cellSchur_rotate F).trans (hs.trans (cellSchur_rotate H).symm),
    h4, h5⟩

set_option maxHeartbeats 3200000 in
-- The mirror flags are the head flags of the mirror setting.
/-- **The native data of the first frame, with `first` and the mate's head flags derived.**  Of the
hypotheses of `cells_frame_native_firsts` only the windows and the absence of bad grids remain, the
latter for the frame and for the mirror frame (half-turned chart, mate `rotate H`). -/
theorem cells_frame_native_closed2 {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hnoBad : NoBadAt χ.ω χ.D H) (hnoBadM : NoBadAt χ.rotate.ω χ.rotate.D (rotate H)) :
    Nonempty (CellsFrameNative χ.ω s0 t0 χ.D H) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hph' : χ.rotate.ω.IsPhases (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) :=
    hωn.isPhases_rotate hph0
  have hw1' : 1 ≤ χ.rotate.ω.width := by
    change 1 ≤ χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hw1
  have hwin' : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y ∧
      χ.rotate.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.rotate.ω.E) (SkewGluing.normalize Y) 0
        (span χ.rotate.ω.E) χ.rotate.ω.width := by
    obtain ⟨Y, hY, hYc, hsp, hM⟩ := mate_windows_rotate hset hw1 hwin1
    exact ⟨Y, hY, hYc, by
      change χ.ω.rotate.period.toNat ≤ span Y; rw [MarkedInner.period_rotate]; exact hsp, by
      change MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.rotate.width
      rw [MarkedInner.width_rotate]; exact hM⟩
  have hHr := mate_head_flags hset.rotate_mate hw1' hph' hwin' hnoBadM
  exact cells_frame_native_firsts hset hw1 hph0 hwin1
    (mate_head_flags hset hw1 hph0 hwin1 hnoBad)
    (MateHeadFlagsAt.congr (MarkedInner.period_rotate χ.ω) (MarkedInner.width_rotate χ.ω) hHr)
    hnoBad

set_option maxHeartbeats 3200000 in
-- The rotated setting is unfolded against the first frame.
/-- **The second frame, with `first` and the mate's head flags derived**: `cells_frame_native_closed2`
for the half-turned setting.  The windows are those of the half-turned mark, and the absence of bad
grids is that of the half-turned frame and of its mirror. -/
theorem cells_frame_native_closed2_rotate {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin2 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.width)
    (hnoBad : NoBadAt χ.rotate.ω χ.rotate.D H)
    (hnoBadM : NoBadAt χ.rotate.rotate.ω χ.rotate.rotate.D (rotate H)) :
    Nonempty (CellsFrameNative χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate χ.D) H) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hph' : χ.rotate.ω.IsPhases (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) :=
    hωn.isPhases_rotate hph0
  have hw1' : 1 ≤ χ.rotate.ω.width := by
    change 1 ≤ χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hw1
  have hwin' : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.rotate.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.rotate.ω.E) (SkewGluing.normalize Y) 0
        (span χ.rotate.ω.E) χ.rotate.ω.width := by
    obtain ⟨Y, hY, hYc, hsp, hM⟩ := hwin2
    exact ⟨Y, hY, hYc, by
      change χ.ω.rotate.period.toNat ≤ span Y; rw [MarkedInner.period_rotate]; exact hsp, by
      change MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.rotate.width
      rw [MarkedInner.width_rotate]; exact hM⟩
  exact cells_frame_native_closed2 hset.rotate hw1' hph' hwin' hnoBad hnoBadM

end SkewRestorationBash
