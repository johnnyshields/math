/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSettingSupplyW2c
import SkewRestorationBash.Exit.CellsPoleLocation
import SkewRestorationBash.Exit.CellsFrameData

/-!
# The flags at the grids with a source bit one, from the frame

`bit_one_flags_of_frame` gives the head flags of the mate at a four-free grid with a source bit one
from the frame data `CellsFrameNativeCore2` alone: the tables, the pair data and the gauge prefix
of the four reads.  That core is built from the setting and the end windows of the mate's component
without the `first` field of any read, so it does not depend on the absence of bad grids.
`cells_frame_core2` builds it, `noBadOneAt'_of_core2` and `noBadOneAt1_of_core2` read the flags in
the words of the native tables, and `noBadOne_supply` gives `NoBadOneAt'` for the frame, its
mirror and the second frame.  What remains of the supply of the pure-cell exit is
`CellsNoBadZeroSupply`, the run theorem at the grids where both source bits are zero.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

set_option maxHeartbeats 6400000 in
-- The proof assembles the tables and the gauge prefixes of the four reads of the frame.
/-- **The native data of the first frame of a pure-cell setting, gauge prefixes only.**  The tables,
the pair data, the pair laws and the `gauge` field of the four reads are produced from
`cells_source_native` and `cells_mate_native_core`, in the frame where a high component of `H`
shares the end windows of the mark.  No `first` field and no absence of bad grids is consumed. -/
theorem cells_frame_core2 {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    Nonempty (CellsFrameNativeCore2 χ.ω s0 t0 χ.D H) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hspeq : span (χ.ω.compose χ.D) = span H := span_eq_of_cellSchur_eq hF hH hwhole
  have hspF := span_pos hF
  obtain ⟨n', hn'⟩ : ∃ n', span (χ.ω.compose χ.D) = n' + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by omega⟩
  have hFT := cells_top_of_span hF hn'
  have hFrT := cells_top_of_span hFr (by rw [span_rotate]; exact hn')
  have hHT := cells_top_of_span hH (by rw [← hspeq]; exact hn')
  have hHrT := cells_top_of_span hHr (by rw [span_rotate, ← hspeq]; exact hn')
  obtain ⟨qL, qR, hwL, hwR, AL, AR, s, t, hph, L, R, cL, cR, pL, pR, tL, oL, tR, oR, iL, iR, gL, gR,
    hT, hc, hcL, hcR, hLR, hRL, ⟨PD⟩, hYEF, hYEFr, hYDF, hYDFr⟩ :=
    cells_source_native hset hw1 hFT hFrT
  obtain ⟨hs, ht⟩ := isPhases_unique hph hph0
  subst hs ht
  have hmate := cells_mate_native_core hset hw1 hHT hHrT hFT hFrT hph PD tL tR gL gR hwin1
  obtain ⟨q₁, q₂, hw₁, hw₂, A₁, A₂, pH, pHr, hlaw, gH, gHr, hYEH, hYEHr, hYDH, hYDHr⟩ := hmate
  have hcN : (-PD.χ⁻¹ - PD.z) ≠ 0 :=
    native_gap_scalar_ne_zero hωn hph rfl L tL oL _ PD.laws.left_gap
  have lowF : ∀ {k : ℕ} (ht : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat :=
    fun ht j hj => cells_setting_low_letters hset (Or.inl rfl) ht j hj
  have lowH : ∀ {k : ℕ} (ht : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile H).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat :=
    fun ht j hj => cells_setting_low_letters hset (Or.inr (Or.inl rfl)) ht j hj
  have lowFr : ∀ {k : ℕ} (ht : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 =
        ((k + 1 : ℕ) : ℤ)), ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat :=
    fun ht j hj => cells_setting_low_letters hset (Or.inr (Or.inr (Or.inl rfl))) ht j hj
  have lowHr : ∀ {k : ℕ} (ht : (cellProfile (rotate H)).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile (rotate H)).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat :=
    fun ht j hj => cells_setting_low_letters hset (Or.inr (Or.inr (Or.inr rfl))) ht j hj
  have gaugeF : ∀ {k : ℕ} (ht : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      (∀ j ≤ χ.ω.width, (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 ht).coefficients
          j = PowerSeries.coeff j (L.gauge : PowerSeries CohField)) ∧
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat := by
    intro k ht
    have e := top_nat_unique ht hFT
    subst e
    exact ⟨gL, lowF ht⟩
  have gaugeH : ∀ {k : ℕ} (ht : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      (∀ j ≤ χ.ω.width, (wholePhysicalCoframeCap (cellProfile H).2 ht).coefficients j =
          PowerSeries.coeff j (L.gauge : PowerSeries CohField)) ∧
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile H).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat := by
    intro k ht
    have e := top_nat_unique ht hHT
    subst e
    exact ⟨gH, lowH ht⟩
  have gaugeFr : ∀ {k : ℕ} (ht : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 =
        ((k + 1 : ℕ) : ℤ)),
      (∀ j ≤ χ.ω.width,
        (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 ht).coefficients j =
          PowerSeries.coeff j (R.gauge : PowerSeries CohField)) ∧
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat := by
    intro k ht
    have e := top_nat_unique ht hFrT
    subst e
    exact ⟨gR, lowFr ht⟩
  have gaugeHr : ∀ {k : ℕ} (ht : (cellProfile (rotate H)).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      (∀ j ≤ χ.ω.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 ht).coefficients j =
          PowerSeries.coeff j (R.gauge : PowerSeries CohField)) ∧
      ∀ j < χ.ω.period.toNat,
        (wholePhysicalCoframeCap (cellProfile (rotate H)).2 ht).coefficients j ∈
          letterField χ.ω.period.toNat := by
    intro k ht
    have e := top_nat_unique ht hHrT
    subst e
    exact ⟨gHr, lowHr ht⟩
  exact ⟨⟨L, R, -PD.χ⁻¹ - PD.z, -PD.χ⁻¹ - PD.z, hcN, PD.laws, tL, oL, tR, oR, PD, PD.swap,
    ⟨gaugeF⟩, ⟨gaugeH⟩, ⟨gaugeFr⟩, ⟨gaugeHr⟩⟩⟩

/-- **The flags at the grids with a source bit one, in the words of the native tables, from the
frame data.**  The head flags of `bit_one_flags_of_frame` are the rows and columns of the native
tables of `η` at `(s, t)`. -/
theorem noBadOneAt'_of_core2 {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H) (D : CellsFrameNativeCore2 η s t C H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) : NoBadOneAt' η s t C H := by
  intro k g hFT hHT hg hgC hf1 hf2 hf3 hf4 hbit
  have h := bit_one_flags_of_frame hη hph hq hw1 hC hH D hwhole hFT hHT hg hgC hf1 hf2 hf3 hf4
    hbit
  rcases h with h | h
  · exact Or.inl fun i =>
      ⟨(D.tableZ i).1.symm.trans (h i).1, (D.tableZ i).2.symm.trans (h i).2⟩
  · exact Or.inr fun i =>
      ⟨(D.tableO i).1.symm.trans (h i).1, (D.tableO i).2.symm.trans (h i).2⟩

/-- **The first-grid flags with a source bit one, from the frame data.**  `NoBadOneAt1` is
`noBadOneAt'_of_core2` at the grid one with the source's own bit. -/
theorem noBadOneAt1_of_core2 {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H) (D : CellsFrameNativeCore2 η s t C H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) : NoBadOneAt1 η s t C H := by
  intro k hFT hHT hsp hf1 hf2 hf3 hf4 hbit
  have h := bit_one_flags_of_frame hη hph hq hw1 hC hH D hwhole (g := 1) hFT hHT le_rfl hsp hf1 hf2
    hf3 hf4 (Or.inl hbit)
  rcases h with h | h
  · exact Or.inl fun i =>
      ⟨(D.tableZ i).1.symm.trans (h i).1, (D.tableZ i).2.symm.trans (h i).2⟩
  · exact Or.inr fun i =>
      ⟨(D.tableO i).1.symm.trans (h i).1, (D.tableO i).2.symm.trans (h i).2⟩

/-- **`NoBadOneAt'` for the first frame of a setting.** -/
theorem noBadOneAt'_of_setting {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    NoBadOneAt' χ.ω s0 t0 χ.D H := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  obtain ⟨D⟩ := cells_frame_core2 hset hw1 hph0 hwin1
  exact @noBadOneAt'_of_core2 _ hωn _ _ hph0 hq hw1 _ _ hD hH D hwhole

/-- **`NoBadOneAt1` for the first frame of a setting.** -/
theorem noBadOneAt1_of_setting {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    NoBadOneAt1 χ.ω s0 t0 χ.D H := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  obtain ⟨D⟩ := cells_frame_core2 hset hw1 hph0 hwin1
  exact @noBadOneAt1_of_core2 _ hωn _ _ hph0 hq hw1 _ _ hD hH D hwhole

/-- The windows of the mate's component for the mirror setting. -/
theorem mate_windows_mirror {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y ∧
      χ.rotate.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.rotate.ω.E) (SkewGluing.normalize Y) 0
        (span χ.rotate.ω.E) χ.rotate.ω.width := by
  obtain ⟨Y, hY, hYc, hsp, hM⟩ := mate_windows_rotate hset hw1 hwin1
  exact ⟨Y, hY, hYc, by
    change χ.ω.rotate.period.toNat ≤ span Y; rw [MarkedInner.period_rotate]; exact hsp, by
    change MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
      (span (rotate χ.ω.E)) χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hM⟩

/-- The windows of the second frame are the windows of the first frame of the half-turned chart. -/
theorem carriedWin1_rotate_of_two {H : Diagram} {χ : Chart} (hwin2 : CarriedWin2 χ H) :
    CarriedWin1 χ.rotate H := by
  obtain ⟨Y, hY, hYc, hsp, hM⟩ := hwin2
  exact ⟨Y, hY, hYc, by
    change χ.ω.rotate.period.toNat ≤ span Y; rw [MarkedInner.period_rotate]; exact hsp, by
    change MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
      (span (rotate χ.ω.E)) χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hM⟩

/-- **`NoBadOneAt'` for the first frame and its mirror.** -/
theorem noBadOneAt'_pair {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0) (hwin1 : CarriedWin1 χ H) :
    NoBadOneAt' χ.ω s0 t0 χ.D H ∧
      NoBadOneAt' χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D (rotate H) := by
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
  exact ⟨noBadOneAt'_of_setting hset hw1 hph0 hwin1,
    noBadOneAt'_of_setting hset.rotate_mate hw1' hph' (mate_windows_mirror hset hw1 hwin1)⟩

/-- **`NoBadOneAt1` for the first frame and its mirror.** -/
theorem noBadOneAt1_pair {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0) (hwin1 : CarriedWin1 χ H) :
    NoBadOneAt1 χ.ω s0 t0 χ.D H ∧
      NoBadOneAt1 χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D (rotate H) := by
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
  exact ⟨noBadOneAt1_of_setting hset hw1 hph0 hwin1,
    noBadOneAt1_of_setting hset.rotate_mate hw1' hph' (mate_windows_mirror hset hw1 hwin1)⟩

/-- **The flags at the grids with a source bit one, in all frames of each setting**: the four
statements `NoBadOneAt'` that the closed frame theorems take, with the antecedents of the
setting-level supply (a legal mark of positive width and the carried end windows of the mate's
component). -/
def CellsNoBadOneSupply (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → ∀ s0 t0 : ℤ, χ.ω.IsPhases s0 t0 →
    1 ≤ χ.ω.width →
    ((CarriedWin1 χ H →
        NoBadOneAt' χ.ω s0 t0 χ.D H ∧
          NoBadOneAt' χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D (rotate H)) ∧
      (CarriedWin2 χ H →
        NoBadOneAt' χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D H ∧
          NoBadOneAt' χ.rotate.rotate.ω (χ.rotate.ω.widthZ - (χ.ω.widthZ - s0))
            (χ.rotate.ω.widthZ - (χ.ω.widthZ - t0)) χ.rotate.rotate.D (rotate H)))

/-- **The one part of the supply, proved.** -/
theorem noBadOne_supply {n : ℕ} : CellsNoBadOneSupply n := by
  intro F H χ hset s0 t0 h0 hw1
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hph' : χ.rotate.ω.IsPhases (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) :=
    hωn.isPhases_rotate h0
  have hw1' : 1 ≤ χ.rotate.ω.width := by
    change 1 ≤ χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hw1
  exact ⟨fun hwin => noBadOneAt'_pair hset hw1 h0 hwin,
    fun hwin => noBadOneAt'_pair hset.rotate hw1' hph' (carriedWin1_rotate_of_two hwin)⟩

/-- **The run theorem at the grids where both source bits are zero, in all frames of each
setting**: the four statements `NoBadZeroAt'` that the closed frame theorems take. -/
def CellsNoBadZeroSupply (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → ∀ s0 t0 : ℤ, χ.ω.IsPhases s0 t0 →
    ((NoBadZeroAt' χ.ω χ.D H ∧ NoBadZeroAt' χ.rotate.ω χ.rotate.D (rotate H)) ∧
      (NoBadZeroAt' χ.rotate.ω χ.rotate.D H ∧
        NoBadZeroAt' χ.rotate.rotate.ω χ.rotate.rotate.D (rotate H)))

/-- The zero part of the full supply. -/
theorem CellsNoBadSupplyW2'.zero {n : ℕ} (h : CellsNoBadSupplyW2' n) : CellsNoBadZeroSupply n := by
  intro F H χ hset s0 t0 h0
  obtain ⟨⟨hz, -, hzm, -⟩, ⟨hz', -, hzm', -⟩⟩ := h F H χ hset s0 t0 h0
  exact ⟨⟨hz, hzm⟩, ⟨hz', hzm'⟩⟩

/-- **The setting-level supply from the run theorem at the zero grids.** -/
theorem cells_setting_supplyW2_of_zero {n : ℕ} (hz : CellsNoBadZeroSupply n) :
    CellsSettingSupplyW' n := by
  intro F H χ hset ω hdata hcar s0 t0 h0 hw1 s t hphω
  obtain ⟨⟨hz1, hzm⟩, ⟨hz2, hzm2⟩⟩ := hz F H χ hset s0 t0 h0
  obtain ⟨ho1, ho2⟩ := noBadOne_supply F H χ hset s0 t0 h0 hw1
  constructor
  · rintro ⟨-, -, -, -, hwin⟩
    obtain ⟨hOne, hOneM⟩ := ho1 hwin
    exact cells_frame_native_closed2W' hset hw1 h0 hwin hz1 hOne hzm hOneM
  · rintro ⟨-, -, -, -, hwin⟩
    obtain ⟨hOne, hOneM⟩ := ho2 hwin
    exact cells_frame_native_closed2W_rotate' hset hw1 h0 hwin hz2 hOne hzm2 hOneM

/-- **The pure-cell exit from the run theorem at the grids where both source bits are zero.**
The flags at the grids with a source bit one are proved (`noBadOne_supply`). -/
theorem topologyChartExitAt_cells_of_zero {n : ℕ} (hJ : JointPackage n)
    (hz : CellsNoBadZeroSupply n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_supplyW' hJ (cells_setting_supplyW2_of_zero hz)

/-- **The frame data of the first frame from the first-grid window equality alone.**  The
first-grid flags with a source bit one are `noBadOneAt1_pair`. -/
theorem cells_frame_data_of_zero {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : CarriedWin1 χ H)
    (hZero : NoBadZeroAt1 χ.ω χ.D H)
    (hZeroM : NoBadZeroAt1 χ.rotate.ω χ.rotate.D (rotate H)) :
    Nonempty (CellsFrameData χ.ω s0 t0 χ.D H) := by
  obtain ⟨hOne, hOneM⟩ := noBadOneAt1_pair hset hw1 hph0 hwin1
  exact cells_frame_data hset hw1 hph0 hwin1 hZero hOne hZeroM hOneM

end SkewRestorationBash
