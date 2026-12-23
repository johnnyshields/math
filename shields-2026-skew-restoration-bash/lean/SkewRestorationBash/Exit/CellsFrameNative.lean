/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsMateTail
import SkewRestorationBash.Exit.CellsSinglyFreeCarried
import SkewRestorationBash.Exit.CellsSettingRotate
import SkewRestorationBash.Exit.CellsEntranceChart

/-!
# The native data of a frame of the pure-cell setting

`cells_frame_native` builds `CellsFrameNative` for the chart's own mark from `cells_source_native`,
`cells_mate_native_core`, `cells_source_tail` and `cells_mate_tail`, given the windows of a high
component of the mate against the mark and, as hypotheses, the `first` field of the four reads
(`FirstAgainst`) and the absence of bad grids.  `cells_frame_native_rotate` is the same for the
half-turned mark, the first frame of the half-turned setting.  `cells_mate_windows_dichotomy` says
which of the two frames the mate is in: a high component of `H` shares the end windows of the mark
or those of its half-turn.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

theorem top_nat_unique {D : Diagram} {k k' : ℕ}
    (h : (cellProfile D).2.xi 0 = ((k + 1 : ℕ) : ℤ))
    (h' : (cellProfile D).2.xi 0 = ((k' + 1 : ℕ) : ℤ)) : k = k' := by
  have := h.symm.trans h'
  omega

/-- **The first-grid field of a read against any native read with the tables of a mark and the gauge
prefix of the read.**  The vector depends on the native read only through its tables and the gauge
prefix of the read, so this is the field `ReadNative.first` for every such read at once. -/
def FirstAgainst (η ω : MarkedInner) (s t : ℤ) (X : Diagram) : Prop :=
  ∀ A : H8NativeRead η.width, NativeZeroTable ω s t A → NativeOneTable ω s t A →
    ∀ {k : ℕ} (ht : (cellProfile X).2.xi 0 = ((k + 1 : ℕ) : ℤ)),
      (∀ j ≤ η.width, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients j =
        PowerSeries.coeff j (A.gauge : PowerSeries CohField)) →
      ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht A b₁

set_option maxHeartbeats 6400000 in
-- The proof assembles the four reads of the frame from the source and mate theorems.
/-- **The native data of the first frame of a pure-cell setting.**  The tables, the pair data, the
pair laws and the `gauge`, `law` and `tail` fields of the four reads are produced from
`cells_source_native`, `cells_mate_native_core`, `cells_source_tail` and `cells_mate_tail`, in the frame
where a high component of `H` shares the end windows of the mark.  The `first` field of the four reads
and `noBad` are the hypotheses `hfF`, `hfH`, `hfFr`, `hfHr`, `hnoBad`. -/
theorem cells_frame_native {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hfF : FirstAgainst χ.ω χ.ω s0 t0 (χ.ω.compose χ.D))
    (hfH : FirstAgainst χ.ω χ.ω s0 t0 H)
    (hfFr : FirstAgainst χ.ω χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0)
      (rotate (χ.ω.compose χ.D)))
    (hfHr : FirstAgainst χ.ω χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate H))
    (hnoBad : ∀ {k g : ℕ}
      (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span χ.D →
      FreeAt (χ.ω.compose χ.D) χ.ω.period.toNat χ.ω.width g →
      FreeAt (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat χ.ω.width g →
      FreeAt H χ.ω.period.toNat χ.ω.width g → FreeAt (rotate H) χ.ω.period.toNat χ.ω.width g →
      headWin hHT χ.ω.period.toNat χ.ω.width g = headWin hFT χ.ω.period.toNat χ.ω.width g) :
    Nonempty (CellsFrameNative χ.ω s0 t0 χ.D H) := by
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
  have hspF := span_pos hF
  -- the common top
  obtain ⟨n', hn'⟩ : ∃ n', span (χ.ω.compose χ.D) = n' + 1 := ⟨span (χ.ω.compose χ.D) - 1, by omega⟩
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
  obtain ⟨tF, tFr⟩ := cells_source_tail hset hw1 hFT hFrT AL AR PD iL iR
  obtain ⟨tH, tHr⟩ := cells_mate_tail hset hw1 hHT hHrT AL AR PD iL iR hYEF hYEFr hwin1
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
  refine ⟨⟨L, R, -PD.χ⁻¹ - PD.z, -PD.χ⁻¹ - PD.z, hcN, PD.laws, tL, oL, tR, oR, PD, PD.swap,
    ?_, ?_, ?_, ?_, hnoBad⟩⟩
  · refine ⟨gaugeF, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hFT
      subst e
      exact pair_laws_left_initial_at hωn hph PD tL tR hF ht hp hw R' gL hYEF hYDF
    · intro k g ht hw R'
      exact tF ht R'
    · intro k ht
      exact hfF L tL oL ht (gaugeF ht).1
  · refine ⟨gaugeH, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hHT
      subst e
      exact pair_laws_left_initial_at hωn hph PD tL tR hH ht hp hw R' gH hYEH hYDH
    · intro k g ht hw R'
      exact tH ht R'
    · intro k ht
      exact hfH L tL oL ht (gaugeH ht).1
  · refine ⟨gaugeFr, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hFrT
      subst e
      exact pair_laws_right_initial_at hωn hph PD tL tR hFr ht hp hw R' gR hYEFr hYDFr
    · intro k g ht hw R'
      exact tFr ht R'
    · intro k ht
      exact hfFr R tR oR ht (gaugeFr ht).1
  · refine ⟨gaugeHr, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hHrT
      subst e
      exact pair_laws_right_initial_at hωn hph PD tL tR hHr ht hp hw R' gHr hYEHr hYDHr
    · intro k g ht hw R'
      exact tHr ht R'
    · intro k ht
      exact hfHr R tR oR ht (gaugeHr ht).1

set_option maxHeartbeats 3200000 in
-- The rotated setting is unfolded against the first frame.
/-- **The native data of the second frame of a pure-cell setting**: the first frame for the
half-turned setting, with the half-turned mark and the half-turned outer. -/
theorem cells_frame_native_rotate {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin2 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.width)
    (hfF : FirstAgainst χ.ω.rotate χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0)
      (χ.ω.rotate.compose (rotate χ.D)))
    (hfH : FirstAgainst χ.ω.rotate χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) H)
    (hfFr : FirstAgainst χ.ω.rotate χ.ω.rotate.rotate
      (χ.ω.rotate.widthZ - (χ.ω.widthZ - s0)) (χ.ω.rotate.widthZ - (χ.ω.widthZ - t0))
      (rotate (χ.ω.rotate.compose (rotate χ.D))))
    (hfHr : FirstAgainst χ.ω.rotate χ.ω.rotate.rotate
      (χ.ω.rotate.widthZ - (χ.ω.widthZ - s0)) (χ.ω.rotate.widthZ - (χ.ω.widthZ - t0))
      (rotate H))
    (hnoBad : ∀ {k g : ℕ}
      (hFT : (cellProfile (χ.ω.rotate.compose (rotate χ.D))).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span (rotate χ.D) →
      FreeAt (χ.ω.rotate.compose (rotate χ.D)) χ.ω.rotate.period.toNat χ.ω.rotate.width g →
      FreeAt (rotate (χ.ω.rotate.compose (rotate χ.D))) χ.ω.rotate.period.toNat
        χ.ω.rotate.width g →
      FreeAt H χ.ω.rotate.period.toNat χ.ω.rotate.width g →
      FreeAt (rotate H) χ.ω.rotate.period.toNat χ.ω.rotate.width g →
      headWin hHT χ.ω.rotate.period.toNat χ.ω.rotate.width g =
        headWin hFT χ.ω.rotate.period.toNat χ.ω.rotate.width g) :
    Nonempty (CellsFrameNative χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate χ.D) H) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hph' : χ.ω.rotate.IsPhases (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) :=
    hωn.isPhases_rotate hph0
  have hw1' : 1 ≤ χ.rotate.ω.width := by
    change 1 ≤ χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hw1
  have hwin' : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.rotate.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.rotate.ω.E) (SkewGluing.normalize Y) 0
        (span χ.rotate.ω.E) χ.rotate.ω.width := by
    obtain ⟨Y, hY, hYc, hsp, hM⟩ := hwin2
    exact ⟨Y, hY, hYc, by change χ.ω.rotate.period.toNat ≤ span Y; rw [MarkedInner.period_rotate]; exact hsp, by
      change MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.rotate.width
      rw [MarkedInner.width_rotate]; exact hM⟩
  exact cells_frame_native hset.rotate hw1' hph' hwin' hfF hfH hfFr hfHr hnoBad

/-- **The windows of the high components of the mate.**  A high interior component of `H` shares the
end windows of the mark, or those of its half-turn. -/
theorem cells_mate_windows_dichotomy {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) :
    (∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) ∨
    (∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.width) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  obtain ⟨hχ, -, hs, hn, hk⟩ := id hset
  obtain ⟨YH0, hYH0, hYH0s, hYH0span, -⟩ := pure_cell_synchronization_of_discrete hω hq hD hD2
    hdisc hne hH hwhole.symm
  have hYc : IsConnectedSkew YH0 :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYH0
  have hhigh : χ.ω.period.toNat ≤ span YH0 := component_high_of_schur hω hYc hYH0s
  rcases admission_windows_dichotomy hJ hχ hn hYc hYH0s.symm hw1 with M | M
  · exact Or.inl ⟨YH0, hYH0, hYc, hhigh, M⟩
  · right
    have M' := windows_rotate M
    rw [SkewGluing.rotate_rotate] at M'
    refine ⟨YH0, hYH0, hYc, hhigh, ?_⟩
    rw [span_rotate]
    exact M'

end SkewRestorationBash
