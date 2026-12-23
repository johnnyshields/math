/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeFirsts
import SkewRestorationBash.Exit.CellsSinglyFreeCore
import SkewRestorationBash.Exit.CellsDoubleFreeCore

/-!
# The native data of a frame with the mate's head flags at the first grid derived

`cells_frame_core` builds the frame without the first-grid vector of `H` and without `noBad`
(`CellsFrameNativeCore`).  `cells_frame_native_closed` then derives the head flags of `H` at the first
grid from `singly_free_core_flags` (a child of `rotate H` starts there) or `double_free_core_flags`
(both mate reads are free, with `noBad`), and feeds them to `cells_frame_native_firsts`.  What stays
an input is the window hypothesis, `noBad`, and the mirror flags `hheadHr` of `rotate H`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

set_option maxHeartbeats 6400000 in
-- The proof assembles the four reads of the frame from the source and mate theorems.
/-- **The native data of the first frame of a pure-cell setting.**  The tables, the pair data, the
pair laws and the `gauge`, `law` and `tail` fields of the four reads are produced from
`cells_source_native`, `cells_mate_native_core`, `cells_source_tail` and `cells_mate_tail`, in the frame
where a high component of `H` shares the end windows of the mark.  The `first` field of the four reads
and `noBad` are the hypotheses `hfF`, `hfH`, `hfFr`, `hfHr`, `hnoBad`. -/
theorem cells_frame_core {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hheadHr : FreeAt (rotate H) χ.ω.period.toNat χ.ω.width 1 →
      (∀ i : Fin (χ.ω.width + 1),
        (nativeGridRowWord χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) i.val 0 0 = 1 ↔
          Xw (rotate H) ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) i.val 0 0 = 1 ↔
          Yw (rotate H) ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (χ.ω.width + 1),
        (nativeGridRowWord χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) i.val 1 1 = 1 ↔
          Xw (rotate H) ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) i.val 1 1 = 1 ↔
          Yw (rotate H) ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1))) :
    Nonempty (CellsFrameNativeCore χ.ω s0 t0 χ.D H) := by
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
  have hfit : χ.ω.period.toNat + (χ.ω.width + 1) ≤ n' + 1 := by
    have hspC : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hD2
    have hspc := MarkedInner.span_compose_Z hω hD
    have hpc : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg (by omega)
    have : (2 : ℤ) * χ.ω.period ≤ (span χ.D : ℤ) * χ.ω.period :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hspC) (by omega)
    have h4 : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
    have h5 : (n' : ℤ) + 1 = span (χ.ω.compose χ.D) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hn'
      simpa using this.symm
    omega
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
    ?_, ⟨gaugeH⟩, ?_, ?_⟩⟩
  · refine ⟨gaugeF, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hFT
      subst e
      exact pair_laws_left_initial_at hωn hph PD tL tR hF ht hp hw R' gL hYEF hYDF
    · intro k g ht hw R'
      exact tF ht R'
    · intro k ht
      have e := top_nat_unique ht hFT
      subst e
      exact first_of_read hω hq hD hD2 hdisc hne hH hwhole
        (by have := two_le_span_of_two_le_card hD hD2; omega) (Or.inl rfl) hF rfl ht L R _ _
        PD.laws (gaugeF ht).1
        (law_at_first_of_law ht L R _ _ (fun {g} {hw} R' =>
          pair_laws_left_initial_at hωn hph PD tL tR hF ht hp hw R' gL hYEF hYDF))
        hfit ⟨qL, χ.ω.width + 1, hwL, ⟨AL⟩⟩
        (fun hf => source_free_first_words hωn hph hq hD rfl hF
          (by have := two_le_span_of_two_le_card hD hD2; omega) hf L tL oL)
  · refine ⟨gaugeFr, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hFrT
      subst e
      exact pair_laws_right_initial_at hωn hph PD tL tR hFr ht hp hw R' gR hYEFr hYDFr
    · intro k g ht hw R'
      exact tFr ht R'
    · intro k ht
      have e := top_nat_unique ht hFrT
      subst e
      exact first_of_read hω hq hD hD2 hdisc hne hH hwhole
        (by have := two_le_span_of_two_le_card hD hD2; omega) (Or.inr (Or.inl rfl)) hFr
        (cellSchur_rotate _) ht R L _ _ PD.swap.laws (gaugeFr ht).1
        (law_at_first_of_law ht R L _ _ (fun {g} {hw} R' =>
          pair_laws_right_initial_at hωn hph PD tL tR hFr ht hp hw R' gR hYEFr hYDFr))
        hfit ⟨qR, χ.ω.width + 1, hwR, ⟨AR⟩⟩
        (fun hf => source_free_first_words_w hωn.rotate (hωn.isPhases_rotate hph) hq
          (isConnectedSkew_rotate hD) (MarkedInner.rotate_compose
            (Finset.card_pos.mp (by omega)) χ.ω).symm hFr
          (by rw [span_rotate]; have := two_le_span_of_two_le_card hD hD2; omega)
          (by rw [MarkedInner.width_rotate]; exact hf) (MarkedInner.width_rotate χ.ω) R tR oR)
  · refine ⟨gaugeHr, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hHrT
      subst e
      exact pair_laws_right_initial_at hωn hph PD tL tR hHr ht hp hw R' gHr hYEHr hYDHr
    · intro k g ht hw R'
      exact tHr ht R'
    · intro k ht
      have e := top_nat_unique ht hHrT
      subst e
      exact first_of_read hω hq hD hD2 hdisc hne hH hwhole (by have := two_le_span_of_two_le_card hD hD2; omega)
        (Or.inr (Or.inr (Or.inr rfl))) hHr ((cellSchur_rotate H).trans hwhole.symm) ht R L _ _
        PD.swap.laws (gaugeHr ht).1
        (law_at_first_of_law ht R L _ _ (fun {g} {hw} R' =>
          pair_laws_right_initial_at hωn hph PD tL tR hHr ht hp hw R' gHr hYEHr hYDHr))
        hfit ⟨q₂, χ.ω.width + 1, hw₂, ⟨A₂⟩⟩
        (fun hf => (hheadHr hf).imp
          (fun h i => ⟨((tR i).1).trans (h i).1, ((tR i).2).trans (h i).2⟩)
          (fun h i => ⟨((oR i).1).trans (h i).1, ((oR i).2).trans (h i).2⟩))



set_option maxHeartbeats 3200000 in
-- The core of the frame is built once and then used for the flags of the mate.
/-- **The first frame with the mate's `first` from its grid-one head, singly-free case derived.**  The
head flags of `H` at the first grid, when `H` is free there and a child of `rotate H` starts there,
are the flags of `singly_free_core_flags` for the core of the frame; they give `hheadH` in that
case.  The case where `rotate H` is free as well is `double_free_core_flags` with `hnoBad`, and the mirror
flags of `rotate H` are `hheadHr`. -/
theorem cells_frame_native_closed {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hheadHr : MateHeadFlagsAt χ.ω χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate H))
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
  obtain ⟨Dc⟩ := cells_frame_core hset hw1 hph0 hwin1 hheadHr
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
  refine cells_frame_native_firsts hset hw1 hph0 hwin1 ?_ hheadHr hnoBad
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
  have hflags : HeadFlagsAt H Dc.N 1 χ.ω.period.toNat := by
    by_cases hfr : FreeAt (rotate H) χ.ω.period.toNat χ.ω.width 1
    · have h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((1 - 1) * χ.ω.period.toNat)
          ((1 - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := hfr.1.1
      have h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (1 * χ.ω.period.toNat)
          (1 * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := by
        have h := hfr.1.2
        have e : (1 - 1) * χ.ω.period.toNat + χ.ω.period.toNat = 1 * χ.ω.period.toNat := by simp
        rw [e] at h
        exact h
      exact (double_free_core_flags hωn hph0 hq hD hD2 hdisc hne hH hwhole Dc hnoBad (g := 1)
        le_rfl (by omega) hFT hHT hfit h1 h2 h3 h4).2
    · have hopp : PlacedPositiveComponent (chartBeta (rotate H)) (1 * χ.ω.period.toNat)
            (1 * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) ∨
          PlacedPositiveComponent (chartBeta (rotate H)) ((1 - 1) * χ.ω.period.toNat)
            ((1 - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) := by
        by_contra hno
        push_neg at hno
        exact hfr (freeAt_of_no_start hω hq hD hD2 hdisc hne hH hwhole le_rfl
          (by omega) (Or.inr (Or.inr (Or.inr rfl))) hno.2 hno.1)
      exact (singly_free_core_flags hωn hph0 hq hD hD2 hdisc hne hH hwhole Dc
        (g := 1) le_rfl (by omega) hFT hFrT hHT hHrT hfit h1 h2 hopp).2
  rcases hflags with h | h
  · refine Or.inl (fun i => ?_)
    have := h i
    simp only [e] at this
    exact ⟨((Dc.tableZ i).1.symm.trans this.1), ((Dc.tableZ i).2.symm.trans this.2)⟩
  · refine Or.inr (fun i => ?_)
    have := h i
    simp only [e] at this
    exact ⟨((Dc.tableO i).1.symm.trans this.1), ((Dc.tableO i).2.symm.trans this.2)⟩

end SkewRestorationBash
