/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeHeadsClosed
import SkewRestorationBash.Exit.CellsFrameNativeW

/-!
# The frame data with the two-part absence of bad grids

The statements `NoBadZeroAt` (window equality at four-free grids with source bit zero) and
`NoBadOneAt` (native head flags of the mate at four-free grids with source bit one) replace `NoBadAt`.
`cells_frame_native_firstsW`, `mate_head_flagsW`, `cells_frame_native_closed2W` and its half-turned
twin are the two-part versions of the frame theorems; the double-free flags use only the window of a
zero grid (`double_free_flags_of_window`) or the flags of a one grid.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

/-- **Window equality at the four-free grids with source bit zero.** -/
def NoBadZeroAt (η : MarkedInner) (C H : Diagram) : Prop :=
  ∀ {k g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    Xw C (g : ℤ) = 0 →
    headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g

/-- **Native head flags of the mate at the four-free grids with source bit one**, in the words of the
native tables of `η` at `(s, t)`. -/
def NoBadOneAt (η : MarkedInner) (s t : ℤ) (C H : Diagram) : Prop :=
  ∀ {k g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    Xw C (g : ℤ) = 1 →
    (∀ i : Fin (η.width + 1),
      (nativeGridRowWord η s t i.val 0 0 = 1 ↔
        Xw H ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (nativeGridColWord η s t i.val 0 0 = 1 ↔
        Yw H ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (η.width + 1),
      (nativeGridRowWord η s t i.val 1 1 = 1 ↔
        Xw H ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (nativeGridColWord η s t i.val 1 1 = 1 ↔
        Yw H ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))

set_option maxHeartbeats 6400000 in
-- The proof assembles the four reads of the frame from the source and mate theorems.
/-- **The two-part native data of the first frame of a pure-cell setting.**  The tables, the pair data, the
pair laws and the `gauge`, `law` and `tail` fields of the four reads are produced from
`cells_source_native`, `cells_mate_native_core`, `cells_source_tail` and `cells_mate_tail`, in the frame
where a high component of `H` shares the end windows of the mark.  The `first` field of the four reads
and the two-part absence of bad grids are hypotheses. -/
theorem cells_frame_native_firstsW {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hheadH : FreeAt H χ.ω.period.toNat χ.ω.width 1 →
      (∀ i : Fin (χ.ω.width + 1),
        (nativeGridRowWord χ.ω s0 t0 i.val 0 0 = 1 ↔
          Xw H ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord χ.ω s0 t0 i.val 0 0 = 1 ↔
          Yw H ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (χ.ω.width + 1),
        (nativeGridRowWord χ.ω s0 t0 i.val 1 1 = 1 ↔
          Xw H ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord χ.ω s0 t0 i.val 1 1 = 1 ↔
          Yw H ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)))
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
          Yw (rotate H) ((χ.ω.period.toNat + i.val : ℕ) : ℤ) = 1)))
    (hZero : NoBadZeroAt χ.ω χ.D H) (hOne : NoBadOneAt χ.ω s0 t0 χ.D H) :
    Nonempty (CellsFrameNativeW χ.ω s0 t0 χ.D H) := by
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
    ?_, ?_, ?_, ?_, hZero,
    fun hFT hHT hg1 hgC f1 f2 f3 f4 hx => (hOne hFT hHT hg1 hgC f1 f2 f3 f4 hx).imp
      (fun h i => ⟨((tL i).1).trans (h i).1, ((tL i).2).trans (h i).2⟩)
      (fun h i => ⟨((oL i).1).trans (h i).1, ((oL i).2).trans (h i).2⟩)⟩⟩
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
  · refine ⟨gaugeH, ?_, ?_, ?_⟩
    · intro k g ht hw R'
      have e := top_nat_unique ht hHT
      subst e
      exact pair_laws_left_initial_at hωn hph PD tL tR hH ht hp hw R' gH hYEH hYDH
    · intro k g ht hw R'
      exact tH ht R'
    · intro k ht
      have e := top_nat_unique ht hHT
      subst e
      exact first_of_read hω hq hD hD2 hdisc hne hH hwhole (by have := two_le_span_of_two_le_card hD hD2; omega)
        (Or.inr (Or.inr (Or.inl rfl))) hH hwhole.symm ht L R _ _ PD.laws (gaugeH ht).1
        (law_at_first_of_law ht L R _ _ (fun {g} {hw} R' =>
          pair_laws_left_initial_at hωn hph PD tL tR hH ht hp hw R' gH hYEH hYDH))
        hfit ⟨q₁, χ.ω.width + 1, hw₁, ⟨A₁⟩⟩
        (fun hf => (hheadH hf).imp
          (fun h i => ⟨((tL i).1).trans (h i).1, ((tL i).2).trans (h i).2⟩)
          (fun h i => ⟨((oL i).1).trans (h i).1, ((oL i).2).trans (h i).2⟩))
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



set_option maxHeartbeats 1600000 in
/-- **The head flags of a free mate head with the source's window, from the parts they use.** -/
theorem double_free_flags_of_window {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (N : H8NativeRead η.width)
    (tZ : NativeZeroTable η s t N) (tO : NativeOneTable η s t N)
    {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hwin : headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g)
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
theorem mate_head_flagsW {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hZero : NoBadZeroAt χ.ω χ.D H) (hOne : NoBadOneAt χ.ω s0 t0 χ.D H) :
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
    obtain ⟨hfF, hfFr⟩ := four_free_of_double_free hω hq hD hD2 hdisc hne hH hwhole le_rfl
      (by omega) h1 h2 h3 h4
    have hXb := Xw_bit hD (k := (1 : ℤ)) (by omega) (by exact_mod_cast (by omega : 1 ≤ span χ.D))
    rcases hXb with hx0 | hx1
    · have hwin := hZero hFT hHT le_rfl (by omega) hfF hfFr hfH hfr hx0
      have hfl := double_free_flags_of_window hωn hph hq hD hD2 hdisc hne hH hwhole L tL oL
        (g := 1) le_rfl (by omega) hFT hHT gH gL hfit hwin h1 h2 h3 h4
      rcases hfl with h | h
      · refine Or.inl (fun i => ?_)
        have := h i
        simp only [e] at this
        exact ⟨((tL i).1.symm.trans this.1), ((tL i).2.symm.trans this.2)⟩
      · refine Or.inr (fun i => ?_)
        have := h i
        simp only [e] at this
        exact ⟨((oL i).1.symm.trans this.1), ((oL i).2.symm.trans this.2)⟩
    · have hfl := hOne hFT hHT le_rfl (by omega) hfF hfFr hfH hfr hx1
      refine hfl.imp (fun h i => ?_) (fun h i => ?_)
      · have := h i
        simp only [e] at this
        exact this
      · have := h i
        simp only [e] at this
        exact this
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


set_option maxHeartbeats 3200000 in
-- The mirror flags are the head flags of the mirror setting.
/-- **The two-part native data of the first frame, with `first` and the mate's head flags derived.**
Of the hypotheses of `cells_frame_native_firstsW` only the windows and the two-part absence of bad
grids remain, the latter for the frame and for the mirror frame (half-turned chart, mate `rotate H`). -/
theorem cells_frame_native_closed2W {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hZero : NoBadZeroAt χ.ω χ.D H) (hOne : NoBadOneAt χ.ω s0 t0 χ.D H)
    (hZeroM : NoBadZeroAt χ.rotate.ω χ.rotate.D (rotate H))
    (hOneM : NoBadOneAt χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D (rotate H)) :
    Nonempty (CellsFrameNativeW χ.ω s0 t0 χ.D H) := by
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
  have hHr := mate_head_flagsW hset.rotate_mate hw1' hph' hwin' hZeroM hOneM
  exact cells_frame_native_firstsW hset hw1 hph0 hwin1
    (mate_head_flagsW hset hw1 hph0 hwin1 hZero hOne)
    (MateHeadFlagsAt.congr (MarkedInner.period_rotate χ.ω) (MarkedInner.width_rotate χ.ω) hHr)
    hZero hOne

set_option maxHeartbeats 3200000 in
-- The rotated setting is unfolded against the first frame.
/-- **The second frame, two-part form**: `cells_frame_native_closed2W` for the half-turned setting. -/
theorem cells_frame_native_closed2W_rotate {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin2 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.width)
    (hZero : NoBadZeroAt χ.rotate.ω χ.rotate.D H)
    (hOne : NoBadOneAt χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D H)
    (hZeroM : NoBadZeroAt χ.rotate.rotate.ω χ.rotate.rotate.D (rotate H))
    (hOneM : NoBadOneAt χ.rotate.rotate.ω
      (χ.rotate.ω.widthZ - (χ.ω.widthZ - s0)) (χ.rotate.ω.widthZ - (χ.ω.widthZ - t0))
      χ.rotate.rotate.D (rotate H)) :
    Nonempty (CellsFrameNativeW χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate χ.D) H) := by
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
  exact cells_frame_native_closed2W hset.rotate hw1' hph' hwin' hZero hOne hZeroM hOneM

end SkewRestorationBash
