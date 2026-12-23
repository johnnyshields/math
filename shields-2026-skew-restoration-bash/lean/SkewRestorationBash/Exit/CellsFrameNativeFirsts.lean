/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNative
import SkewRestorationBash.Exit.CellsFirstOfRead
import SkewRestorationBash.Exit.CellsFreeHeadWords

/-!
# The native data of a frame with `first` from the grid-one heads of the mate reads

`cells_frame_native_firsts` is `cells_frame_native` with the `first` fields of all four reads
produced by `first_of_read` (the source reads' flags by `source_free_first_words`): a mate read with a child at the first grid is a start and needs nothing,
and a mate read with none has a free first grid, whose flags are the one hypothesis per mate read
(`hheadH`, `hheadHr`): the closed words of the read at the first head are the rows and columns of the
zero or of the one table of the native read of the frame.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

/-- `source_free_first_words` for a native read of any width equal to that of the mark. -/
theorem source_free_first_words_w {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C X : Diagram} (hC : IsConnectedSkew C)
    (hX : X = η.compose C) (hXc : IsConnectedSkew X) (hgC : 1 < span C)
    (hf : FreeAt X η.period.toNat η.width 1) {w : ℕ} (hw : η.width = w) (N : H8NativeRead w)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N) :
    (∀ i : Fin (w + 1),
      ((i ∈ N.zero.rows) ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ N.zero.cols) ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (w + 1),
      ((i ∈ N.one.rows) ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ N.one.cols) ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) := by
  subst hw
  exact source_free_first_words hη hph hq hC hX hXc hgC hf N hZ hO

set_option maxHeartbeats 6400000 in
-- The proof assembles the four reads of the frame from the source and mate theorems.
/-- **The native data of the first frame of a pure-cell setting.**  The tables, the pair data, the
pair laws and the `gauge`, `law` and `tail` fields of the four reads are produced from
`cells_source_native`, `cells_mate_native_core`, `cells_source_tail` and `cells_mate_tail`, in the frame
where a high component of `H` shares the end windows of the mark.  The `first` field of the four reads
and `noBad` are the hypotheses `hfF`, `hfH`, `hfFr`, `hfHr`, `hnoBad`. -/
theorem cells_frame_native_firsts {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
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
    ?_, ?_, ?_, ?_, hnoBad⟩⟩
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


/-- **The head flags of a mate read at the first grid.**  If `X` is free at the first grid, its closed
words at the first head are the rows and columns of the zero or of the one native table of the mark
`ω` at the phases `(s, t)` (the mark `η` supplies the period and the width). -/
def MateHeadFlagsAt (η ω : MarkedInner) (s t : ℤ) (X : Diagram) : Prop :=
  FreeAt X η.period.toNat η.width 1 →
    (∀ i : Fin (η.width + 1),
      (nativeGridRowWord ω s t i.val 0 0 = 1 ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      (nativeGridColWord ω s t i.val 0 0 = 1 ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (η.width + 1),
      (nativeGridRowWord ω s t i.val 1 1 = 1 ↔ Xw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      (nativeGridColWord ω s t i.val 1 1 = 1 ↔ Yw X ((η.period.toNat + i.val : ℕ) : ℤ) = 1))

set_option maxHeartbeats 3200000 in
-- The rotated setting is unfolded against the first frame.
/-- **The second frame, with `first` from the grid-one heads of the mate reads**: the first frame for
the half-turned setting.  The hypotheses are those of `cells_frame_native_firsts` for the
half-turned chart. -/
theorem cells_frame_native_firsts_rotate {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin2 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
        (span (rotate χ.ω.E)) χ.ω.width)
    (hheadH : MateHeadFlagsAt χ.rotate.ω χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) H)
    (hheadHr : MateHeadFlagsAt χ.rotate.ω χ.rotate.ω.rotate
      (χ.rotate.ω.widthZ - (χ.ω.widthZ - s0)) (χ.rotate.ω.widthZ - (χ.ω.widthZ - t0))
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
  exact cells_frame_native_firsts hset.rotate hw1' hph' hwin' hheadH hheadHr hnoBad

end SkewRestorationBash
