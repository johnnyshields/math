/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeClosedW
import SkewRestorationBash.Exit.CellsBoundingSources

/-!
# A frame without the global absence of bad grids, and the mate read at a bounding grid

`CellsFrameData` is the native data of a frame with the four full reads and no `noBad`.
`cells_frame_data` builds it with only the first-grid head flags of the mate reads (`NoBadZeroAt1`,
`NoBadOneAt1`, for the frame and its mirror) as hypotheses.  `bounding_tangent_H` is the tangent-native
identity of the mate read `H` at a bounding grid, with the head flags of a free `H` from
`singly_free_core_flags` or from the local statement at that grid.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

/-- **The native data of a frame with all four full reads and no absence of bad grids.** -/
structure CellsFrameData (η : MarkedInner) (s t : ℤ) (C H : Diagram) where
  N : H8NativeRead η.width
  O : H8NativeRead η.width
  cN : CohField
  cO : CohField
  cN_ne : cN ≠ 0
  laws : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO
  tableZ : NativeZeroTable η s t N
  tableO : NativeOneTable η s t N
  tableZR : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O
  tableOR : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) O
  pd : PairBoardDataCorner (η.period.toNat + η.width) η.width N O (centralNativeCellProduct η)
  pdR : PairBoardDataCorner (η.period.toNat + η.width) η.width O N (centralNativeCellProduct η)
  readF : ReadNative η (η.compose C) N O cN cO pd
  readH : ReadNative η H N O cN cO pd
  readFr : ReadNative η (rotate (η.compose C)) O N cO cN pdR
  readHr : ReadNative η (rotate H) O N cO cN pdR

/-- The core of a frame with all four reads. -/
def CellsFrameData.toCore {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameData η s t C H) : CellsFrameNativeCore η s t C H :=
  { N := D.N, O := D.O, cN := D.cN, cO := D.cO, cN_ne := D.cN_ne, laws := D.laws,
    tableZ := D.tableZ, tableO := D.tableO, tableZR := D.tableZR, tableOR := D.tableOR,
    pd := D.pd, pdR := D.pdR, readF := D.readF, readH := ⟨D.readH.gauge⟩,
    readFr := D.readFr, readHr := D.readHr }

/-- **Window equality at the first grid when the four reads are free and the source bit is zero.** -/
def NoBadZeroAt1 (η : MarkedInner) (C H : Diagram) : Prop :=
  ∀ {k : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 < span C →
    FreeAt (η.compose C) η.period.toNat η.width 1 →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width 1 →
    FreeAt H η.period.toNat η.width 1 → FreeAt (rotate H) η.period.toNat η.width 1 →
    Xw C ((1 : ℕ) : ℤ) = 0 →
    headWin hHT η.period.toNat η.width 1 = headWin hFT η.period.toNat η.width 1

/-- **Native head flags of the mate at the first grid when the four reads are free and the source bit
is one.** -/
def NoBadOneAt1 (η : MarkedInner) (s t : ℤ) (C H : Diagram) : Prop :=
  ∀ {k : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ)), 1 < span C →
    FreeAt (η.compose C) η.period.toNat η.width 1 →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width 1 →
    FreeAt H η.period.toNat η.width 1 → FreeAt (rotate H) η.period.toNat η.width 1 →
    Xw C ((1 : ℕ) : ℤ) = 1 →
    (∀ i : Fin (η.width + 1),
      (nativeGridRowWord η s t i.val 0 0 = 1 ↔
        Xw H ((1 * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (nativeGridColWord η s t i.val 0 0 = 1 ↔
        Yw H ((1 * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (η.width + 1),
      (nativeGridRowWord η s t i.val 1 1 = 1 ↔
        Xw H ((1 * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (nativeGridColWord η s t i.val 1 1 = 1 ↔
        Yw H ((1 * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))

set_option maxHeartbeats 6400000 in
-- The proof assembles the four reads of the frame from the source and mate theorems.
/-- **The two-part native data of the first frame of a pure-cell setting.**  The tables, the pair data, the
pair laws and the `gauge`, `law` and `tail` fields of the four reads are produced from
`cells_source_native`, `cells_mate_native_core`, `cells_source_tail` and `cells_mate_tail`, in the frame
where a high component of `H` shares the end windows of the mark.  The `first` field of the four reads
and the two-part absence of bad grids are hypotheses. -/
theorem cells_frame_data_firsts {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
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
    :
    Nonempty (CellsFrameData χ.ω s0 t0 χ.D H) := by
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
    ?_, ?_, ?_, ?_⟩⟩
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




set_option maxHeartbeats 3200000 in
-- Both sub-cases are treated in one proof: the frame data of the source and of the mate are built once.
/-- **The head flags of `H` at the first grid, from the windows and `noBad`.**  If `H` is free at
the first grid, its closed words at the first head are the rows and columns of the zero or of the one
native table: from `singly_free_core_flags` when a child of `rotate H` starts there, and from
`double_free_flags_parts` with `noBad` when `rotate H` is free as well. -/
theorem mate_head_flags1 {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hZero : NoBadZeroAt1 χ.ω χ.D H) (hOne : NoBadOneAt1 χ.ω s0 t0 χ.D H) :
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
    · have hwin := hZero hFT hHT (by omega) hfF hfFr hfH hfr hx0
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
    · have hfl := hOne hFT hHT (by omega) hfF hfFr hfH hfr hx1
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
theorem cells_frame_data {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hZero : NoBadZeroAt1 χ.ω χ.D H) (hOne : NoBadOneAt1 χ.ω s0 t0 χ.D H)
    (hZeroM : NoBadZeroAt1 χ.rotate.ω χ.rotate.D (rotate H))
    (hOneM : NoBadOneAt1 χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D (rotate H)) :
    Nonempty (CellsFrameData χ.ω s0 t0 χ.D H) := by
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
  have hHr := mate_head_flags1 hset.rotate_mate hw1' hph' hwin' hZeroM hOneM
  exact cells_frame_data_firsts hset hw1 hph0 hwin1
    (mate_head_flags1 hset hw1 hph0 hwin1 hZero hOne)
    (MateHeadFlagsAt.congr (MarkedInner.period_rotate χ.ω) (MarkedInner.width_rotate χ.ω) hHr)


/-- `(t - 1) p + p = t p`. -/
theorem pred_mul_add_self {t p : ℕ} (ht : 1 ≤ t) : (t - 1) * p + p = t * p := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp [Nat.succ_mul]

set_option maxHeartbeats 3200000 in
-- Free and ending cases of the mate read, each with its flags.
/-- **The tangent-native identity of the mate read `H` at a bounding grid.**  No child of `H` or of its
half-turn starts at `t p`.  Then `H` is free at `t` or holds an ending child; in the free case its head
flags are those of a native table, from `singly_free_core_flags` when a child of `rotate H` ends at `t`
(started at `(t - 1) p`) and, when `rotate H` is free as well, from the local statement at `t`: the
window of `H` is the source's at a zero grid, and the flags are native at a one grid. -/
theorem bounding_tangent_H {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H)
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) {n t' : ℕ} (ht1 : 1 ≤ t')
    (htC : t' < span C) (hk : t' * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnH : ¬ PlacedPositiveComponent (chartBeta H) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hnHr : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hZeroL : FreeAt (η.compose C) η.period.toNat η.width t' →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width t' →
      FreeAt H η.period.toNat η.width t' → FreeAt (rotate H) η.period.toNat η.width t' →
      Xw C (t' : ℤ) = 0 →
      headWin hHT η.period.toNat η.width t' = headWin hFT η.period.toNat η.width t')
    (hOneL : FreeAt (η.compose C) η.period.toNat η.width t' →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width t' →
      FreeAt H η.period.toNat η.width t' → FreeAt (rotate H) η.period.toNat η.width t' →
      Xw C (t' : ℤ) = 1 →
      (∀ i : Fin (η.width + 1),
        (nativeGridRowWord η s t i.val 0 0 = 1 ↔
          Xw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord η s t i.val 0 0 = 1 ↔
          Yw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (η.width + 1),
        (nativeGridRowWord η s t i.val 1 1 = 1 ↔
          Xw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord η s t i.val 1 1 = 1 ↔
          Yw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  refine tangent_native_read D.readH D.laws.left_gap hT0 hη.1 hH hHT ht1 hk ?_
  rcases read_free_or_ending hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC
    (Or.inr (Or.inr (Or.inl rfl))) hH hwhole.symm hHT hnH with hf | ⟨hw, AE, -⟩
  swap
  · exact Or.inr ⟨hw, AE, trivial⟩
  refine Or.inl ⟨hf, ?_⟩
  have e := pred_mul_add_self (p := η.period.toNat) ht1
  have h1 : ¬ PlacedPositiveComponent (chartBeta H) ((t' - 1) * η.period.toNat)
      ((t' - 1) * η.period.toNat + (η.period.toNat + η.width)) := hf.1.1
  have h2 : ¬ PlacedPositiveComponent (chartBeta H) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)) := by
    have h := hf.1.2
    rw [e] at h
    exact h
  by_cases hfr : FreeAt (rotate H) η.period.toNat η.width t'
  · have h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((t' - 1) * η.period.toNat)
        ((t' - 1) * η.period.toNat + (η.period.toNat + η.width)) := hfr.1.1
    have h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (t' * η.period.toNat)
        (t' * η.period.toNat + (η.period.toNat + η.width)) := by
      have h := hfr.1.2
      rw [e] at h
      exact h
    obtain ⟨hfF, hfFr⟩ := four_free_of_double_free hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC h1 h2
      h3 h4
    have hXb := Xw_bit hC (k := (t' : ℤ)) (by omega) (by
      have : t' < span C := htC
      exact_mod_cast this.le)
    rcases hXb with hx0 | hx1
    · exact double_free_flags_of_window hη hph hq hC hC₂ hdis hne hH hwhole D.N D.tableZ D.tableO
        (g := t') ht1 htC hFT hHT (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 hk
        (hZeroL hfF hfFr hf hfr hx0) h1 h2 h3 h4
    · exact (hOneL hfF hfFr hf hfr hx1).imp
        (fun h i => ⟨((D.tableZ i).1).trans (h i).1, ((D.tableZ i).2).trans (h i).2⟩)
        (fun h i => ⟨((D.tableO i).1).trans (h i).1, ((D.tableO i).2).trans (h i).2⟩)
  · have hopp : PlacedPositiveComponent (chartBeta (rotate H)) (t' * η.period.toNat)
          (t' * η.period.toNat + (η.period.toNat + η.width)) ∨
        PlacedPositiveComponent (chartBeta (rotate H)) ((t' - 1) * η.period.toNat)
          ((t' - 1) * η.period.toNat + (η.period.toNat + η.width)) := by
      by_contra hno
      push_neg at hno
      exact hfr (freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC
        (Or.inr (Or.inr (Or.inr rfl))) hno.2 hno.1)
    exact (singly_free_core_flags hη hph hq hC hC₂ hdis hne hH hwhole D.toCore (g := t') ht1 htC
      hFT hFrT hHT hHrT hk h1 h2 hopp).2

end SkewRestorationBash
