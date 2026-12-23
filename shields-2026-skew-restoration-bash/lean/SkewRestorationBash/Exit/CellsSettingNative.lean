/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEdgeExit
import SkewRestorationBash.CentralOriginalR2Data
import SkewRestorationBash.Exit.CellsPairDataAt
import SkewRestorationBash.Exit.CellsPlacedSource
import SkewRestorationBash.Exit.CellsEntranceSource
import SkewRestorationBash.Exit.CellsSourceGauge
import SkewRestorationBash.Exit.CellsGapScalar

/-!
# Native data of the pure-cell setting

Facts about the four reads `F' = χ.ω.compose χ.D`, `H`, `rotate F'` and `rotate H` of a pure-cell
setting that need only the setting and the joint package.

`cells_setting_low_letters`: the creation coefficients of the whole cap of each of the four reads
below the period are polynomials in the first `p` raw letters.

`cells_source_native`: the source half of the native data.  The source read `F' = χ.ω.compose χ.D`
and its half-turn are read at their own first occupied grids, `g p` and `(span χ.D - 1 - g) p`
for an interior cell of `χ.D` at coarse content `g`; the receipts there give the native pair of
boards and `H8NativePairLaws` in both orientations, with the initial blocks of the two reads the
windows of the receipts.  The mate half (the reads of `H`) is separate and not covered here.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.FixedCap (letterField)
open SkewCoframeRigidity.Coframe (CohField)
open scoped Matrix

/-- The setting's data for the four reads: `η := χ.ω` is legal, the outer is connected with
discrete nonempty interior and at least two cells, and the Schur functions of `F'` and `H` agree. -/
theorem cells_setting_basic {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ) :
    χ.ω.IsLegal ∧ 2 ≤ χ.ω.period ∧ IsConnectedSkew χ.D ∧ 2 ≤ χ.D.card ∧
      HasDiscreteInterior χ.D ∧ (SkewRibbonPeriod.interior χ.D).Nonempty ∧ IsConnectedSkew H ∧
      cellSchur (χ.ω.compose χ.D) = cellSchur H := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hq : 2 ≤ χ.ω.period := by
    have h1 := (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    have h3 : χ.period = χ.ω.period := rfl
    omega
  refine ⟨hω0, hq, hD, hD2, hk.2, hk.1, hH, ?_⟩
  rw [← hs, ht0, cellSchur_translate]
  rfl

/-- **Low letters of the four reads.**  The creation coefficients of the whole cap of `F'`, `H`,
`rotate F'` and `rotate H` below the period lie in the field of the first `p` letters. -/
theorem cells_setting_low_letters {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) {D' : Diagram}
    (hD' : D' = χ.ω.compose χ.D ∨ D' = H ∨ D' = rotate (χ.ω.compose χ.D) ∨ D' = rotate H)
    {n' : ℕ} (hT : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)) :
    ∀ k < χ.ω.period.toNat,
      (wholePhysicalCoframeCap (cellProfile D').2 hT).coefficients k ∈
        letterField χ.ω.period.toNat := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hspan : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hD2
  have hb := original_pure_cell_all_grid_boundaries hω hq hD hD2 hdisc hne hH hwhole
    (j := 1) (l := χ.ω.period.toNat) (by omega) (Or.inr rfl)
  simp only [one_mul] at hb
  have hF := hω.isConnectedSkew_compose hD
  rcases hD' with rfl | rfl | rfl | rfl
  · exact (central_original_first_band hω hq hD hD2 hdisc hne hF rfl hT hb.1.1).1
  · exact (central_original_first_band hω hq hD hD2 hdisc hne hH hwhole.symm hT hb.2.1).1
  · exact (central_original_first_band hω hq hD hD2 hdisc hne (isConnectedSkew_rotate hF)
      (cellSchur_rotate _) hT hb.1.2).1
  · exact (central_original_first_band hω hq hD hD2 hdisc hne (isConnectedSkew_rotate hH)
      ((cellSchur_rotate H).trans hwhole.symm) hT hb.2.2).1

set_option maxHeartbeats 3200000 in
-- The one proof assembles the receipts, the native tables, the gauges and the windows of both
-- source reads before the pair data is built.
/-- **The source half of the native data of a pure-cell setting.**  Let `F' = χ.ω.compose χ.D` with
an outer of discrete interior and a mark of positive width, and let `n' + 1` be the span of `F'`.
The source read is occupied at some grid `qL` and its half-turn at some grid `qR` (the mirrored
one), each with an occupied-grid receipt.  There are native reads `L`, `R` of the mark and of its
half-turn with the native zero and one tables, the initial blocks `L.initial`, `R.initial` the
windows of the two receipts, the gauges `L.gauge`, `R.gauge` agreeing with the whole caps of `F'`
and of `rotate F'` on `[0, w]` and with product the native cell product, a nonzero live corner,
nonzero gap scalars `cL`, `cR`, and `H8NativePairLaws` in both orientations (including the two
initial laws).  The pair data `PairBoardDataCorner` itself and the offset-free word and coframe
facts of the high interior components of the two reads are returned for use at other grids.
Nothing here concerns `H`; the mate half is separate. -/
theorem cells_source_native {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {n' : ℕ}
    (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((n' + 1 : ℕ) : ℤ)) :
    ∃ (qL qR : ℕ) (hwL : qL + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ n' + 1)
      (hwR : qR + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ n' + 1)
      (AL : CentralOccupiedGridReceipt χ.ω (c := qL) (l := χ.ω.width + 1) hFT hwL)
      (AR : CentralOccupiedGridReceipt χ.ω (c := qR) (l := χ.ω.width + 1) hFrT hwR)
      (s t : ℤ) (_ : χ.ω.IsPhases s t) (L R : H8NativeRead χ.ω.width) (cL cR : CohField),
      PlacedPositiveComponent (chartBeta (χ.ω.compose χ.D)) qL
        (qL + (χ.ω.period.toNat + χ.ω.width)) ∧
      PlacedPositiveComponent (chartBeta (rotate (χ.ω.compose χ.D))) qR
        (qR + (χ.ω.period.toNat + χ.ω.width)) ∧
      NativeZeroTable χ.ω s t L ∧ NativeOneTable χ.ω s t L ∧
      NativeZeroTable χ.ω.rotate (χ.ω.widthZ - t) (χ.ω.widthZ - s) R ∧
      NativeOneTable χ.ω.rotate (χ.ω.widthZ - t) (χ.ω.widthZ - s) R ∧
      (let f : Fin (χ.ω.width + 1) → Fin (χ.ω.period.toNat + χ.ω.width + 1) :=
          strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1);
        AL.cell.window.proper.submatrix f f = L.initial) ∧
      (let f : Fin (χ.ω.width + 1) → Fin (χ.ω.period.toNat + χ.ω.width + 1) :=
          strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1);
        AR.cell.window.proper.submatrix f f = R.initial) ∧
      (∀ k ≤ χ.ω.width,
        (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hFT).coefficients k =
          PowerSeries.coeff k (L.gauge : PowerSeries CohField)) ∧
      (∀ k ≤ χ.ω.width,
        (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 hFrT).coefficients k =
          PowerSeries.coeff k (R.gauge : PowerSeries CohField)) ∧
      (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) =
        centralNativeCellProduct χ.ω ∧
      L.one.physicalInverse 0 (Fin.last χ.ω.width) ≠ 0 ∧ cL ≠ 0 ∧ cR ≠ 0 ∧
      H8NativePairLaws (χ.ω.period.toNat + χ.ω.width) L R (centralNativeCellProduct χ.ω) cL cR ∧
      H8NativePairLaws (χ.ω.period.toNat + χ.ω.width) R L (centralNativeCellProduct χ.ω) cR cL ∧
      Nonempty (PairBoardDataCorner (χ.ω.period.toNat + χ.ω.width) χ.ω.width L R
        (centralNativeCellProduct χ.ω)) ∧
      (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (χ.ω.compose χ.D)),
        IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.widthZ →
          Xw Y x = Xw χ.ω.E x ∧ Yw Y x = Yw χ.ω.E x) ∧
      (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate (χ.ω.compose χ.D))),
        IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.rotate.widthZ →
          Xw Y x = Xw χ.ω.rotate.E x ∧ Yw Y x = Yw χ.ω.rotate.E x) ∧
      (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (χ.ω.compose χ.D)),
        IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ k ≤ χ.ω.width,
          (cellPhysicalCoframe (χ.ω.compose χ.D)).coeff k = (cellPhysicalCoframe Y).coeff k) ∧
      (∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate (χ.ω.compose χ.D))),
        IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ k ≤ χ.ω.width,
          (cellPhysicalCoframe (rotate (χ.ω.compose χ.D))).coeff k =
            (cellPhysicalCoframe Y).coeff k) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hp : 0 < χ.ω.period.toNat := by omega
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h : (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1.2
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g, hg1, hgs, hc, pL, pR⟩ := placed_of_interior_cell hω hq hD hdisc hx
  obtain ⟨-, hwL, ⟨AL⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc ⟨x, hx⟩
    hF rfl hFT (Or.inl rfl) pL
  obtain ⟨-, hwR, ⟨AR⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc ⟨x, hx⟩
    hFr (cellSchur_rotate _) hFrT (Or.inl rfl) pR
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  have hE : IsConnectedSkew χ.ω.E := hωn.1.1.1
  have hEr : IsConnectedSkew χ.ω.rotate.E := isConnectedSkew_rotate hE
  have hηr : χ.ω.rotate.IsLegalNonempty := hωn.rotate
  have hphr : χ.ω.rotate.IsPhases (χ.ω.widthZ - t) (χ.ω.widthZ - s) := hωn.isPhases_rotate hph
  have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have hlegr : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hneS := phases_ne_of_mixed hωn hph
  have hneR := phases_ne_of_mixed hηr hphr
  obtain ⟨IF, hIF⟩ : ∃ IF : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      AL.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1)) = IF :=
    ⟨_, rfl⟩
  obtain ⟨IR, hIR⟩ : ∃ IR : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField,
      AR.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1)) = IR :=
    ⟨_, rfl⟩
  obtain ⟨N', hgN0, hiN, tN', oN'⟩ := exists_native_read hωn hph hneS rfl (coframeGauge hE) IF
  obtain ⟨O', hgO0, hiO, tO', oO'⟩ :=
    exists_native_read hηr hphr hneR hwr (coframeGauge hEr) IR
  have hgN : (N'.gauge : PowerSeries CohField) = coframeSeries χ.ω.E := by rw [hgN0]; rfl
  have hgO : (O'.gauge : PowerSeries CohField) = coframeSeries (rotate χ.ω.E) := by rw [hgO0]; rfl
  have hcF := one_table_corner_ne_zero hωn hph hneS rfl N' oN'
  have hwn' : χ.ω.width ≤ n' := by omega
  have gF : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (χ.ω.compose χ.D)).2 hFT).coefficients k =
        PowerSeries.coeff k (N'.gauge : PowerSeries CohField) := by
    intro k hk
    rw [hgN]
    exact whole_cap_prefix_coframeSeries hω hq hD hFT hwn' hwp k hk
  have gFr : ∀ k ≤ χ.ω.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (χ.ω.compose χ.D))).2 hFrT).coefficients k =
        PowerSeries.coeff k (O'.gauge : PowerSeries CohField) := by
    intro k hk
    rw [hgO]
    exact whole_cap_prefix_coframeSeries_rotate hω hq hD hFrT hwn' hwp k hk
  have hTF : (N'.gauge : PowerSeries CohField) * (O'.gauge : PowerSeries CohField) =
      centralNativeCellProduct χ.ω := by
    rw [hgN, hgO]; exact coframeSeries_product χ.ω
  obtain ⟨YF0, hYF0, -, -, -, -, -, -, hallF, -⟩ :=
    pure_cell_synchronization_of_discrete hω hq hD hD2 hdisc ⟨x, hx⟩ hF rfl
  obtain ⟨YF1, hYF1, -, hYF1sp, hMF1⟩ := source_windows hω hD hD2 hdisc ⟨x, hx⟩ hw1
  have hwinF := windows_all_of_one hF hYF1
    (fun W hW hsp => (hallF W hW hsp).trans (hallF YF1 hYF1 hYF1sp).symm) hMF1
  have hwinFr := windows_comps_rotate hF hwinF
  have hYEF : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (χ.ω.compose χ.D)),
      IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.widthZ →
        Xw Y x = Xw χ.ω.E x ∧ Yw Y x = Yw χ.ω.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hE hYc (hwinF Y hY hYc hsp) h0 h1
  have hYEFr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate (χ.ω.compose χ.D))),
      IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.rotate.widthZ →
        Xw Y x = Xw χ.ω.rotate.E x ∧ Yw Y x = Yw χ.ω.rotate.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hEr hYc (hwinFr Y hY hYc hsp) h0 h1
  have hFpre : ∀ k ≤ χ.ω.width, (cellPhysicalCoframe (χ.ω.compose χ.D)).coeff k =
      (cellPhysicalCoframe χ.ω.E).coeff k ∧
      (cellPhysicalCoframe (rotate (χ.ω.compose χ.D))).coeff k =
        (cellPhysicalCoframe (rotate χ.ω.E)).coeff k := fun k hk =>
    compose_coframe_prefix hω hq hD (by omega)
  have hYDF : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (χ.ω.compose χ.D)),
      IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ k ≤ χ.ω.width,
        (cellPhysicalCoframe (χ.ω.compose χ.D)).coeff k = (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hFpre k hk).1.trans
      (component_coframe_of_windows hω (hwinF Y hY hYc hsp) k hk).1.symm
  have hYDFr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate (χ.ω.compose χ.D))),
      IsConnectedSkew Y → χ.ω.period.toNat ≤ span Y → ∀ k ≤ χ.ω.width,
        (cellPhysicalCoframe (rotate (χ.ω.compose χ.D))).coeff k =
          (cellPhysicalCoframe Y).coeff k :=
    fun Y hY hYc hsp k hk => (hFpre k hk).2.trans
      (by
        have := (component_coframe_of_windows hlegr (hwinFr Y hY hYc hsp) k (by omega)).1
        exact this.symm)
  have hD' : rotate (χ.ω.compose χ.D) = χ.ω.rotate.compose (rotate χ.D) :=
    (MarkedInner.rotate_compose (Finset.card_pos.mp (by omega)) χ.ω).symm
  obtain ⟨PD⟩ := pairBoardData_of_exit_at hωn hph hq hD hD' hFT hFrT hp hwL hwR AL AR
    N' O' (centralNativeCellProduct χ.ω) (S := χ.ω.period.toNat + χ.ω.width)
    (hIF.trans hiN.symm) (hIR.trans hiO.symm) tN' oN' tO' oO' gF gFr hTF hYEF hYEFr hYDF hYDFr
    hcF (by omega)
  have hL := PD.laws
  have hLs := PD.swap.laws
  refine ⟨_, _, hwL, hwR, AL, AR, s, t, hph, N', O', _, _, pL, pR, tN', oN', tO', oO',
    hIF.trans hiN.symm, hIR.trans hiO.symm, gF, gFr, hTF, hcF, ?_, ?_, hL, hLs, ⟨PD⟩, hYEF,
    hYEFr, hYDF, hYDFr⟩
  · exact native_gap_scalar_ne_zero hωn hph rfl N' tN' oN' _ hL.left_gap
  · exact native_gap_scalar_ne_zero hηr hphr hwr O' tO' oO' _ hL.right_gap

end SkewRestorationBash
