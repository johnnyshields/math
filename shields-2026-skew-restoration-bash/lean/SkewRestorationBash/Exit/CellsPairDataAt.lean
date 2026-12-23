/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsMateLaws
import SkewRestorationBash.Exit.CellsGeneralStart

/-!
# Pair data and mate laws with each read at its own start offset

`pairBoardData_of_exit` and `mate_pair_laws_of_exit` take both reads of a pair at one offset, the
first grid.  The offset enters only through each read's own receipt: the caps, gauges, native
tables and half-turn relations are offset-free, so each read may start at its own offset (for the
half-turned read of a composite, the mirrored one).  The statements below take a receipt per read
at its own offset and need no placed-component hypothesis.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- The board data of the native pair of a composite and its half-turn, with each read taken at
its own start offset. -/
theorem pairBoardData_of_exit_at {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {A D' : Diagram} (hA : IsConnectedSkew A)
    (hD' : D' = η.rotate.compose (rotate A)) {n cL cR : ℕ}
    (hTopL : (cellProfile (η.compose A)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTopR : (cellProfile D').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hwL : cL + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hwR : cR + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (AL : CentralOccupiedGridReceipt η (c := cL) (l := η.width + 1) hTopL hwL)
    (AR : CentralOccupiedGridReceipt η (c := cR) (l := η.width + 1) hTopR hwR)
    (L R : H8NativeRead η.width) (T : PowerSeries CohField) {S : ℕ}
    (hInitL : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AL.cell.window.proper.submatrix f f = L.initial)
    (hInitR : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AR.cell.window.proper.submatrix f f = R.initial)
    (tL : NativeZeroTable η s t L) (oL : NativeOneTable η s t L)
    (tR : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) R)
    (oR : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) R)
    (gL : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose A)).2 hTopL).coefficients k =
      PowerSeries.coeff k (L.gauge : PowerSeries CohField))
    (gR : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile D').2 hTopR).coefficients k =
      PowerSeries.coeff k (R.gauge : PowerSeries CohField))
    (hT : (L.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField) = T)
    (hYEL : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (η.compose A)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (hYER : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D'),
      IsConnectedSkew Y → η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ →
        Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x)
    (hYDL : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (η.compose A)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe (η.compose A)).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hYDR : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D'),
      IsConnectedSkew Y → η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe D').coeff k =
          (cellPhysicalCoframe Y).coeff k)
    (hcorner : L.one.physicalInverse 0 (Fin.last η.width) ≠ 0)
    (hwS : η.width < S) :
    Nonempty (PairBoardDataCorner S η.width L R T) := by
  subst hD'
  have hF : IsConnectedSkew (η.compose A) := hη.isConnectedSkew_compose hA
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hp2r : 2 ≤ η.rotate.period := hp2
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hFr : IsConnectedSkew (η.rotate.compose (rotate A)) := hηr.isConnectedSkew_compose hAr
  have hstL := phases_ne_of_mixed hη hph
  have hwn : η.width + 1 ≤ n + 1 := by omega
  -- the two cuts at w + 1
  have cutL := (compose_cut_w1 hη.1 hp2 hA).1
  have cutR : HasPhysicalSquareCutBefore (η.rotate.compose (rotate A)) (η.width + 1) := by
    have := (compose_cut_w1 hηr.1 hp2r hAr).1
    rwa [hwr] at this
  -- the two caps and their gauge columns
  obtain ⟨capL, hrL_, hcL_, h0L, hgL⟩ := whole_cap_data hTopL hwn cutL L.gauge gL
  obtain ⟨capR, hrR_, hcR_, h0R, hgR⟩ := whole_cap_data hTopR hwn cutR R.gauge gR
  have cwL : CapWindowFlags η s t capL :=
    source_cap_flags hη hph hp2 hA hTopL rfl hwn capL hrL_ hcL_
  have cwR : CapWindowFlags η.rotate (η.widthZ - t) (η.widthZ - s) capR :=
    source_cap_flags hηr hphr hp2r hAr hTopR hwr hwn capR hrR_ hcR_
  obtain ⟨-, i1, i2, i3, i4⟩ := cap_inclusions_of_words rfl L tL oL capL cwL
  obtain ⟨-, j1, j2, j3, j4⟩ := cap_inclusions_of_words hwr R tR oR capR cwR
  -- gauges
  have hg0 := gauge_const_of_whole_cap hTopL L.gauge (gL 0 (Nat.zero_le _))
  have hh0 := gauge_const_of_whole_cap hTopR R.gauge (gR 0 (Nat.zero_le _))
  -- half-turns of the zero and one boards
  have hturnZ := zero_boards_turn_of_native hη hstL rfl L R tL tR
  have hturnL := one_boards_turn_of_native hη hstL rfl L R oL oR
  have hNNR : ordinaryCapTurn L.zero.physicalInverse = R.zero.physicalInverse := by
    rw [← hturnZ, ordinaryCapTurn_turn]
  have hrev := zero_flags_rev_of_native hη hstL rfl L R tL tR
  have hrevR : (∀ i : Fin (η.width + 1), i ∈ L.zero.rows ↔ i.rev ∈ R.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ L.zero.cols ↔ i.rev ∈ R.zero.rows) := by
    constructor
    · intro i
      have := (hrev.2 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
    · intro i
      have := (hrev.1 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
  -- the reflected initial boards
  obtain ⟨TbL, hITL, hrL', hcL'⟩ := d1_of_receipt_at hη hph rfl hTopL hp hwL hF AL L R hInitL tL hrev
    hYEL
  obtain ⟨TbR, hITR, hrR', hcR'⟩ := d1_of_receipt_at hηr hphr hwr hTopR hp hwR hFr AR R L hInitR tR
    hrevR hYER
  -- the creation columns of the reflected boards
  have hcreate (D : Diagram) (hD : IsConnectedSkew D) {nn c : ℕ}
      (hTop : (cellProfile D).2.xi 0 = ((nn + 1 : ℕ) : ℤ)) (hwnn : η.width ≤ nn)
      (hw' : c + ((η.period.toNat + η.width) + 1) ≤ nn + 1)
      (AP : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw')
      (N : H8NativeRead η.width)
      (hI : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
          strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
        AP.cell.window.proper.submatrix f f = N.initial)
      (hDY : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
        η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k)
      (g : (PowerSeries CohField)ˣ)
      (hg : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
        PowerSeries.coeff k (g : PowerSeries CohField)) :
      (capSeriesGauge η.width g : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ
        Pi.single 0 1 = creationColumn N.initial (physicalRawMatrix (η.width + 1))
          (Pi.single 0 1) := by
    obtain ⟨Y, hYm, hProf, hspan⟩ := receipt_component hD AP
    have hYc : IsConnectedSkew Y :=
      isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hYm
    have hm : (η.period.toNat + η.width - 1) + 1 = η.period.toNat + η.width := by omega
    have hTopY : (cellProfile Y).2.xi 0 = (((η.period.toNat + η.width - 1) + 1 : ℕ) : ℤ) := by
      rw [← SkewRibbonPeriod.span_eq_xi_zero hYc, hspan, hm]
    have hgY := gauge_matches_component hD hYc hTop hTopY hwnn (by omega) g hg
      (hDY Y hYm hYc (by omega))
    obtain ⟨Ib, hIb, hcol⟩ := child_head_creation_at hTop hp hw' AP N hI hProf hm hTopY g hgY
    rw [← hIb]
    exact hcol
  have hcL := hcreate (η.compose A) hF hTopL (by omega) hwL AL L hInitL hYDL L.gauge gL
  have hcR := hcreate (η.rotate.compose (rotate A)) hFr hTopR (by omega) hwR AR R hInitR hYDR
    R.gauge gR
  have hl0 : L.one.physicalInverse 0 (Fin.last η.width) =
      -(-(L.one.physicalInverse 0 (Fin.last η.width))⁻¹)⁻¹ := by
    simp [inv_neg, inv_inv]
  have hlo0 : R.one.physicalInverse 0 (Fin.last η.width) =
      L.one.physicalInverse 0 (Fin.last η.width) := by
    have := congrFun (congrFun hturnL 0) (Fin.last η.width)
    change R.one.physicalInverse (Fin.last η.width).rev (0 : Fin (η.width + 1)).rev = _ at this
    simpa using this
  refine ⟨{
    χ := -(L.one.physicalInverse 0 (Fin.last η.width))⁻¹
    z := L.zero.physicalInverse 0 (Fin.last η.width)
    hT := hT
    capL := capL
    capR := capR
    hc0 := h0L
    hco0 := h0R
    hrL₀ := i1
    hrZ₀ := i2
    hcL₀ := i3
    hcZ₀ := i4
    hroL₀ := j1
    hroZ₀ := j2
    hcoL₀ := j3
    hcoZ₀ := j4
    hg0 := hg0
    hh0 := hh0
    hgL := hgL
    hgR := hgR
    hturnL := hturnL
    hturnZ := hturnZ
    hp := physicalRaw_lowerTriangular _
    hzc := rfl
    hl := hl0
    hlo := hlo0.trans hl0
    TbL := TbL
    TbR := TbR
    hH := physical_raw_turn _
    hITL := hITL
    hITR := hITR
    hNNR := hNNR
    hcL := by rw [hITL]; exact hcL
    hcR := by rw [hITR]; exact hcR
    hhL := capSeriesGauge_last_fixed R.gauge hh0
    hhR := capSeriesGauge_last_fixed L.gauge hg0
    hrL := hrL'
    hcL' := hcL'
    hrR := hrR'
    hcR' := hcR'
    hw := hwS
    hgL' := gauge_prefix_mem_of_cap hwS capL L.gauge hgL
    hgR' := gauge_prefix_mem_of_cap hwS capR R.gauge hgR }⟩

/-- The gauge column of a receipt's read at any start is the creation column of its initial
block. -/
theorem receipt_gauge_column_at {η : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D) {nn c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((nn + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw' : c + ((η.period.toNat + η.width) + 1) ≤ nn + 1)
    (AP : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw')
    (N : H8NativeRead η.width)
    (hI : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
      AP.cell.window.proper.submatrix f f = N.initial)
    (hDY : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k)
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    (capSeriesGauge η.width g : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ
      Pi.single 0 1 = creationColumn N.initial (physicalRawMatrix (η.width + 1))
        (Pi.single 0 1) := by
  obtain ⟨Y, hYm, hProf, hspan⟩ := receipt_component hD AP
  have hYc : IsConnectedSkew Y :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hYm
  have hm : (η.period.toNat + η.width - 1) + 1 = η.period.toNat + η.width := by omega
  have hTopY : (cellProfile Y).2.xi 0 = (((η.period.toNat + η.width - 1) + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hYc, hspan, hm]
  have hgY := gauge_matches_component hD hYc hTop hTopY (by omega) (by omega) g hg
    (hDY Y hYm hYc (by omega))
  obtain ⟨Ib, hIb, hcol⟩ := child_head_creation_at hTop hp hw' AP N hI hProf hm hTopY g hgY
  rw [← hIb]
  exact hcol

/-- The pair laws of the mate's reads with each read at its own start offset. -/
theorem mate_pair_laws_of_exit_at {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {N' O' : H8NativeRead η.width} {T : PowerSeries CohField}
    (DN' : PairBoardDataCorner (η.period.toNat + η.width) η.width N' O' T)
    (tN' : NativeZeroTable η s t N')
    (tO' : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O')
    {H : Diagram} (hH : IsConnectedSkew H) {n cH cHr : ℕ}
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hwH : cH + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hwHr : cHr + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (AH : CentralOccupiedGridReceipt η (c := cH) (l := η.width + 1) hHT hwH)
    (AHr : CentralOccupiedGridReceipt η (c := cHr) (l := η.width + 1) hHrT hwHr)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField))
    (hYEH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (hYEHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ → Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x)
    (hYDH : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe H).coeff k = (cellPhysicalCoframe Y).coeff k)
    (hYDHr : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width, (cellPhysicalCoframe (rotate H)).coeff k = (cellPhysicalCoframe Y).coeff k) :
    ∃ IL IR : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      (let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
          strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
        AH.cell.window.proper.submatrix f f = IL) ∧
      (let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
          strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1);
        AHr.cell.window.proper.submatrix f f = IR) ∧
      H8NativePairLaws (η.period.toNat + η.width) { N' with initial := IL } { O' with initial := IR }
        T (-DN'.χ⁻¹ - DN'.z) (-DN'.χ⁻¹ - DN'.z) := by
  have hstL := phases_ne_of_mixed hη hph
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hrev := zero_flags_rev_of_native hη hstL rfl N' O' tN' tO'
  have hrevR : (∀ i : Fin (η.width + 1), i ∈ N'.zero.rows ↔ i.rev ∈ O'.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ N'.zero.cols ↔ i.rev ∈ O'.zero.rows) := by
    constructor
    · intro i
      have := (hrev.2 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
    · intro i
      have := (hrev.1 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
  obtain ⟨IL, hIL⟩ : ∃ IL : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      AH.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = IL :=
    ⟨_, rfl⟩
  obtain ⟨IR, hIR⟩ : ∃ IR : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField,
      AHr.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = IR :=
    ⟨_, rfl⟩
  refine ⟨IL, IR, hIL, hIR, ?_⟩
  have hTcomm : (↑(O'.gauge * N'.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul, mul_comm]; exact DN'.hT
  have hTdir : (↑(N'.gauge * O'.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul]; exact DN'.hT
  apply mate_pair_laws_of_source DN'.laws
  · obtain ⟨Tb, hIT, hr, hc⟩ := d1_of_receipt_at hη hph rfl hHT hp hwH hH AH
      ({ N' with initial := IL }) O' hIL tN'
      hrev hYEH
    have hg := receipt_gauge_column_at hH hHT hp hwH AH
      ({ N' with initial := IL }) hIL hYDH
      N'.gauge gH
    have := pair_left_initial_of_boards
      ({ N' with initial := IL }) O' Tb
      DN'.hH hIT DN'.hturnZ (by rw [hIT]; exact hg) DN'.hhL hr hc
    rw [hTcomm] at this
    exact this
  · obtain ⟨Tb, hIT, hr, hc⟩ := d1_of_receipt_at hηr hphr hwr hHrT hp hwHr hHr AHr
      ({ O' with initial := IR }) N' hIR tO'
      hrevR hYEHr
    have hg := receipt_gauge_column_at hHr hHrT hp hwHr AHr
      ({ O' with initial := IR }) hIR hYDHr
      O'.gauge gHr
    have := pair_left_initial_of_boards
      ({ O' with initial := IR }) N' Tb
      DN'.hH hIT DN'.hNNR (by rw [hIT]; exact hg) DN'.hhR hr hc
    rw [hTdir] at this
    exact this

/-- The pair data of the opposite orientation: swap the two reads, the caps and the boards. -/
noncomputable def PairBoardDataCorner.swap {S w : ℕ} {L R : H8NativeRead w}
    {T : PowerSeries CohField} (D : PairBoardDataCorner S w L R T) :
    PairBoardDataCorner S w R L T where
  χ := D.χ
  z := D.z
  hT := by rw [mul_comm]; exact D.hT
  capL := D.capR
  capR := D.capL
  hc0 := D.hco0
  hco0 := D.hc0
  hrL₀ := D.hroL₀
  hrZ₀ := D.hroZ₀
  hcL₀ := D.hcoL₀
  hcZ₀ := D.hcoZ₀
  hroL₀ := D.hrL₀
  hroZ₀ := D.hrZ₀
  hcoL₀ := D.hcL₀
  hcoZ₀ := D.hcZ₀
  hg0 := D.hh0
  hh0 := D.hg0
  hgL := D.hgR
  hgR := D.hgL
  hturnL := by rw [← D.hturnL, ordinaryCapTurn_turn]
  hturnZ := by rw [← D.hturnZ, ordinaryCapTurn_turn]
  hp := D.hp
  hzc := by
    have h := congrFun (congrFun D.hNNR 0) (Fin.last w)
    rw [← h]
    have h2 : ordinaryCapTurn L.zero.physicalInverse 0 (Fin.last w) =
        L.zero.physicalInverse (Fin.last w).rev (0 : Fin (w + 1)).rev := rfl
    rw [h2]
    simpa using D.hzc
  hl := D.hlo
  hlo := D.hl
  TbL := D.TbR
  TbR := D.TbL
  hH := D.hH
  hITL := D.hITR
  hITR := D.hITL
  hNNR := D.hturnZ
  hcL := D.hcR
  hcR := D.hcL
  hhL := D.hhR
  hhR := D.hhL
  hrL := D.hrR
  hcL' := D.hcR'
  hrR := D.hrL
  hcR' := D.hcL'
  hw := D.hw
  hgL' := D.hgR'
  hgR' := D.hgL'

/-- **A start at any grid replaces the initial block of a pair of laws.**  Let `DN` be pair data of
the native pair `(N, O)`, `N` the native read of `ω` and `D` a connected read with the whole cap
gauge `N.gauge` on `[0, w]` and a receipt `A` at the start `c`.  Replacing the initial block of `N`
by the window `I` of `A` keeps all pair laws of `(N, O)`; only the left initial law is new, and it
follows from the board of `A`'s child, the creation column and the zero tables. -/
theorem pair_laws_left_initial_core {η ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hwω : ω.width = η.width) {N O : H8NativeRead η.width}
    {T : PowerSeries CohField}
    (DN : PairBoardDataCorner (η.period.toNat + η.width) η.width N O T)
    (tN : NativeZeroTable ω s t N)
    (hrev : (∀ i : Fin (η.width + 1), i ∈ O.zero.rows ↔ i.rev ∈ N.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ O.zero.cols ↔ i.rev ∈ N.zero.rows))
    {D : Diagram} (hD : IsConnectedSkew D) {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (I : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)
    (hI : A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) = I)
    (gD : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hYE : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
        Xw Y x = Xw ω.E x ∧ Yw Y x = Yw ω.E x)
    (hYD : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k) :
    H8NativePairLaws (η.period.toNat + η.width) (nativeWithInitial N I) O T
      (-DN.χ⁻¹ - DN.z) (-DN.χ⁻¹ - DN.z) := by
  have hTcomm : (↑(O.gauge * N.gauge) : PowerSeries CohField) = T := by
    rw [Units.val_mul, mul_comm]; exact DN.hT
  obtain ⟨Tb, hIT, hr, hc⟩ := d1_of_receipt_at hω hph hwω hTop hp hw hD A
    (nativeWithInitial N I) O hI tN hrev hYE
  have hg := receipt_gauge_column_at hD hTop hp hw A (nativeWithInitial N I) hI hYD N.gauge gD
  have hlaw := pair_left_initial_of_boards (nativeWithInitial N I) O Tb DN.hH hIT DN.hturnZ
    (by rw [hIT]; exact hg) DN.hhL hr hc
  have hTcomm' : (↑(O.gauge * (nativeWithInitial N I).gauge) : PowerSeries CohField) = T :=
    hTcomm
  rw [hTcomm'] at hlaw
  have hS := DN.laws
  exact ⟨hS.left_gap, hS.right_gap, hS.left_scalar_omits, hS.right_scalar_omits, hS.zero_omits,
    hS.gap_omits, hlaw, hS.right_initial, hS.left_drive_omits, hS.right_drive_omits⟩

/-- The left initial block of a pair of laws replaced by the window of a start receipt of a read of
the mark, at any grid. -/
theorem pair_laws_left_initial_at {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {N O : H8NativeRead η.width} {T : PowerSeries CohField}
    (DN : PairBoardDataCorner (η.period.toNat + η.width) η.width N O T)
    (tN : NativeZeroTable η s t N)
    (tO : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    {D : Diagram} (hD : IsConnectedSkew D) {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (gD : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hYE : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ →
        Xw Y x = Xw η.E x ∧ Yw Y x = Yw η.E x)
    (hYD : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k) :
    H8NativePairLaws (η.period.toNat + η.width)
      (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O T
      (-DN.χ⁻¹ - DN.z) (-DN.χ⁻¹ - DN.z) := by
  have hrev := zero_flags_rev_of_native hη (phases_ne_of_mixed hη hph) rfl N O tN tO
  exact pair_laws_left_initial_core hη hph rfl DN tN hrev hD hTop hp hw A _ rfl gD hYE hYD

/-- The opposite orientation: the initial block of the half-turned read replaced by the window of a
start receipt of a read of the half-turned mark, at any grid.  The receipt `A` is for the mark
`η` itself, as for every read of the pair. -/
theorem pair_laws_right_initial_at {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {N O : H8NativeRead η.width} {T : PowerSeries CohField}
    (DN : PairBoardDataCorner (η.period.toNat + η.width) η.width N O T)
    (tN : NativeZeroTable η s t N)
    (tO : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    {D : Diagram} (hD : IsConnectedSkew D) {n c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hTop hw)
    (gD : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hYE : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ η.rotate.widthZ →
        Xw Y x = Xw η.rotate.E x ∧ Yw Y x = Yw η.rotate.E x)
    (hYD : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D), IsConnectedSkew Y →
      η.period.toNat ≤ span Y → ∀ k ≤ η.width,
        (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k) :
    H8NativePairLaws (η.period.toNat + η.width)
      (nativeWithInitial O (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) N T
      (-DN.χ⁻¹ - DN.z) (-DN.χ⁻¹ - DN.z) := by
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hrev := zero_flags_rev_of_native hη (phases_ne_of_mixed hη hph) rfl N O tN tO
  have hrevR : (∀ i : Fin (η.width + 1), i ∈ N.zero.rows ↔ i.rev ∈ O.zero.cols) ∧
      (∀ i : Fin (η.width + 1), i ∈ N.zero.cols ↔ i.rev ∈ O.zero.rows) := by
    constructor
    · intro i
      have := (hrev.2 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
    · intro i
      have := (hrev.1 i.rev)
      rw [Fin.rev_rev] at this
      exact this.symm
  exact pair_laws_left_initial_core hηr hphr hwr DN.swap tO hrevR hD hTop hp hw A _ rfl gD hYE hYD

end SkewRestorationBash
