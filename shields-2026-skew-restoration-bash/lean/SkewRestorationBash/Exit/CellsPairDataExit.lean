/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsGaugeLink
import SkewRestorationBash.Exit.CellsSourceCaps
import SkewRestorationBash.Exit.CellsWholeCap
import SkewRestorationBash.Exit.CellsD1
import SkewRestorationBash.Exit.CellsPairData
import SkewRestorationBash.Exit.CellsPairDataCorner

/-!
# The board data of a native pair from the exit data

Small facts feeding the assembly of `PairBoardData` from a pair of composites and their receipts.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem capSeriesGauge_last_fixed {w : ℕ} (g : (PowerSeries CohField)ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1) :
    (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
      Pi.single (Fin.last w) 1 = Pi.single (Fin.last w) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField)) (w + 1)
    i (Fin.last w) = _
  rw [Shields.toeplitzLower_apply]
  by_cases h : (Fin.last w).val ≤ i.val
  · have hi : i = Fin.last w := Fin.ext (by have := i.isLt; simp at h ⊢; omega)
    subst hi
    simp [hg]
  · have hi : i ≠ Fin.last w := fun h' => h (by rw [h'])
    have h' : ¬ w ≤ i.val := by simpa using h
    simp [h', hi]

theorem physicalRaw_lowerTriangular (w : ℕ) : (physicalRawMatrix (w + 1)).IsLowerTriangular := by
  intro i j hij
  unfold physicalRawMatrix
  rw [Shields.toeplitzLower_apply]
  have : ¬ j.val ≤ i.val := by
    intro h; exact absurd hij (not_lt.mpr (by exact h))
  simp [this]

theorem gauge_const_of_whole_cap {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (g : (PowerSeries CohField)ˣ)
    (h0 : (wholePhysicalCoframeCap (cellProfile D).2 hN).coefficients 0 =
      PowerSeries.coeff 0 (g : PowerSeries CohField)) :
    PowerSeries.constantCoeff (g : PowerSeries CohField) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h0, whole_cap_coefficients_eq hN]
  exact embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hN)

theorem ordinaryCapTurn_turn {w : ℕ} (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapTurn (ordinaryCapTurn P) = P := by
  apply Matrix.ext
  intro i j
  change P i.rev.rev j.rev.rev = P i j
  rw [Fin.rev_rev, Fin.rev_rev]

/-- The board data of the native pair of a composite and its half-turn, from the exit data. -/
theorem pairBoardData_of_exit {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {A D' : Diagram} (hA : IsConnectedSkew A)
    (hD' : D' = η.rotate.compose (rotate A)) {n : ℕ}
    (hTopL : (cellProfile (η.compose A)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTopR : (cellProfile D').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pL : PlacedPositiveComponent (chartBeta (η.compose A)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pR : PlacedPositiveComponent (chartBeta D') η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AL : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTopL hw)
    (AR : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTopR hw)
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
  obtain ⟨TbL, hITL, hrL', hcL'⟩ := d1_of_receipt hη hph rfl hTopL hp hw pL hF AL L R hInitL tL hrev
    hYEL
  obtain ⟨TbR, hITR, hrR', hcR'⟩ := d1_of_receipt hηr hphr hwr hTopR hp hw pR hFr AR R L hInitR tR
    hrevR hYER
  -- the creation columns of the reflected boards
  have hcreate (D : Diagram) (hD : IsConnectedSkew D) {nn : ℕ}
      (hTop : (cellProfile D).2.xi 0 = ((nn + 1 : ℕ) : ℤ)) (hwnn : η.width ≤ nn)
      (hw' : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ nn + 1)
      (pP : PlacedPositiveComponent (chartBeta D) η.period.toNat
        (η.period.toNat + (η.period.toNat + η.width)))
      (AP : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hTop hw')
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
    obtain ⟨Ib, hIb, hcol⟩ := child_head_creation hTop hp hw' pP AP N hI hProf hm hTopY g hgY
    rw [← hIb]
    exact hcol
  have hcL := hcreate (η.compose A) hF hTopL (by omega) hw pL AL L hInitL hYDL L.gauge gL
  have hcR := hcreate (η.rotate.compose (rotate A)) hFr hTopR (by omega) hw pR AR R hInitR hYDR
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

end SkewRestorationBash
