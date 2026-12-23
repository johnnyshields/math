/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralSharedTerminal
import SkewRestorationClock.OrdinaryAnchorCoframes
import SkewRestorationClock.OrdinaryNoTailsGauge

/-!
# The occupied rectangle from an actual original cell

Both intrinsic coframes are obtained from the literal placed flags. Only
then is the forward prefix synchronized with the actual parent. No next
boundary return is used to establish the stencil.
-/

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField coframeOf topQuotientOf rowPos colPos
  rowPos_cast colPos_cast row_zero_eq rowPos_lt_span)
open SkewCoframeRigidity.UnitCase (coframeOf_map)

private theorem mapped_physical_coframe {m : ℕ} (E : BetaDiagram (m + 1)) :
    coframeOf physicalLetters E = (physicalCoframe E).map positiveRawEmbedding := by
  rw [physicalCoframe, ← coframeOf_map]
  exact congrArg (fun h => coframeOf h E) (funext positive_map_letter).symm

/-- The common paired product of the native cell, in the fixed-unit raw field. -/
noncomputable def centralNativeCellProduct (η : MarkedInner) : PowerSeries CohField :=
  ((cellPhysicalCoframe η.E * cellPhysicalCoframe (rotate η.E)).map positiveRawEmbedding :
    Polynomial CohField)

/-- The stencil and the proper solve of the same actual full placed child.
Both private cuts and the original ordinal placements remain available for
the central projection and the high-input derivative. -/
structure CentralOccupiedGridReceipt (η : MarkedInner) {D : Diagram} {n c l : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1) where
  rank : ℕ
  child : BetaDiagram (rank + 1)
  connected : child.Connected
  normalized : SkewCoframeRigidity.IsNorm child
  childSpan : SkewCoframeRigidity.Coframe.span child = η.period.toNat + η.width
  before : HasPhysicalSquareCutBefore D c
  after : HasPhysicalSquareCutBefore D (c + ((η.period.toNat + η.width) + 1))
  seats : Fin (rank + 1) ≃ {j : Fin (cellProfile D).1 //
    c ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ c + (η.period.toNat + η.width)}
  rowsPlaced : ∀ i, (rowPos (chartBeta D) (seats i).val : ℤ) = c + child.row i
  colsPlaced : ∀ i, (colPos (chartBeta D) (seats i).val : ℤ) = c + child.col i
  lowerCut : HasSquareCutBefore (rowPos child) (colPos child) (η.width + 1)
  upperCut : HasSquareCutBefore (rowPos child) (colPos child) η.period.toNat
  border : CentralPlacedBorder hTop hw child l
  cell : ActualGridCell (l := l) (p := η.period.toNat) hw
    (wholePhysicalCoframeCap (cellProfile D).2 hTop) (centralNativeCellProduct η)
    (topQuotientOf physicalLetters (chartBeta η.E))
  readout :
    let S := η.period.toNat + η.width
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (border.rows (Sum.inl i)) (border.cols (Sum.inr ()))
    let v := fun j => H (border.rows (Sum.inr ())) (border.cols (Sum.inl j))
    anchorSchur border.inverse b v (H (border.rows (Sum.inr ())) (border.cols (Sum.inr ()))) =
        topQuotientOf physicalLetters (chartBeta η.E) ∧
      cell.forward = windowSeries (placedAnchorOutput border.cols border.inverse b) ∧
      cell.backward = windowSeries (fun i => placedAnchorInput border.rows border.inverse v i.rev) ∧
      cell.window.proper = embeddedNegativeInverse (Function.Embedding.inl.trans border.rows)
        (Function.Embedding.inl.trans border.cols) border.inverse

/-- The occupied stencil and its same actual positioned private inverse. -/
theorem central_pure_cell_occupied_grid_receipt {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C))
    {n c l : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hL : l = η.width + 1 ∨ l = η.period.toNat)
    (hPlaced : PlacedPositiveComponent (chartBeta D) c (c + (η.period.toNat + η.width))) :
    let p := η.period.toNat
    let S := p + η.width
    CellSlotPrivateCut (chartBeta D) c S l ∧
      ∃ hw : c + (S + 1) ≤ n + 1, Nonempty (CentralOccupiedGridReceipt η (l := l) hTop hw) := by
  let p := η.period.toNat
  let S := p + η.width
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  have hp : 0 < p := by have h := hη.period_pos; dsimp only [p]; omega
  have hpS : p ≤ S := Nat.le_add_right _ _
  have hPlaced' := hPlaced
  obtain ⟨_, E₀, _, en₀, hlen₀, ha, hb, e₀, hr₀, _⟩ := hPlaced'
  have hb' : HasPhysicalSquareCutBefore D (c + (S + 1)) := by
    change HasSquareCutBefore (rowPos (chartBeta D)) (colPos (chartBeta D)) (c + (S + 1))
    simpa only [S, p, Nat.add_assoc] using hb
  have hDSpan : SkewCoframeRigidity.Coframe.span (chartBeta D) = n + 1 := by
    apply Int.ofNat_injective
    exact (row_zero_eq (chartBeta D) (cellProfile D).2.zeta_last).symm.trans hTop
  have hSmall : c + (S + 1) ≤ n + 1 := by
    have hrow := hr₀ 0
    rw [row_zero_eq E₀ en₀] at hrow
    have hlt := rowPos_lt_span (chartBeta D) (e₀ 0).val
    rw [hDSpan] at hlt
    omega
  have hlocal {m : ℕ} (E : BetaDiagram (m + 1)) (he : E.Connected)
      (en : SkewCoframeRigidity.IsNorm E) (hS : SkewCoframeRigidity.Coframe.span E = S)
      (e : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
          c ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ c + S})
      (hr : ∀ i, (rowPos (chartBeta D) (e i).val : ℤ) = c + E.row i)
      (hc : ∀ i, (colPos (chartBeta D) (e i).val : ℤ) = c + E.col i) :
      ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
        cellProfile Y = ⟨m, connectedBetaProfile E en he⟩ ∧ cellSchur Y = cellSchur η.E ∧
        HasSquareCutBefore (rowPos E) (colPos E) l ∧
        HasSquareCutBefore (rowPos E) (colPos E) (η.width + 1) ∧
        HasSquareCutBefore (rowPos E) (colPos E) p := by
    obtain ⟨Y, hY, hProf, hspan, _, _⟩ := central_actual_component_of_full_placement hD E
      he en hS ha hb' e hr hc
    have hYp : p ≤ span Y := by rw [hspan]; exact hpS
    have hco := (pure_cell_high_whole_iff hη hC hC₂ hdis hD hwhole hY).mp hYp
    have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
    obtain ⟨hLower, hUpper⟩ := legal_coequal_cell_central_squares hη hq hy hco
    unfold chartBeta at hLower hUpper
    rw [hProf, placed_profile_beta_eq] at hLower hUpper
    have hm : HasSquareCutBefore (rowPos E) (colPos E) l := by
      have hl : l = η.width + 1 ∨ l = p := hL
      rcases hl with rfl | rfl
      · exact hLower
      · exact hUpper
    exact ⟨Y, hY, hProf, hco, hm, hLower, hUpper⟩
  refine ⟨?_, hSmall, ?_⟩
  · intro m E he en hlen e hr hc
    have hS : SkewCoframeRigidity.Coframe.span E = S := by omega
    let f := e.trans (Equiv.subtypeEquivRight (fun _ => by rw [hS]))
    exact (hlocal E he en hS f hr hc).choose_spec.2.2.2.1
  obtain ⟨m, E, he, en, hlen, _, _, e, hr, hc⟩ := hPlaced
  have hS : SkewCoframeRigidity.Coframe.span E = S := by omega
  let f := e.trans (Equiv.subtypeEquivRight (fun _ => by rw [hS]))
  obtain ⟨Y, hY, hProf, hco, hcut, hLower, hUpper⟩ := hlocal E he en hS f hr hc
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  obtain ⟨B⟩ := central_placed_border_of_flags hTop hSmall E he en hS (hp.trans_le hpS)
    ha hb' f hr hc hcut
  have hχ : B.scalar = χ := by
    change B.scalar = topQuotientOf physicalLetters (chartBeta η.E)
    rw [B.scalarEq, ← actual_physical_top_quotient_eq hy hη.1.1 hco]
    unfold chartBeta
    rw [hProf, placed_profile_beta_eq]
  let H := physicalRawMatrix (S + 1)
  let b := fun i => H (B.rows (Sum.inl i)) (B.cols (Sum.inr ()))
  let v := fun j => H (B.rows (Sum.inr ())) (B.cols (Sum.inl j))
  let R := windowSeries (placedAnchorOutput B.cols B.inverse b)
  let L := windowSeries (fun i => placedAnchorInput B.rows B.inverse v i.rev)
  have hanchor : anchorSchur B.inverse b v (H (B.rows (Sum.inr ())) (B.cols (Sum.inr ()))) = χ := by
    have htop : anchorSchur B.inverse b v (H (B.rows (Sum.inr ())) (B.cols (Sum.inr ()))) =
        topQuotientOf physicalLetters E := by
      apply central_anchor_eq_physical_top E B.rows B.cols _ _ _ _ B.inverse B.raw_mul
      · intro i
        rw [B.rowCoord i, rowPos_cast, show E.col (Fin.last m) = 0 from en, sub_zero]
      · intro i
        rw [B.colCoord i, colPos_cast, show E.col (Fin.last m) = 0 from en, sub_zero]
      · rw [B.terminalRow, row_zero_eq E en, hS, Fin.val_last]
      · rw [B.leastCol, show E.col (Fin.last m) = 0 from en, Fin.val_zero]
        rfl
    exact htop.trans (B.scalarEq.symm.trans hχ)
  have hread := ordinary_anchor_coframes E hS physicalLetters B.rows B.cols B.terminalRow
    B.leastCol B.rowCoord B.colCoord B.inverse B.raw_mul
  have hYβ : cellPhysicalCoframe Y = physicalCoframe E := by
    change physicalCoframe (profileBetaDiagram (cellProfile Y).2) = _
    rw [hProf, placed_profile_beta_eq]
  have hYrβ : cellPhysicalCoframe (rotate Y) = physicalCoframe E.rotation := by
    have h := congrArg (fun P : AnyProfile => physicalCoframe (profileBetaDiagram P.2))
      (cellProfile_rotate hy)
    change cellPhysicalCoframe (rotate Y) =
      physicalCoframe (profileBetaDiagram (cellProfile Y).2.rotate) at h
    rw [profileBetaDiagram_rotate, hProf, placed_profile_beta_eq] at h
    exact h
  have hcoeff (k : ℕ) (hk : k < p) :
      PowerSeries.coeff k R = positiveRawEmbedding ((cellPhysicalCoframe Y).coeff k) ∧
      PowerSeries.coeff k L = positiveRawEmbedding ((cellPhysicalCoframe (rotate Y)).coeff k) := by
    let i : Fin (S + 1) := ⟨k, by omega⟩
    have hbRead : placedAnchorOutput B.cols B.inverse b i =
        (coframeOf physicalLetters E).coeff i.val := (hread i).1
    have hvRead : placedAnchorInput B.rows B.inverse v i.rev =
        (coframeOf physicalLetters E.rotation).coeff i.val := (hread i).2
    constructor
    · change PowerSeries.coeff i.val R = _
      rw [show PowerSeries.coeff i.val R = placedAnchorOutput B.cols B.inverse b i from
        congrFun (coframe_column_window_series _) i, hbRead, mapped_physical_coframe,
        Polynomial.coeff_map, hYβ]
    · change PowerSeries.coeff i.val L = _
      rw [show PowerSeries.coeff i.val L = placedAnchorInput B.rows B.inverse v i.rev from
        congrFun (coframe_column_window_series _) i, hvRead, mapped_physical_coframe,
        Polynomial.coeff_map, hYrβ]
  obtain ⟨V, _, _, _, hDleft, _, hforward, _, hall, _⟩ :=
    pure_cell_synchronization_of_discrete hη hq hC hC₂ hdis hne hD hwhole
  have hYspan := span_eq_of_cellSchur_eq hy hη.1.1 hco
  have hEspan : span η.E = S := by
    have h := hη.1.span_eq
    have hper := Int.toNat_of_nonneg hη.period_pos.le
    dsimp only [S, p]
    omega
  have hYV := hall Y hY (by rw [hYspan, hEspan]; exact hpS)
  have hYV' := congrArg (fun P : AnyProfile => physicalCoframe (profileBetaDiagram P.2)) hYV
  change cellPhysicalCoframe Y = cellPhysicalCoframe V at hYV'
  have hDspan : span D = n + 1 := Int.ofNat_injective ((span_eq_xi_zero hD).trans hTop)
  have hDcut : HasPhysicalSquareCutBefore D p :=
    nativeCut_of_hwd_pred hD hp (by rw [hDspan]; omega) hDleft
  have hWindow : ∃ W : CellBorderWindow (l := l) hSmall
      (wholePhysicalCoframeCap (cellProfile D).2 hTop).negativeInverse R L χ,
      W.proper = embeddedNegativeInverse (Function.Embedding.inl.trans B.rows)
        (Function.Embedding.inl.trans B.cols) B.inverse := by
    rw [← hχ]
    exact B.placedBorder
  obtain ⟨window, hProper⟩ := hWindow
  have hOwn : ∀ k < p, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k =
      PowerSeries.coeff k R := by
    intro k hk
    let i : Fin (n + 1) := ⟨k, by omega⟩
    have hparent := grid_parent_coeff_eq_original_profile (cellProfile D).2 hTop i
    rw [(no_tail_intrinsic_coframe_pair D hD).1] at hparent
    have hprefix := physical_coframe_coeff_eq_before_cut
      (profileBetaDiagram_connected (cellProfile D).2) hDcut hk
    change (cellPhysicalCoframe D).coeff k = (cellCoframeBeforeCut D p).coeff k at hprefix
    calc
      _ = positiveRawEmbedding ((cellPhysicalCoframe D).coeff k) := hparent
      _ = positiveRawEmbedding ((cellCoframeBeforeCut D p).coeff k) := congrArg _ hprefix
      _ = positiveRawEmbedding ((cellPhysicalCoframe V).coeff k) :=
        congrArg _ (hforward k hk).symm
      _ = PowerSeries.coeff k R := by rw [← hYV', (hcoeff k hk).1]
  have hPair : ∀ k < p, PowerSeries.coeff k (R * L) =
      PowerSeries.coeff k (centralNativeCellProduct η) := by
    intro k hk
    let A := ((cellPhysicalCoframe Y).map positiveRawEmbedding : Polynomial CohField)
    let B' := ((cellPhysicalCoframe (rotate Y)).map positiveRawEmbedding : Polynomial CohField)
    have hprod : PowerSeries.coeff k (R * L) = PowerSeries.coeff k
        ((A : PowerSeries CohField) * (B' : PowerSeries CohField)) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [(hcoeff ij.1 (by omega)).1, (hcoeff ij.2 (by omega)).2]
      simp only [A, B', Polynomial.coeff_coe, Polynomial.coeff_map]
    rw [hprod, ← Polynomial.coe_mul]
    simp only [centralNativeCellProduct, Polynomial.coeff_coe, A, B', ← Polynomial.map_mul,
      Polynomial.coeff_map]
    apply congrArg positiveRawEmbedding
    have hky : k < span Y := by rw [hYspan, hEspan]; omega
    simpa only [mul_comm] using cell_coframe_product_band_of_cellSchur_eq hy hη.1.1 hco hky
  exact ⟨⟨m, E, he, en, hS, ha, hb', f, hr, hc, hLower, hUpper, B,
    ⟨R, L, window, hOwn, hPair⟩, hanchor, rfl, rfl, hProper⟩⟩

/-- At either central-grid boundary, an actual high cell supplies its own
proper cut together with a complete synchronized original stencil window. -/
theorem central_pure_cell_occupied_grid {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C))
    {n c l : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hL : l = η.width + 1 ∨ l = η.period.toNat)
    (hPlaced : PlacedPositiveComponent (chartBeta D) c (c + (η.period.toNat + η.width))) :
    let p := η.period.toNat
    let S := p + η.width
    let χ := topQuotientOf physicalLetters (chartBeta η.E)
    CellSlotPrivateCut (chartBeta D) c S l ∧
      ∃ hw : c + (S + 1) ≤ n + 1,
        Nonempty (ActualGridCell (l := l) (p := p) hw
          (wholePhysicalCoframeCap (cellProfile D).2 hTop) (centralNativeCellProduct η) χ) := by
  obtain ⟨hCut, hw, ⟨A⟩⟩ :=
    central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hdis hne hD hwhole hTop hL hPlaced
  exact ⟨hCut, hw, ⟨A.cell⟩⟩

end SkewRestorationClock
