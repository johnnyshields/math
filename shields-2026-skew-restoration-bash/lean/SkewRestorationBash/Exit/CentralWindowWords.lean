/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CentralWindowProjection
import SkewRestorationBash.CentralOccupiedGrid
import SkewRestorationBash.Exit.StraightHeadNativeBoards
import SkewRestorationBash.Exit.MultipleBoardPositions
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary
import SkewRestorationBash.PureCellSynchronization
import SkewRestorationBash.CentralPlacedGeometry
import SkewRestorationBash.Exit.CellsCentralWords
import SkewRestorationBash.Exit.CellsCentralNodes

/-!
# The literal central boards of the mate

The mate's central flags are read off its closed words, so a complete central board is determined
by the words on its window.  The words of the mate on the first `p - 1` positions are those of the
synchronized high cell `Y` (agreement of the first `p` coframe coefficients), the words on the last
`p - 1` positions are those of `Y` through the half-turn, and the words on the window of a grid
occupied by a high component are those of its placed child, which has the profile of `Y`.  So the
boards at the first grid, at the last grid and at an occupied grid are the central board of `Y`;
the turned mate's board at a grid is the turned cell's whenever the mate's board there is the
cell's, by the central window projection.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

/-- Inside a placed full child, a position strictly between its ends is a row flag of the
ambient chart exactly when the child has a row flag at the offset. -/
theorem placed_row_iff {n m : ℕ} {D : BetaDiagram (n + 1)} {E : BetaDiagram (m + 1)}
    (en : SkewCoframeRigidity.IsNorm E) {q : ℕ}
    (ha : HasSquareCutBefore (rowPos D) (colPos D) q)
    (hb : HasSquareCutBefore (rowPos D) (colPos D) (q + SkewCoframeRigidity.Coframe.span E + 1))
    (e : Fin (m + 1) ≃ {j : Fin n //
      q ≤ colPos D j ∧ colPos D j ≤ q + SkewCoframeRigidity.Coframe.span E})
    (hr : ∀ i, (rowPos D (e i).val : ℤ) = q + E.row i)
    {k : ℕ} (hk0 : 0 < k) (hkS : k < SkewCoframeRigidity.Coframe.span E) :
    q + k ∈ Set.range (rowPos D) ↔ k ∈ Set.range (rowPos E) := by
  have hE0 : E.col (Fin.last m) = 0 := en
  constructor
  · rintro ⟨j, hj⟩
    have h1 := ha j
    have h2 := hb j
    have hjc : q ≤ colPos D j ∧ colPos D j ≤ q + SkewCoframeRigidity.Coframe.span E := by
      constructor
      · by_contra hlt
        push Not at hlt
        have := h1.mpr hlt
        omega
      · have := h2.mp (by omega)
        omega
    let i := e.symm ⟨j, hjc⟩
    have hi : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply _)
    have hri := hr i
    rw [hi, hj] at hri
    have hrow : E.row i = (k : ℤ) := by push_cast at hri; omega
    have hne : i ≠ 0 := by
      intro h0
      rw [h0, SkewCoframeRigidity.Coframe.row_zero_eq E en] at hrow
      omega
    obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.mpr hne
    refine ⟨i', ?_⟩
    have := SkewCoframeRigidity.Coframe.rowPos_cast E i'
    rw [hE0, sub_zero, hi', hrow] at this
    exact_mod_cast this
  · rintro ⟨i', hi'⟩
    refine ⟨(e i'.succ).val, ?_⟩
    have h := hr i'.succ
    have := SkewCoframeRigidity.Coframe.rowPos_cast E i'
    rw [hE0, sub_zero, hi'] at this
    omega

theorem placed_col_iff {n m : ℕ} {D : BetaDiagram (n + 1)} {E : BetaDiagram (m + 1)}
    (en : SkewCoframeRigidity.IsNorm E) {q : ℕ}
    (e : Fin (m + 1) ≃ {j : Fin n //
      q ≤ colPos D j ∧ colPos D j ≤ q + SkewCoframeRigidity.Coframe.span E})
    (hc : ∀ i, (colPos D (e i).val : ℤ) = q + E.col i)
    {k : ℕ} (hk0 : 0 < k) (hkS : k < SkewCoframeRigidity.Coframe.span E) :
    q + k ∈ Set.range (colPos D) ↔ k ∈ Set.range (colPos E) := by
  have hE0 : E.col (Fin.last m) = 0 := en
  constructor
  · rintro ⟨j, hj⟩
    have hjc : q ≤ colPos D j ∧ colPos D j ≤ q + SkewCoframeRigidity.Coframe.span E := by omega
    let i := e.symm ⟨j, hjc⟩
    have hi : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply _)
    have hci := hc i
    rw [hi, hj] at hci
    have hcol : E.col i = (k : ℤ) := by push_cast at hci; omega
    have hne : i ≠ Fin.last m := by
      intro h0
      rw [h0, hE0] at hcol
      omega
    obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hne
    refine ⟨i', ?_⟩
    have := SkewCoframeRigidity.Coframe.colPos_cast E i'
    rw [hE0, sub_zero, hi', hcol] at this
    exact_mod_cast this
  · rintro ⟨i', hi'⟩
    refine ⟨(e i'.castSucc).val, ?_⟩
    have h := hc i'.castSucc
    have := SkewCoframeRigidity.Coframe.colPos_cast E i'
    rw [hE0, sub_zero, hi'] at this
    omega


theorem central_board_eq_of_ranges {D D' : Diagram} {n n' a a' d : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hT' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : a + (d + 1) ≤ n + 1} {hw' : a' + (d + 1) ≤ n' + 1}
    (B : CentralReadingBoard hT hw) (B' : CentralReadingBoard hT' hw')
    (hr : ∀ i : Fin (d + 1), a + i.val ∈ Set.range (rowPos (chartBeta D)) ↔
      a' + i.val ∈ Set.range (rowPos (chartBeta D')))
    (hc : ∀ i : Fin (d + 1), a + i.val ∈ Set.range (colPos (chartBeta D)) ↔
      a' + i.val ∈ Set.range (colPos (chartBeta D'))) :
    B.board = B'.board := by
  apply gap_board_eq_of_complete_flags
  · ext i
    rw [B.rows, B'.rows]
    exact hr i
  · ext i
    rw [B.cols, B'.cols]
    exact hc i

theorem central_native_words {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) :
    let p := η.period.toNat
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      span Y = p + η.width ∧
      (∀ k, 0 < k → k < p →
        ((k ∈ Set.range (rowPos (chartBeta H)) ↔ k ∈ Set.range (rowPos (chartBeta Y))) ∧
          (k ∈ Set.range (colPos (chartBeta H)) ↔ k ∈ Set.range (colPos (chartBeta Y))))) ∧
      (∀ k, 0 < k → k < p →
        ((k ∈ Set.range (rowPos (chartBeta (rotate H))) ↔
            k ∈ Set.range (rowPos (chartBeta (rotate Y)))) ∧
          (k ∈ Set.range (colPos (chartBeta (rotate H))) ↔
            k ∈ Set.range (colPos (chartBeta (rotate Y)))))) ∧
      (∀ k, 0 < k → k < p →
        ((span H - k ∈ Set.range (rowPos (chartBeta H)) ↔
            p + η.width - k ∈ Set.range (rowPos (chartBeta Y))) ∧
          (span H - k ∈ Set.range (colPos (chartBeta H)) ↔
            p + η.width - k ∈ Set.range (colPos (chartBeta Y))))) ∧
      (∀ c, PlacedPositiveComponent (chartBeta H) c (c + (p + η.width)) →
        ∀ k, 0 < k → k < p + η.width →
          ((c + k ∈ Set.range (rowPos (chartBeta H)) ↔
              k ∈ Set.range (rowPos (chartBeta Y))) ∧
            (c + k ∈ Set.range (colPos (chartBeta H)) ↔
              k ∈ Set.range (colPos (chartBeta Y))))) := by
  intro p
  obtain ⟨Y, hY, hYs, hYspan, hcutL, hcutR, hlow, hup, hall, -⟩ :=
    pure_cell_synchronization_of_discrete hη hq hC hC2 hd hne hH hwhole
  have hy := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hpz := Int.toNat_of_nonneg hη.period_pos.le
  have hp0 : 0 < p := by have := hη.period_pos; omega
  have hspanH : span H = span C * p + η.width := by
    have hFc := hη.isConnectedSkew_compose hC
    have h1 := span_eq_of_cellSchur_eq hH hFc hwhole
    have h2 := MarkedInner.span_compose_Z hη hC
    have : (span H : ℤ) = ((span C * p + η.width : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2, hpz]
      rfl
    exact_mod_cast this
  have hC2s := two_le_span_of_two_le_card hC hC2
  have hpH : p ≤ span H := by
    have : p ≤ span C * p := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hHcut : HasPhysicalSquareCutBefore H p := nativeCut_of_hwd_pred hH hp0 hpH hcutL
  have hRcut : HasPhysicalSquareCutBefore (rotate H) p :=
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hH) hp0 (by rw [span_rotate]; exact hpH) hcutR
  have hcoefH (i : ℕ) (hi : i < p) :
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe Y).coeff i := by
    have h := physical_coframe_coeff_eq_before_cut
      (profileBetaDiagram_connected (cellProfile H).2) hHcut hi
    change (cellPhysicalCoframe H).coeff i = (cellCoframeBeforeCut H p).coeff i at h
    exact h.trans (hlow i hi).symm
  have hcoefR (i : ℕ) (hi : i < p) :
      (cellPhysicalCoframe (rotate H)).coeff i = (cellPhysicalCoframe (rotate Y)).coeff i := by
    have h := physical_coframe_coeff_eq_before_cut
      (profileBetaDiagram_connected (cellProfile (rotate H)).2) hRcut hi
    change (cellPhysicalCoframe (rotate H)).coeff i =
      (cellCoframeBeforeCut (rotate H) p).coeff i at h
    exact h.trans (hup i hi).symm
  have hw := hη.2.2.1.2
  change (η.width : ℤ) < η.period at hw
  have hwp : η.width < p := by omega
  have hySp : span Y = p + η.width := hYspan
  have hsp1 : 0 < span H := by omega
  have hwordsH (k : ℕ) (hk : k < p) :
      Xw H k = Xw Y k ∧ Yw H k = Yw Y k :=
    cell_words_eq_of_coframe_prefix hH hy (by omega) (by omega)
      (fun i hi => hcoefH i (by omega))
  have hwordsR (k : ℕ) (hk : k < p) :
      Xw (rotate H) k = Xw (rotate Y) k ∧ Yw (rotate H) k = Yw (rotate Y) k :=
    cell_words_eq_of_coframe_prefix (isConnectedSkew_rotate hH) (isConnectedSkew_rotate hy)
      (by rw [span_rotate]; omega) (by rw [span_rotate]; omega)
      (fun i hi => hcoefR i (by omega))
  refine ⟨Y, hY, hYs, hySp, ?_, ?_, ?_, ?_⟩
  · intro k hk0 hk
    have h := hwordsH k hk
    rw [mem_range_rowPos_iff_Xw hH hk0 (by omega), mem_range_rowPos_iff_Xw hy hk0 (by omega),
      mem_range_colPos_iff_Yw hH hk0 (by omega), mem_range_colPos_iff_Yw hy hk0 (by omega),
      h.1, h.2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro k hk0 hk
    have h := hwordsR k hk
    have hr := isConnectedSkew_rotate hH
    have hr' := isConnectedSkew_rotate hy
    rw [mem_range_rowPos_iff_Xw hr hk0 (by rw [span_rotate]; omega),
      mem_range_rowPos_iff_Xw hr' hk0 (by rw [span_rotate]; omega),
      mem_range_colPos_iff_Yw hr hk0 (by rw [span_rotate]; omega),
      mem_range_colPos_iff_Yw hr' hk0 (by rw [span_rotate]; omega), h.1, h.2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro k hk0 hk
    have h := hwordsR k hk
    have e1 := Yw_rotate_eq hH (k := (k : ℤ)) (by omega) (by omega)
    have e2 := Xw_rotate_eq hH (k := (k : ℤ)) (by omega) (by omega)
    have e3 := Yw_rotate_eq hy (k := (k : ℤ)) (by omega) (by omega)
    have e4 := Xw_rotate_eq hy (k := (k : ℤ)) (by omega) (by omega)
    have hc1 : ((span H - k : ℕ) : ℤ) = (span H : ℤ) - k := by omega
    have hc2 : ((p + η.width - k : ℕ) : ℤ) = (span Y : ℤ) - k := by omega
    rw [mem_range_rowPos_iff_Xw hH (by omega) (by omega),
      mem_range_rowPos_iff_Xw hy (by omega) (by omega),
      mem_range_colPos_iff_Yw hH (by omega) (by omega),
      mem_range_colPos_iff_Yw hy (by omega) (by omega), hc1, hc2, ← e1, ← e3, ← e2, ← e4,
      h.1, h.2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro c hP k hk0 hk
    obtain ⟨m, E, he, en, hlen, hcutq, hcutt, e, hr, hc⟩ := hP
    have hS : SkewCoframeRigidity.Coframe.span E = p + η.width := by omega
    let f := e.trans (Equiv.subtypeEquivRight (fun _ => by rw [hS]))
    have hb' : HasPhysicalSquareCutBefore H (c + ((p + η.width) + 1)) := by
      change HasSquareCutBefore (rowPos (chartBeta H)) (colPos (chartBeta H))
        (c + ((p + η.width) + 1))
      simpa only [Nat.add_assoc] using hcutt
    obtain ⟨Y', hY', hProf, hspan', -, -⟩ :=
      central_actual_component_of_full_placement hH E he en hS hcutq hb' f hr hc
    have hYY := hall Y' hY' (by rw [hspan']; omega)
    have hprof : cellProfile Y = ⟨m, connectedBetaProfile E en he⟩ := hYY.symm.trans hProf
    have hrowY : k ∈ Set.range (rowPos (chartBeta Y)) ↔ k ∈ Set.range (rowPos E) := by
      unfold chartBeta
      rw [hprof, placed_profile_beta_eq]
    have hcolY : k ∈ Set.range (colPos (chartBeta Y)) ↔ k ∈ Set.range (colPos E) := by
      unfold chartBeta
      rw [hprof, placed_profile_beta_eq]
    have hcutt' : HasSquareCutBefore (rowPos (chartBeta H)) (colPos (chartBeta H))
        (c + SkewCoframeRigidity.Coframe.span E + 1) := by
      rw [← hlen]; exact hcutt
    exact ⟨(placed_row_iff en hcutq hcutt' e hr hk0 (by omega)).trans hrowY.symm,
      (placed_col_iff en e hc hk0 (by omega)).trans hcolY.symm⟩


/-- **The initial, terminal and cell-central boards are the central board of the high cell.**
Every complete central board of the mate at the first grid, at the last grid, and at a grid whose
period is occupied by a high component reads the central flags of the synchronized cell `Y`
literally, and the turned mate's board at any grid is the turned cell's whenever the mate's board at
that grid is the cell's. -/
theorem central_window_literal {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) {n d : ℕ}
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      span Y = η.period.toNat + η.width ∧
      ∃ (nY : ℕ) (hYT : (cellProfile Y).2.xi 0 = ((nY + 1 : ℕ) : ℤ))
        (hYw : (η.width + 1) + (d + 1) ≤ nY + 1)
        (hYrT : (cellProfile (rotate Y)).2.xi 0 = ((nY + 1 : ℕ) : ℤ))
        (BY : CentralReadingBoard hYT hYw) (BY' : CentralReadingBoard hYrT hYw),
      ∀ j, j < span C → ∀
        (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
        (Hj : CentralReadingBoard hHT hA) (Hj' : CentralReadingBoard hHrT hA),
        (j = 0 → Hj.board = BY.board ∧ Hj'.board = BY'.board) ∧
        (j + 1 = span C → Hj.board = BY.board) ∧
        (PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) → Hj.board = BY.board) ∧
        (Hj.board = BY.board → Hj'.board = BY'.board) := by
  classical
  obtain ⟨Y, hY, hYs, hYspan, hinit, hinitR, hterm, hcell⟩ :=
    central_native_words hη hq hC hC₂ hd hne hH hwhole
  have hy := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hspan : span H = n + 1 := by
    have := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [hHT] at this
    exact_mod_cast this
  obtain ⟨hN, hfit⟩ := cells_window_fit hη hC hH hwhole hspan hp
  have hF := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hH hF hwhole).symm
  have hFT := cells_top_of_span hF hspanF
  have hFrT := cells_top_of_span (isConnectedSkew_rotate hF) (span_rotate.trans hspanF)
  have hC2s := two_le_span_of_two_le_card hC hC₂
  have hpz := Int.toNat_of_nonneg hη.period_pos.le
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hYtop : span Y = (span Y - 1) + 1 := by
    have := span_pos hy; omega
  have hYT := cells_top_of_span hy hYtop
  have hYrT := cells_top_of_span (isConnectedSkew_rotate hy) (span_rotate.trans hYtop)
  have hYw : (η.width + 1) + (d + 1) ≤ (span Y - 1) + 1 := by omega
  -- the cell's own central boards, from its two legal central squares
  obtain ⟨hcl, hcu⟩ := legal_coequal_cell_central_squares hη hq hy hYs
  obtain ⟨BY⟩ := central_actual_free_diagonal_of_cuts hYT hYw hcl
    (by rw [hp]; exact hcu)
  have hYs' : cellSchur (rotate Y) = cellSchur η.rotate.E := by
    rw [cellSchur_rotate, hYs]
    exact (cellSchur_rotate η.E).symm
  obtain ⟨hcl', hcu'⟩ := legal_coequal_cell_central_squares (MarkedInner.isLegal_rotate hη)
    (by rwa [MarkedInner.period_rotate]) (isConnectedSkew_rotate hy) hYs'
  rw [MarkedInner.width_rotate] at hcl'
  have hcu'' : HasPhysicalSquareCutBefore (rotate Y) η.period.toNat := hcu'
  obtain ⟨BY'⟩ := central_actual_free_diagonal_of_cuts hYrT hYw hcl'
    (by rw [hp]; exact hcu'')
  refine ⟨Y, hY, hYs, hYspan, span Y - 1, hYT, hYw, hYrT, BY, BY', ?_⟩
  intro j hj hA Hj Hj'
  have hk0 : 0 < span C := by omega
  have hrowcol (D D' : Diagram) {n n' a a' : ℕ}
      {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
      {hT' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
      {hw : a + (d + 1) ≤ n + 1} {hw' : a' + (d + 1) ≤ n' + 1}
      (B : CentralReadingBoard hT hw) (B' : CentralReadingBoard hT' hw')
      (h : ∀ i : Fin (d + 1),
        (a + i.val ∈ Set.range (rowPos (chartBeta D)) ↔
          a' + i.val ∈ Set.range (rowPos (chartBeta D'))) ∧
        (a + i.val ∈ Set.range (colPos (chartBeta D)) ↔
          a' + i.val ∈ Set.range (colPos (chartBeta D')))) :
      B.board = B'.board :=
    central_board_eq_of_ranges B B' (fun i => (h i).1) (fun i => (h i).2)
  have hlt (i : Fin (d + 1)) : η.width + 1 + i.val < η.period.toNat := by
    have := i.isLt; omega
  have hinitB : ∀ (hA0 : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (B : CentralReadingBoard hHT hA0), B.board = BY.board := by
    intro hA0 B
    refine hrowcol H Y B BY fun i => ?_
    have h := hinit (η.width + 1 + i.val) (by omega) (hlt i)
    rw [show 0 * η.period.toNat + (η.width + 1) + i.val = η.width + 1 + i.val by omega]
    exact h
  have hinitRB : ∀ (hA0 : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (B : CentralReadingBoard hHrT hA0), B.board = BY'.board := by
    intro hA0 B
    refine hrowcol (rotate H) (rotate Y) B BY' fun i => ?_
    have h := hinitR (η.width + 1 + i.val) (by omega) (hlt i)
    rw [show 0 * η.period.toNat + (η.width + 1) + i.val = η.width + 1 + i.val by omega]
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨hinitB hA Hj, hinitRB hA Hj'⟩
  · intro hj1
    refine hrowcol H Y Hj BY fun i => ?_
    have hk := hlt i
    have hspanj : span H = j * η.period.toNat + η.period.toNat + η.width := by
      rw [show span H = n + 1 from hspan, hN, ← hj1]; ring
    have h := hterm (η.period.toNat - 1 - i.val) (by omega) (by omega)
    rw [show span H - (η.period.toNat - 1 - i.val) = j * η.period.toNat + (η.width + 1) + i.val
      by omega, show η.period.toNat + η.width - (η.period.toNat - 1 - i.val) = η.width + 1 + i.val
      by omega] at h
    exact h
  · intro hP
    refine hrowcol H Y Hj BY fun i => ?_
    have h := hcell (j * η.period.toNat) hP (η.width + 1 + i.val) (by omega)
      (by have := hlt i; omega)
    rw [show j * η.period.toNat + (η.width + 1) + i.val =
      j * η.period.toNat + (η.width + 1 + i.val) by omega]
    exact h
  · intro hb
    obtain ⟨F0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := η.compose C)
      (Or.inl rfl) hk0 hp hFT (hfit 0 hk0)
    obtain ⟨F0'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := rotate (η.compose C))
      (Or.inr (Or.inl rfl)) hk0 hp hFrT (hfit 0 hk0)
    obtain ⟨Fj⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := η.compose C)
      (Or.inl rfl) hj hp hFT hA
    obtain ⟨Fj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := rotate (η.compose C))
      (Or.inr (Or.inl rfl)) hj hp hFrT hA
    obtain ⟨H0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := H)
      (Or.inr (Or.inr (Or.inl rfl))) hk0 hp hHT (hfit 0 hk0)
    obtain ⟨H0'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := rotate H)
      (Or.inr (Or.inr (Or.inr rfl))) hk0 hp hHrT (hfit 0 hk0)
    obtain ⟨-, -, hc⟩ := central_window_projection hη hq hC hH hwhole.symm hj hk0 hp hA
      (hfit 0 hk0) hFT hFrT hHT hHrT Fj F0 Fj' F0' Hj H0 Hj' H0'
    exact (hc.mp (hb.trans (hinitB _ H0).symm)).trans (hinitRB _ H0')


/-- **The turned mate's board at grid `j` is the reflection of the mate's board at grid
`M - 1 - j`.**  Half-turning carries the window `jp + [w + 1, p - 1]` of the turned mate to the
window `(M - 1 - j) p + [w + 1, p - 1]` of the mate, reversing positions and exchanging rows with
columns: the row flags of the turned board at `i` are the column flags of the mate's board at the
reversed index, and conversely. -/
theorem central_reflected_flags {η : MarkedInner} (hη : η.IsLegal) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) {n d j k : ℕ}
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hjk : j + 1 + k = span C)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (Hj' : CentralReadingBoard hHrT hA) (Hk : CentralReadingBoard hHT hB) (i : Fin (d + 1)) :
    (i ∈ Hj'.board.rows ↔ i.rev ∈ Hk.board.cols) ∧
      (i ∈ Hj'.board.cols ↔ i.rev ∈ Hk.board.rows) := by
  have hspan : span H = n + 1 := by
    have := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [hHT] at this
    exact_mod_cast this
  obtain ⟨hN, -⟩ := cells_window_fit hη hC hH hwhole hspan hp
  have hNj : n + 1 = j * η.period.toNat + k * η.period.toNat + η.period.toNat + η.width := by
    rw [hN, ← hjk]; ring
  have hr := isConnectedSkew_rotate hH
  have hi := i.isLt
  have hrev : (i.rev : ℕ) = d - i.val := by simp [Fin.val_rev]
  have hxN : (span (rotate H) : ℤ) = n + 1 := by rw [span_rotate]; exact_mod_cast hspan
  have hcx : (((n + 1 : ℕ) : ℤ) - ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ)) =
      ((k * η.period.toNat + (η.width + 1) + (d - i.val) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (show i.val ≤ d by omega)]
    omega
  have hcx' : (((n + 1 : ℕ) : ℤ) - ((k * η.period.toNat + (η.width + 1) + (d - i.val) : ℕ) : ℤ)) =
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) := by omega
  constructor
  · rw [Hj'.rows i, Hk.cols i.rev, hrev,
      mem_range_rowPos_iff_Xw hr (by omega) (by rw [span_rotate]; omega),
      mem_range_colPos_iff_Yw hH (by omega) (by omega),
      Xw_rotate_eq hH (by omega) (by omega)]
    rw [show (span H : ℤ) - ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) =
      ((k * η.period.toNat + (η.width + 1) + (d - i.val) : ℕ) : ℤ) by rw [← hcx]; omega]
  · rw [Hj'.cols i, Hk.rows i.rev, hrev,
      mem_range_colPos_iff_Yw hr (by omega) (by rw [span_rotate]; omega),
      mem_range_rowPos_iff_Xw hH (by omega) (by omega),
      Yw_rotate_eq hH (by omega) (by omega)]
    rw [show (span H : ℤ) - ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) =
      ((k * η.period.toNat + (η.width + 1) + (d - i.val) : ℕ) : ℤ) by rw [← hcx]; omega]

/-- **The central pair equation with the cell's blocks on the right, at every grid.**
With the gauge windows `G` and `C` of the mate and of the turned mate, at every `j < M` the two
actual boards of the mate and of the turned mate satisfy
`G⁻¹ P_{B_j} G + C⁻¹ P_{B'_j} C = G⁻¹ P_{C_Y} G + C⁻¹ P_{C_Y*} C`, where `B'_j` is the reflection of
the mate's board at `M - 1 - j` (`central_reflected_flags`) and `C_Y`, `C_Y*` are the central
boards of the cell and of its half-turn.  The first, last and occupied grids, and the reflected
partner of any grid at which the mate's board is the cell's, carry the cell's boards literally. -/
theorem central_window_equation {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C)) {n d : ℕ}
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      span Y = η.period.toNat + η.width ∧
      ∃ (nY : ℕ) (hYT : (cellProfile Y).2.xi 0 = ((nY + 1 : ℕ) : ℤ))
        (hYw : (η.width + 1) + (d + 1) ≤ nY + 1)
        (hYrT : (cellProfile (rotate Y)).2.xi 0 = ((nY + 1 : ℕ) : ℤ))
        (BY : CentralReadingBoard hYT hYw) (BY' : CentralReadingBoard hYrT hYw),
      ∀ j, j < span C → ∀
        (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
        (Hj : CentralReadingBoard hHT hA) (Hj' : CentralReadingBoard hHrT hA),
        ((toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).inv *
              Hj.board.physicalInverse *
              (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).val +
            (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).inv *
              Hj'.board.physicalInverse *
              (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).val =
          (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).inv *
              BY.board.physicalInverse *
              (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).val +
            (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).inv *
              BY'.board.physicalInverse *
              (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).val) ∧
        (j = 0 → Hj.board = BY.board ∧ Hj'.board = BY'.board) ∧
        (j + 1 = span C → Hj.board = BY.board) ∧
        (PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) → Hj.board = BY.board) ∧
        (Hj.board = BY.board → Hj'.board = BY'.board) ∧
        (∀ k (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
          (Hk : CentralReadingBoard hHT hB), j + 1 + k = span C → ∀ i : Fin (d + 1),
            (i ∈ Hj'.board.rows ↔ i.rev ∈ Hk.board.cols) ∧
              (i ∈ Hj'.board.cols ↔ i.rev ∈ Hk.board.rows)) := by
  classical
  obtain ⟨Y, hY, hYs, hYspan, nY, hYT, hYw, hYrT, BY, BY', hlit⟩ :=
    central_window_literal hη hq hC hC₂ hd hne hH hwhole hp hHT hHrT
  refine ⟨Y, hY, hYs, hYspan, nY, hYT, hYw, hYrT, BY, BY', ?_⟩
  intro j hj hA Hj Hj'
  have hspan : span H = n + 1 := by
    have := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [hHT] at this
    exact_mod_cast this
  obtain ⟨-, hfit⟩ := cells_window_fit hη hC hH hwhole hspan hp
  have hF := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact (span_eq_of_cellSchur_eq hH hF hwhole).symm
  have hFT := cells_top_of_span hF hspanF
  have hFrT := cells_top_of_span (isConnectedSkew_rotate hF) (span_rotate.trans hspanF)
  have hk0 : 0 < span C := by omega
  obtain ⟨F0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := η.compose C)
    (Or.inl rfl) hk0 hp hFT (hfit 0 hk0)
  obtain ⟨F0'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := rotate (η.compose C))
    (Or.inr (Or.inl rfl)) hk0 hp hFrT (hfit 0 hk0)
  obtain ⟨Fj⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := η.compose C)
    (Or.inl rfl) hj hp hFT hA
  obtain ⟨Fj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := rotate (η.compose C))
    (Or.inr (Or.inl rfl)) hj hp hFrT hA
  obtain ⟨H0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := H)
    (Or.inr (Or.inr (Or.inl rfl))) hk0 hp hHT (hfit 0 hk0)
  obtain ⟨H0'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := rotate H)
    (Or.inr (Or.inr (Or.inr rfl))) hk0 hp hHrT (hfit 0 hk0)
  obtain ⟨-, heq, -⟩ := central_window_projection hη hq hC hH hwhole.symm hj hk0 hp hA
    (hfit 0 hk0) hFT hFrT hHT hHrT Fj F0 Fj' F0' Hj H0 Hj' H0'
  obtain ⟨h0, h0'⟩ := (hlit 0 hk0 (hfit 0 hk0) H0 H0').1 rfl
  rw [h0, h0'] at heq
  refine ⟨heq, (hlit j hj hA Hj Hj').1, (hlit j hj hA Hj Hj').2.1, (hlit j hj hA Hj Hj').2.2.1,
    (hlit j hj hA Hj Hj').2.2.2, ?_⟩
  intro k hB Hk hjk i
  exact central_reflected_flags hη hC hH hwhole hp hHT hHrT hjk hA hB Hj' Hk i

/-! ### A concrete instance

The legal mark on the row of four cells with width one has period three.  Composed with the
`2 × 2` square, whose interior is one cell, it gives a mate of span ten with the single central
position of each period, so every hypothesis of `central_window_literal` and of
`central_window_projection` holds jointly. -/

/-- The row `(4)` with a width-one mark of case (a). -/
def cwlMark : MarkedInner where
  E := skewOf [4] []
  W := {(0, 0)}
  v := (0, 3)
  case := .a

/-- The `2 × 2` square. -/
def cwlSrc : Diagram := skewOf [2, 2] []

theorem cwlMark_legal : cwlMark.IsLegal := by decide

theorem cwlMark_period : cwlMark.period.toNat = 3 := by decide

theorem cwlMark_width : cwlMark.width = 1 := by decide

theorem cwlSrc_connected : IsConnectedSkew cwlSrc := by decide

theorem cwlSrc_card : 2 ≤ cwlSrc.card := by decide

theorem cwlSrc_discrete : HasDiscreteInterior cwlSrc := by
  unfold HasDiscreteInterior
  decide

theorem cwlSrc_interior : (SkewRibbonPeriod.interior cwlSrc).Nonempty := by decide

theorem cwlSrc_span : span cwlSrc = 3 := by decide

theorem cwl_span : span (cwlMark.compose cwlSrc) = 9 + 1 := by decide

/-- The hypotheses of `central_window_literal` are jointly satisfiable. -/
theorem central_window_literal_witness :
    let H := cwlMark.compose cwlSrc
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur cwlMark.E ∧
      span Y = cwlMark.period.toNat + cwlMark.width := by
  intro H
  have hη := cwlMark_legal
  have hH := hη.isConnectedSkew_compose cwlSrc_connected
  have hHT := cells_top_of_span hH cwl_span
  have hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans cwl_span)
  have hp : cwlMark.width + 1 + (0 + 1) = cwlMark.period.toNat := by
    rw [cwlMark_width, cwlMark_period]
  obtain ⟨Y, hY, hYs, hYspan, -⟩ := central_window_literal hη (by decide) cwlSrc_connected
    cwlSrc_card cwlSrc_discrete cwlSrc_interior hH rfl hp hHT hHrT
  exact ⟨Y, hY, hYs, hYspan⟩

/-- The projection also applies, at the grids `0` and `1` of the instance. -/
theorem central_window_projection_witness :
    let η := cwlMark
    let H := η.compose cwlSrc
    ∃ (hHT : (cellProfile H).2.xi 0 = ((9 + 1 : ℕ) : ℤ))
      (hHrT : (cellProfile (rotate H)).2.xi 0 = ((9 + 1 : ℕ) : ℤ))
      (hA : (0 * η.period.toNat + (η.width + 1)) + (0 + 1) ≤ 9 + 1)
      (hB : (1 * η.period.toNat + (η.width + 1)) + (0 + 1) ≤ 9 + 1)
      (Hj : CentralReadingBoard hHT hA) (Hk : CentralReadingBoard hHT hB)
      (Hj' : CentralReadingBoard hHrT hA) (Hk' : CentralReadingBoard hHrT hB),
      (Hj.board = Hk.board ↔ Hj'.board = Hk'.board) := by
  intro η H
  have hη := cwlMark_legal
  have hC := cwlSrc_connected
  have hF := hη.isConnectedSkew_compose hC
  have hH := hF
  have hHT := cells_top_of_span hH cwl_span
  have hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans cwl_span)
  have hp : η.width + 1 + (0 + 1) = η.period.toNat := by
    change cwlMark.width + 1 + (0 + 1) = cwlMark.period.toNat
    rw [cwlMark_width, cwlMark_period]
  have hA : (0 * η.period.toNat + (η.width + 1)) + (0 + 1) ≤ 9 + 1 := by
    change (0 * cwlMark.period.toNat + (cwlMark.width + 1)) + (0 + 1) ≤ 9 + 1
    rw [cwlMark_width, cwlMark_period]
    omega
  have hB : (1 * η.period.toNat + (η.width + 1)) + (0 + 1) ≤ 9 + 1 := by
    change (1 * cwlMark.period.toNat + (cwlMark.width + 1)) + (0 + 1) ≤ 9 + 1
    rw [cwlMark_width, cwlMark_period]
    omega
  have hj : 0 < span cwlSrc := by rw [cwlSrc_span]; omega
  have hk : 1 < span cwlSrc := by rw [cwlSrc_span]; omega
  have hFT := cells_top_of_span hF cwl_span
  have hFrT := cells_top_of_span (isConnectedSkew_rotate hF) (span_rotate.trans cwl_span)
  have bx (D : Diagram) (hD : D = η.compose cwlSrc ∨ D = rotate (η.compose cwlSrc) ∨
        D = H ∨ D = rotate H) (i : ℕ) (hi : i < span cwlSrc)
      (hT : (cellProfile D).2.xi 0 = ((9 + 1 : ℕ) : ℤ))
      (hw : (i * η.period.toNat + (η.width + 1)) + (0 + 1) ≤ 9 + 1) :
      Nonempty (CentralReadingBoard hT hw) :=
    cells_board_exists hη (by decide) hC cwlSrc_card cwlSrc_discrete cwlSrc_interior hH rfl hD
      hi hp hT hw
  obtain ⟨Fj⟩ := bx _ (Or.inl rfl) 0 hj hFT hA
  obtain ⟨Fk⟩ := bx _ (Or.inl rfl) 1 hk hFT hB
  obtain ⟨Fj'⟩ := bx _ (Or.inr (Or.inl rfl)) 0 hj hFrT hA
  obtain ⟨Fk'⟩ := bx _ (Or.inr (Or.inl rfl)) 1 hk hFrT hB
  obtain ⟨Hj⟩ := bx _ (Or.inr (Or.inr (Or.inl rfl))) 0 hj hHT hA
  obtain ⟨Hk⟩ := bx _ (Or.inr (Or.inr (Or.inl rfl))) 1 hk hHT hB
  obtain ⟨Hj'⟩ := bx _ (Or.inr (Or.inr (Or.inr rfl))) 0 hj hHrT hA
  obtain ⟨Hk'⟩ := bx _ (Or.inr (Or.inr (Or.inr rfl))) 1 hk hHrT hB
  exact ⟨hHT, hHrT, hA, hB, Hj, Hk, Hj', Hk',
    (central_window_projection hη (by decide) hC hH rfl hj hk hp hA hB hFT hFrT hHT hHrT
      Fj Fk Fj' Fk' Hj Hk Hj' Hk').2.2⟩


/-- The pair equation of `central_window_equation` holds at every grid of the instance, with the
cell's boards on the right. -/
theorem central_window_equation_witness :
    let H := cwlMark.compose cwlSrc
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur cwlMark.E ∧
      span Y = cwlMark.period.toNat + cwlMark.width := by
  intro H
  have hη := cwlMark_legal
  have hH := hη.isConnectedSkew_compose cwlSrc_connected
  have hHT := cells_top_of_span hH cwl_span
  have hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans cwl_span)
  have hp : cwlMark.width + 1 + (0 + 1) = cwlMark.period.toNat := by
    rw [cwlMark_width, cwlMark_period]
  obtain ⟨Y, hY, hYs, hYspan, -⟩ := central_window_equation hη (by decide) cwlSrc_connected
    cwlSrc_card cwlSrc_discrete cwlSrc_interior hH rfl hp hHT hHrT
  exact ⟨Y, hY, hYs, hYspan⟩

end SkewRestorationBash
