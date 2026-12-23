/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralIdentity
import SkewRestorationBash.Exit.StraightHeadRankConst
import SkewRestorationBash.Exit.StraightHeadBudgetRank

/-!
# `a27central:rank` for the pure-cell mate, without central return

The raw matrix itself is the Toeplitz matrix of the physical letters, and
`tr(P_B 𝖧) = -rk B`.  The trace identity of `central_linear_trace_source` at that series gives
`rk Hj + rk Hm = 2 rk 𝒞`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem trace_physicalInverse_raw {d : ℕ} (B : OrdinaryGapBoard (physicalRawMatrix (d + 1))) :
    Matrix.trace (B.physicalInverse * physicalRawMatrix (d + 1)) = -(B.rank : CohField) := by
  rw [B.trace_physicalInverse_mul]
  have : (physicalRawMatrix (d + 1)).submatrix B.rowEmb B.colEmb = B.sortedSquare := rfl
  rw [this, B.sortedInverse_mul_sortedSquare]
  simp

theorem rotate_board_rank_eq {H : Diagram} (hH : IsConnectedSkew H) {n d p w M j : ℕ}
    (hN : n + 1 = M * p + w) (hp : w + 1 + (d + 1) = p) (hj : j < M)
    {hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hA : j * p + (w + 1) + (d + 1) ≤ n + 1}
    {hB : (M - 1 - j) * p + (w + 1) + (d + 1) ≤ n + 1}
    (B' : CentralReadingBoard hTr hA) (Bk : CentralReadingBoard hT hB) :
    B'.board.rank = Bk.board.rank := by
  have hR : B'.board.rows = Bk.board.cols.image Fin.rev := by
    ext i
    rw [rotate_board_rows_iff hH hN hp hj B' Bk i, Finset.mem_image]
    constructor
    · intro h
      exact ⟨Fin.rev i, h, Fin.rev_rev i⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [Fin.rev_rev]
  have hcard := Bk.board.card_rows_eq_card_cols
  change B'.board.rows.card = Bk.board.rows.card
  rw [hR, Finset.card_image_of_injective _ Fin.rev_injective, ← hcard]

open scoped Classical in
theorem central_window_rank_eq_board {D : Diagram} {n a d : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {hw : a + (d + 1) ≤ n + 1}
    (B : CentralReadingBoard hT hw) :
    properWindowRank (cellProfile D).2 hT a (a + (d + 1)) = B.board.rank := by
  have eR : properWindowRows (cellProfile D).2 hT a (a + (d + 1)) =
      B.board.rows.image (shiftFin a hw) := by
    ext x
    simp only [properWindowRows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      have hxa : (wholeProperRows (cellProfile D).2 hT i).val - a < d + 1 := by omega
      refine ⟨⟨(wholeProperRows (cellProfile D).2 hT i).val - a, hxa⟩, ?_, ?_⟩
      · rw [B.rows]
        refine ⟨i, ?_⟩
        simp only [chartBeta]
        rw [← whole_proper_rows_val_eq _ hT]
        omega
      · apply Fin.ext
        simp only [shiftFin]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [B.rows] at hj
      obtain ⟨i, hi⟩ := hj
      simp only [chartBeta] at hi
      refine ⟨i, ?_, ?_⟩
      · rw [whole_proper_rows_val_eq _ hT, hi]
        have := j.isLt
        omega
      · apply Fin.ext
        simp only [shiftFin]
        rw [whole_proper_rows_val_eq _ hT, hi]
  unfold properWindowRank
  rw [eR, Finset.card_image_of_injective _ (shiftFin_strictMono a hw).injective]

open scoped Classical in
theorem cells_central_rank_identity {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTFr : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : j < span C)
    {hA : j * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    {hB : (span C - 1 - j) * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    (Hj : CentralReadingBoard hTH hA) (Hm : CentralReadingBoard hTH hB) :
    Hj.board.rank + Hm.board.rank =
      2 * (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  have h0A : 0 * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1 := by
    have : η.period.toNat ≤ span C * η.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨F0⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) (by omega : 0 < span C) hp hTF h0A
  obtain ⟨Fj⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) hj hp hTF hA
  obtain ⟨Fm⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := η.compose C) (Or.inl rfl) (by omega : span C - 1 - j < span C) hp hTF hB
  obtain ⟨Fj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := rotate (η.compose C)) (Or.inr (Or.inl rfl)) hj hp hTFr hA
  obtain ⟨Hj'⟩ := cells_board_exists hη hq hC hC₂ hd hne hH hwhole
    (D := rotate H) (Or.inr (Or.inr (Or.inr rfl))) hj hp hTHr hA
  -- the trace identity at the physical series
  have hser : powerSeriesToeplitz d (PowerSeries.mk physicalLetters) = physicalRawMatrix (d + 1) := by
    ext a b
    simp [powerSeriesToeplitz, physicalRawMatrix, PowerSeries.coeff_mk]
  have htr := central_linear_trace_source hη hC hH hwhole.symm hp hA hTF hTFr hTH hTHr
    Fj Fj' Hj Hj' (PowerSeries.mk physicalLetters)
  rw [hser, trace_physicalInverse_raw, trace_physicalInverse_raw, trace_physicalInverse_raw,
    trace_physicalInverse_raw] at htr
  have hsum : Hj.board.rank + Hj'.board.rank = Fj.board.rank + Fj'.board.rank := by
    have : ((Hj.board.rank + Hj'.board.rank : ℕ) : CohField) =
        ((Fj.board.rank + Fj'.board.rank : ℕ) : CohField) := by
      push_cast
      linear_combination -htr
    exact_mod_cast this
  -- the source ranks
  have hF0 : F0.board.rank = (middleSlots (profileProperCap (cellProfile η.E).2)
      η.period.toNat η.width).card := by
    have hv : ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (0 * η.period.toNat)
        (0 * η.period.toNat + (η.period.toNat + η.width)) := by
      intro h
      have := cellsStart_zero (η.compose C) η.period.toNat (η.period.toNat + η.width)
      rw [cellsStartIndicator_eq_ite, if_pos h] at this
      omega
    have hgrid : ∀ j, j < span C →
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat := by
      intro j hj
      have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
        (Or.inl rfl)
      have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
        (Or.inr rfl)
      exact ⟨h1.1.1, h2.1.1⟩
    have e1 := vacant_central_window_rank_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF (by omega)
      hTF hN hgrid (by omega : 0 < span C) hv
    have e2 := central_window_rank_eq_board F0
    have h1 : headCutSeq η.period.toNat η.width (2 * 0 + 1) = 0 * η.period.toNat + (η.width + 1) := by
      rw [headCutSeq_odd]; ring
    have h2 : headCutSeq η.period.toNat η.width (2 * 0 + 2) =
        0 * η.period.toNat + (η.width + 1) + (d + 1) := by
      rw [show 2 * 0 + 2 = 2 * 1 from rfl, headCutSeq_even]
      omega
    rw [h1, h2] at e1
    exact e2.symm.trans e1
  have hFj : Fj.board.rank = F0.board.rank :=
    cells_central_boards_rank_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF hp hTF hj Fj F0
  have hFm : Fm.board.rank = F0.board.rank :=
    cells_central_boards_rank_const hη hq hC hC₂ hd hne hF rfl (by omega) hspanF hp hTF
      (by omega : span C - 1 - j < span C) Fm F0
  have hFj' : Fj'.board.rank = Fm.board.rank := rotate_board_rank_eq hF hN hp hj Fj' Fm
  have hHj' : Hj'.board.rank = Hm.board.rank := rotate_board_rank_eq hH hN hp hj Hj' Hm
  rw [hHj', hFj', hFj, hFm, hF0] at hsum
  omega

end SkewRestorationBash
