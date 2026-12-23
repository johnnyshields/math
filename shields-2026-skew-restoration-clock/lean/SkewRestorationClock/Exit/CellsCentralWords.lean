/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralEnergy
import SkewRestorationClock.CentralSourceDiagonals

/-!
# Central words of the mate

The central boards of the mate are constant along the grid, so the words at the central
positions of every period equal the words of the first period, which equal the words of the
actual child.
-/

open scoped Matrix WithZero

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

private theorem cells_val_range_of_flag {I : Type*} {N : ℕ} (r : I ↪ Fin N) (s : I → ℕ)
    (h : ∀ i, (r i).val = s i) (x : Fin N) :
    x ∈ Set.range r ↔ x.val ∈ Set.range s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext ((h i).trans hi)⟩

/-- At every interior position the row and column flags of the beta diagram read the closed
words. -/
theorem cells_beta_flags_iff_words {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    (k ∈ Set.range (rowPos (chartBeta D)) ↔ Xw D (k : ℤ) = 1) ∧
      (k ∈ Set.range (colPos (chartBeta D)) ↔ Yw D (k : ℤ) = 1) := by
  let x : Fin (n + 1) := ⟨k, by omega⟩
  have hr := cells_val_range_of_flag (wholeProperRows (cellProfile D).2 hTop)
    (rowPos (chartBeta D)) (grid_row_coordinates (cellProfile D).2 hTop) x
  have hc := cells_val_range_of_flag (wholeProperCols (cellProfile D).2 hTop)
    (colPos (chartBeta D)) (grid_col_coordinates (cellProfile D).2 hTop) x
  have hTop' := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  have hN : (x.val : ℤ) ≤ span D := by rw [hTop']; exact_mod_cast hkn.trans (Nat.le_succ n)
  have hW := native_beta_words hD (by positivity : (0 : ℤ) ≤ x.val) hN
  have hb := driver_proper_flags (n := n) ⟨D, hTop⟩ x (by exact hk0)
  exact ⟨hr.symm.trans (hb.1.trans hW.1), hc.symm.trans (hb.2.trans hW.2)⟩

theorem cells_bit_eq_of_iff {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a = 1 ↔ b = 1) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem cells_window_fit {η : MarkedInner} (hη : η.IsLegal) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) {n d : ℕ}
    (hspan : span H = n + 1) (hp : η.width + 1 + (d + 1) = η.period.toNat) :
    n + 1 = span C * η.period.toNat + η.width ∧
      ∀ k < span C, k * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1 := by
  have hF := hη.isConnectedSkew_compose hC
  have hN : n + 1 = span C * η.period.toNat + η.width := by
    have hHs : span H = span (η.compose C) := span_eq_of_cellSchur_eq hH hF hwhole
    have hspanZ : (span H : ℤ) = span C * η.period + η.widthZ :=
      hHs ▸ MarkedInner.span_compose_Z hη hC
    have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have : ((n + 1 : ℕ) : ℤ) = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast
      rw [hpZ]
      have h3 : (span H : ℤ) = n + 1 := by exact_mod_cast hspan
      have h4 : η.widthZ = η.width := rfl
      linarith
    exact_mod_cast this
  refine ⟨hN, fun k hk => ?_⟩
  rw [hN]
  obtain ⟨m, hm⟩ : ∃ m, span C = k + 1 + m := ⟨span C - k - 1, by omega⟩
  rw [hm]
  nlinarith

/-- The central words of the mate, in every period, equal the words of the actual child. -/
theorem cells_central_words_gap {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      ∀ k < span C, ∀ i : Fin (d + 1),
        Xw H (((k * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) =
          Xw Y (((η.width + 1) + i.val : ℕ) : ℤ) ∧
        Yw H (((k * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) =
          Yw Y (((η.width + 1) + i.val : ℕ) : ℤ) := by
  obtain ⟨hN, hfit⟩ := cells_window_fit hη hC hH hwhole hspan hp
  obtain ⟨Y, hY, hYs, hLeft, -⟩ := pure_cell_native_both_endpoint_flags hη hq hC hC₂ hd hne hH
    hwhole
  refine ⟨Y, hY, hYs, ?_⟩
  have hHT := cells_top_of_span hH hspan
  have hL : span C - 1 < span C := by omega
  have hbd : ∀ k (hk : k < span C), Nonempty (CentralReadingBoard hHT (hfit k hk)) :=
    fun k hk => cells_board_exists hη hq hC hC₂ hd hne hH hwhole
      (D := H) (Or.inr (Or.inr (Or.inl rfl))) hk hp hHT (hfit k hk)
  let Bk : ∀ k (hk : k < span C), CentralReadingBoard hHT (hfit k hk) := fun k hk => (hbd k hk).some
  let G := wholePhysicalCoframeCap (cellProfile H).2 hHT
  let g := gridCoframeUnit G
  let Bd : ℕ → OrdinaryGapBoard (physicalRawMatrix (d + 1)) := fun k =>
    if hk : k < span C then (Bk k hk).board else (Bk 0 (by omega)).board
  let Wn := cellsWin hHT (η.width + 1) η.period.toNat d
  have hdiag : ∀ k ≤ span C - 1, Wn k =
      normalizedInverse (capSeriesGauge d g) (Bd k).physicalInverse := by
    intro k hk
    have hk' : k < span C := by omega
    have e := CentralReadingBoard.diagonal_series_gauge hHT (hfit k hk') (Bk k hk')
    dsimp only at e
    change cellsWin hHT (η.width + 1) η.period.toNat d k = _
    rw [cellsWin_pos hHT (hfit k hk'), e]
    simp only [Bd, dif_pos hk']
    rfl
  have hE : ∀ q < d + 1,
      let T := ordinaryStrideShift CohField (d + 1) q
      (∑ k ∈ Finset.range (span C - 1), tracePair T T (Wn (k + 1) - Wn k) (Wn (k + 1) - Wn k)) = 0 :=
    fun q hq' => cells_window_energy_zero hη hq hC hC₂ hd hne hH hwhole hM hspan hp ⟨q, hq'⟩
  have hconst := central_boards_constant_of_window_energy Bd g Wn hdiag hE
  have hF := hη.isConnectedSkew_compose hC
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hYS : (span Y : ℤ) = η.period + η.widthZ := by
    rw [span_eq_of_cellSchur_eq hy hη.1.1 hYs]
    exact hη.1.span_eq
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hYtop : span Y = (span Y - 1) + 1 := by
    have := span_pos hy; omega
  have hTopY := cells_top_of_span hy hYtop
  intro k hk i
  have hk0 : 0 < span C := by omega
  have hapos : 0 < (η.width + 1) + i.val := by omega
  have hiq : (η.width + 1) + i.val < η.period.toNat := by
    have := i.isLt; omega
  have hspanY : η.period.toNat + η.width = span Y := by
    have : ((η.period.toNat + η.width : ℕ) : ℤ) = span Y := by
      push_cast; rw [hpZ, hYS]; rfl
    exact_mod_cast this
  have hkY : (η.width + 1) + i.val ≤ span Y - 1 := by omega
  have wk := CentralReadingBoard.word_membership hH hHT (hfit k hk) (Bk k hk) i (by omega)
  have w0 := CentralReadingBoard.word_membership hH hHT (hfit 0 hk0) (Bk 0 hk0) i (by omega)
  obtain ⟨hr, hc, -⟩ := hconst k (by omega)
  simp only [Bd, dif_pos hk, dif_pos hk0] at hr hc
  have bH := cells_beta_flags_iff_words hH hHT (k := (0 * η.period.toNat + (η.width + 1)) + i.val)
    (by omega) (by have := hfit 0 hk0; omega)
  have bY := cells_beta_flags_iff_words hy hTopY (k := (η.width + 1) + i.val) hapos hkY
  have hL := hLeft ((η.width + 1) + i.val) hiq
  have hXH : Xw H (((k * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) =
      Xw H (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) := by
    apply cells_bit_eq_of_iff
    · exact Xw_bit hH (by positivity) (by
        have := hfit k hk; have := i.isLt; rw [hN] at *; push_cast; omega)
    · exact Xw_bit hH (by positivity) (by
        have := hfit 0 hk0; have := i.isLt; rw [hN] at *; push_cast; omega)
    · rw [← wk.1, ← w0.1, hr]
  have hXtopH (m : ℕ) (hm : m ≤ n) : Xw H (m : ℤ) = 0 ∨ Xw H (m : ℤ) = 1 :=
    Xw_bit hH (by positivity) (by rw [(SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT]; exact_mod_cast hm.trans (Nat.le_succ n))
  have hYtopH (m : ℕ) (hm : m ≤ n) : Yw H (m : ℤ) = 0 ∨ Yw H (m : ℤ) = 1 :=
    Yw_bit hH (by positivity) (by rw [(SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT]; exact_mod_cast hm.trans (Nat.le_succ n))
  have hmk : (k * η.period.toNat + (η.width + 1)) + i.val ≤ n := by
    have := hfit k hk; have := i.isLt; omega
  have hm0 : (0 * η.period.toNat + (η.width + 1)) + i.val ≤ n := by
    have := hfit 0 hk0; have := i.isLt; omega
  have hXY : Xw H (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) =
      Xw Y (((η.width + 1) + i.val : ℕ) : ℤ) := by
    apply cells_bit_eq_of_iff (hXtopH _ hm0)
    · exact Xw_bit hy (by positivity) (by rw [(SkewRibbonPeriod.span_eq_xi_zero hy).trans hTopY]; exact_mod_cast hkY.trans (Nat.le_succ _))
    · rw [← bH.1, ← bY.1]
      have := hL.1
      simpa [chartBeta] using this
  have hYY : Yw H (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) =
      Yw Y (((η.width + 1) + i.val : ℕ) : ℤ) := by
    apply cells_bit_eq_of_iff (hYtopH _ hm0)
    · exact Yw_bit hy (by positivity) (by rw [(SkewRibbonPeriod.span_eq_xi_zero hy).trans hTopY]; exact_mod_cast hkY.trans (Nat.le_succ _))
    · rw [← bH.2, ← bY.2]
      have := hL.2
      simpa [chartBeta] using this
  have hYH : Yw H (((k * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) =
      Yw H (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) := by
    apply cells_bit_eq_of_iff (hYtopH _ hmk) (hYtopH _ hm0)
    rw [← wk.2, ← w0.2, hc]
  exact ⟨hXH.trans hXY, hYH.trans hYY⟩
