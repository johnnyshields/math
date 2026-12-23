/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadChildWindow
import SkewRestorationBash.Exit.StraightHeadCentralConst
import SkewRestorationBash.Exit.StraightHeadAggregate
import SkewRestorationBash.Exit.StraightHeadRankConst

/-!
# The central board inside an occupied slot is `𝒞`

Inside a placed child the mate's central words are those of the child `Y`.  The board at that
position is the sorted flag-set determinant on those words, and `Y`'s own central window is balanced
and has the determinant `c` of the middle of the native inner.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

open scoped Classical in
theorem occupied_central_board_det {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d c₀ : ℕ} (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hP : PlacedPositiveComponent (chartBeta H) c₀ (c₀ + (η.period.toNat + η.width)))
    {hA : c₀ + (η.width + 1) + (d + 1) ≤ n + 1}
    (B : CentralReadingBoard hT hA) :
    B.board.det = completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
      η.period.toNat η.width).detA ∧
    B.board.rank = (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat
      η.width).card := by
  obtain ⟨Y, hYc, hYs, hspY, hwords⟩ := placed_child_words hη hq hC hC₂ hd hH hwhole hspan hP
  have hY := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYc
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hwpz : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hspY' : span Y = (η.period.toNat + η.width - 1) + 1 := by omega
  have hTY := cells_top_of_span hY hspY'
  obtain ⟨hYp, -, hYw, -, hdet, hcardM, -⟩ := individual_middle_from_legal_cell hη hq hY hYs
  have hcwY : ∀ i, (η.width + 1 ≤ (wholeProperRows (cellProfile Y).2 hTY i).val ∧
        (wholeProperRows (cellProfile Y).2 hTY i).val < η.width + 1 + (d + 1)) ↔
      (η.width + 1 ≤ (wholeProperCols (cellProfile Y).2 hTY i).val ∧
        (wholeProperCols (cellProfile Y).2 hTY i).val < η.width + 1 + (d + 1)) := by
    intro i
    have h1 := whole_proper_row_int (cellProfile Y).2 hTY i
    have h2 := whole_proper_col_int (cellProfile Y).2 hTY i
    have a1 := hYp i
    have a2 := hYw i
    have e1 : (profileProperCap (cellProfile Y).2).X i = wholeProperRowFlags (cellProfile Y).2 i := rfl
    have e2 : (profileProperCap (cellProfile Y).2).Y i = wholeProperColFlags (cellProfile Y).2 i := rfl
    rw [e1, e2] at a1 a2
    have : η.width + 1 + (d + 1) = η.period.toNat := hp
    constructor <;> rintro ⟨x, y⟩ <;> refine ⟨?_, ?_⟩ <;> omega
  have hwY : η.width + 1 + (d + 1) ≤ (η.period.toNat + η.width - 1) + 1 := by omega
  -- the flag sets of `Y`'s central window
  let R' : Finset (Fin (d + 1)) := Finset.univ.filter fun i => Xw Y ((η.width + 1 + i.val : ℕ) : ℤ) = 1
  let C' : Finset (Fin (d + 1)) := Finset.univ.filter fun i => Yw Y ((η.width + 1 + i.val : ℕ) : ℤ) = 1
  have sY : (span Y : ℤ) = ((η.period.toNat + η.width - 1 + 1 : ℕ) : ℤ) := by
    rw [hspY']
  obtain ⟨k, hRk, hCk, hcY, hdetY⟩ := properWindowDet_eq_setDetK_shift (D := Y) (hT := hTY) hwY R' C'
    (fun i => by
      have := i.isLt
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_rowPos_iff_Xw hY (by omega) (by omega) |>.symm)
    (fun i => by
      have := i.isLt
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_colPos_iff_Yw hY (by omega) (by omega) |>.symm) hcwY
  -- the board of the mate has the same flag sets
  have hspH : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hT
  have hpos : 0 < c₀ + (η.width + 1) := by omega
  have hrows := B.rows_eq hH hpos
  have hcols := B.cols_eq hH hpos
  have eR : B.board.rows = R' := by
    rw [hrows]
    ext i
    simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt
    have hw' := hwords (η.width + 1 + i.val) (by omega)
    have e : ((c₀ + (η.width + 1) + i.val : ℕ) : ℤ) = ((c₀ + (η.width + 1 + i.val) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, hw'.1]
  have eC : B.board.cols = C' := by
    rw [hcols]
    ext i
    simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt
    have hw' := hwords (η.width + 1 + i.val) (by omega)
    have e : ((c₀ + (η.width + 1) + i.val : ℕ) : ℤ) = ((c₀ + (η.width + 1 + i.val) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, hw'.2]
  have hcardR : B.board.rows.card = k := by rw [eR]; exact hRk
  have hcardC : B.board.cols.card = k := by rw [eC]; exact hCk
  refine ⟨?_, ?_⟩
  · rw [B.board.det_eq_setDet, setDet_eq_setDetK,
      setDetK_congr _ _ _ _ hcardR hcardC, setDetK_of_eq eR eC hcardR hcardC hRk hCk, ← hdetY,
      show η.width + 1 + (d + 1) = η.period.toNat from hp,
      properWindowDet_eq_middle _ _ _ _ (by omega), hdet]
  · have hY' : properWindowRank (cellProfile Y).2 hTY (η.width + 1) η.period.toNat =
        (middleSlots (profileProperCap (cellProfile Y).2) η.period.toNat η.width).card := by
      apply properWindowRank_eq_slots
      intro i
      have h1 := whole_proper_row_int (cellProfile Y).2 hTY i
      simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      have hX : (profileProperCap (cellProfile Y).2).X i =
          wholeProperRowFlags (cellProfile Y).2 i := rfl
      rw [hX]
      omega
    have hk : B.board.rank = k := hcardR
    rw [hk, ← hcY]
    have : properWindowRank (cellProfile Y).2 hTY (η.width + 1) η.period.toNat =
        (properWindowRows (cellProfile Y).2 hTY (η.width + 1) (η.width + 1 + (d + 1))).card := by
      unfold properWindowRank
      rw [show η.width + 1 + (d + 1) = η.period.toNat from hp]
    rw [← this, hY', hcardM]

end SkewRestorationBash
