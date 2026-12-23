/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralPrefixReference
import SkewRestorationClock.CentralOriginalGrid

/-!
# The literal central board in an original directed reading

The window is selected from the actual two flag lists. The diagonal is in
its original whole's gauge: neither gauge is obtained from the central
board's own isolated creation solve.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast row_zero_eq
  topQuotientOf)

/-- The complete central window, including its literal row and column
memberships and its diagonal in the reading's actual whole operator. -/
structure CentralReadingBoard {D : Diagram} {n a d : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : a + (d + 1) ≤ n + 1) where
  board : OrdinaryGapBoard (physicalRawMatrix (d + 1))
  rows : ∀ i : Fin (d + 1), i ∈ board.rows ↔ a + i.val ∈ Set.range (rowPos (chartBeta D))
  cols : ∀ i : Fin (d + 1), i ∈ board.cols ↔ a + i.val ∈ Set.range (colPos (chartBeta D))
  diagonal :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    let U := (↑C.gauge⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
    let V := (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
    C.normalized.submatrix (strideWindow hw) (strideWindow hw) =
      U.submatrix (strideWindow hw) (strideWindow hw) * board.physicalInverse *
        V.submatrix (strideWindow hw) (strideWindow hw)

/-- At a central interval outside a full child, the two ambient square
cuts supply the whole reading's actual central board. -/
theorem central_actual_free_diagonal_of_cuts {D : Diagram} {n a d : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : a + (d + 1) ≤ n + 1)
    (ha : HasPhysicalSquareCutBefore D a) (hb : HasPhysicalSquareCutBefore D (a + (d + 1))) :
    Nonempty (CentralReadingBoard hTop hw) := by
  let P := (cellProfile D).2
  let r := wholeProperRows P hTop
  let c := wholeProperCols P hTop
  let V := wholeProperInverse P
  let C := wholePhysicalCoframeCap P hTop
  have hcut (s : ℕ) (hs : HasPhysicalSquareCutBefore D s) :
      HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) s := by
    intro i
    change (wholeProperRows P hTop i).val < s ↔ (wholeProperCols P hTop i).val < s
    rw [grid_row_coordinates, grid_col_coordinates]
    exact hs i
  have hlaws := whole_proper_inverse_laws P hTop
  obtain ⟨B, hB, hr, hc⟩ := central_gap_board_of_physical_cuts hw r c V hlaws.1 hlaws.2
    (hcut a ha) (hcut (a + (d + 1)) hb)
  have hG : C.negativeInverse = embeddedNegativeInverse r c V := grid_whole_inverse_eq P hTop
  have hlo : HasPhysicalInverseCut C.negativeInverse a := by
    rw [hG]
    exact physical_embedded_inverse_has_cut r c V _ (hcut a ha) hlaws.1 hlaws.2
  have hhi : HasPhysicalInverseCut C.negativeInverse (a + (d + 1)) := by
    rw [hG]
    exact physical_embedded_inverse_has_cut r c V _ (hcut (a + (d + 1)) hb) hlaws.1 hlaws.2
  have hdiag := cap_central_diagonal_of_cuts C hw hlo hhi
  rw [hG, ← hB] at hdiag
  refine ⟨⟨B, ?_, ?_, hdiag⟩⟩
  · intro j
    rw [hr j]
    constructor
    · rintro ⟨i, he⟩
      have hval := congrArg Fin.val he
      change (r i).val = a + j.val at hval
      exact ⟨i, (grid_row_coordinates P hTop i).symm.trans hval⟩
    · rintro ⟨i, he⟩
      refine ⟨i, Fin.ext ?_⟩
      change (r i).val = a + j.val
      exact (grid_row_coordinates P hTop i).trans he
  · intro j
    rw [hc j]
    constructor
    · rintro ⟨i, he⟩
      have hval := congrArg Fin.val he
      change (c i).val = a + j.val at hval
      exact ⟨i, (grid_col_coordinates P hTop i).symm.trans hval⟩
    · rintro ⟨i, he⟩
      refine ⟨i, Fin.ext ?_⟩
      change (c i).val = a + j.val
      exact (grid_col_coordinates P hTop i).trans he

/-- Inside a full child, restrict its same actual proper inverse and keep
both original flag lists. The bordered pole term is cancelled only in
these normalized central outputs by the established own prefix. -/
theorem central_actual_occupied_diagonal_of_receipt {η : MarkedInner}
    {D : Diagram} {n c d : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hBand : (c + (η.width + 1)) + (d + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (l := η.period.toNat) hTop hw) :
    Nonempty (CentralReadingBoard hTop hBand) := by
  let S := η.period.toNat + η.width
  let a := η.width + 1
  let r := Function.Embedding.inl.trans A.border.rows
  let t := Function.Embedding.inl.trans A.border.cols
  let V := A.border.inverse
  have hLoc : a + (d + 1) ≤ S + 1 := by dsimp [a, S]; omega
  have ha : HasSquareCutBefore (fun i => (r i).val) (fun i => (t i).val) a := by
    intro i
    change (A.border.rows (Sum.inl i)).val < a ↔ (A.border.cols (Sum.inl i)).val < a
    rw [A.border.rowCoord, A.border.colCoord]
    exact A.lowerCut i
  have hb : HasSquareCutBefore (fun i => (r i).val) (fun i => (t i).val) (a + (d + 1)) := by
    intro i
    change (A.border.rows (Sum.inl i)).val < η.width + 1 + (d + 1) ↔
      (A.border.cols (Sum.inl i)).val < η.width + 1 + (d + 1)
    rw [A.border.rowCoord, A.border.colCoord, hp]
    exact A.upperCut i
  obtain ⟨B, hB, hr, hc⟩ := central_gap_board_of_physical_cuts hLoc r t V
    A.border.raw_mul A.border.mul_raw ha hb
  have hproper : A.cell.window.proper = embeddedNegativeInverse r t V := A.readout.2.2.2
  let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  let e := strideWindow hw ∘ strideWindow hLoc
  let U := (↑C.gauge⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
  let G := (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
  have project (l : ℕ) (hl : l = a + (d + 1))
      (W : CellBorderWindow (l := l) hw C.negativeInverse A.cell.forward A.cell.backward χ)
      (hcut : HasPhysicalInverseCut W.proper a)
      (hOwn : ∀ j < l, C.coefficients j = PowerSeries.coeff j A.cell.forward) :
      C.normalized.submatrix e e = U.submatrix e e *
        W.proper.submatrix (strideWindow hLoc) (strideWindow hLoc) * G.submatrix e e := by
    subst l
    exact native_central_diagonal_inside_cell hw hLoc (Nat.succ_pos _) C A.cell.forward
      A.cell.backward χ W hcut hOwn
  have hCutP : HasPhysicalInverseCut A.cell.window.proper a := by
    rw [hproper]
    exact physical_embedded_inverse_has_cut r t V a ha A.border.raw_mul A.border.mul_raw
  have hdiag := project η.period.toNat hp.symm A.cell.window hCutP A.cell.own_prefix
  have hmove : strideWindow hw ∘ strideWindow hLoc = strideWindow hBand := by
    funext i
    apply Fin.ext
    change c + (a + i.val) = c + a + i.val
    exact (Nat.add_assoc c a i.val).symm
  change C.normalized.submatrix (strideWindow hw ∘ strideWindow hLoc)
    (strideWindow hw ∘ strideWindow hLoc) =
      U.submatrix (strideWindow hw ∘ strideWindow hLoc) (strideWindow hw ∘ strideWindow hLoc) *
      A.cell.window.proper.submatrix (strideWindow hLoc) (strideWindow hLoc) *
      G.submatrix (strideWindow hw ∘ strideWindow hLoc) (strideWindow hw ∘ strideWindow hLoc) at hdiag
  rw [hmove, hproper, ← hB] at hdiag
  have hChildZero : A.child.col (Fin.last A.rank) = 0 := A.normalized
  have hplaceR (i : Fin A.rank) :
      rowPos (chartBeta D) (A.seats i.succ).val = c + (r i).val := by
    apply Int.ofNat_injective
    have hrow := A.rowsPlaced i.succ
    have hlocal : ((r i).val : ℤ) = A.child.row i.succ := by
      change ((A.border.rows (Sum.inl i)).val : ℤ) = A.child.row i.succ
      rw [A.border.rowCoord i, rowPos_cast, hChildZero, sub_zero]
    change (rowPos (chartBeta D) (A.seats i.succ).val : ℤ) =
      ((c + (r i).val : ℕ) : ℤ)
    rw [Nat.cast_add, hlocal]
    exact hrow
  have hplaceC (i : Fin A.rank) :
      colPos (chartBeta D) (A.seats i.castSucc).val = c + (t i).val := by
    apply Int.ofNat_injective
    have hcol := A.colsPlaced i.castSucc
    have hlocal : ((t i).val : ℤ) = A.child.col i.castSucc := by
      change ((A.border.cols (Sum.inl i)).val : ℤ) = A.child.col i.castSucc
      rw [A.border.colCoord i, colPos_cast, hChildZero, sub_zero]
    change (colPos (chartBeta D) (A.seats i.castSucc).val : ℤ) =
      ((c + (t i).val : ℕ) : ℤ)
    rw [Nat.cast_add, hlocal]
    exact hcol
  have hseatR (j : Fin (d + 1)) : (strideWindow hLoc j).val = a + j.val := rfl
  have hseatBound (j : Fin (d + 1)) : a + j.val < η.period.toNat := by
    have hh := j.isLt
    change η.width + 1 + j.val < η.period.toNat
    omega
  have hScope (j : Fin (d + 1)) : a + j.val ≤ S := by
    have hh := hseatBound j
    dsimp [S]
    omega
  refine ⟨⟨B, ?_, ?_, hdiag⟩⟩
  · intro j
    rw [hr j]
    constructor
    · rintro ⟨i, hi⟩
      have h := congrArg Fin.val hi
      rw [hseatR] at h
      refine ⟨(A.seats i.succ).val, ?_⟩
      calc
        _ = c + (r i).val := hplaceR i
        _ = c + (a + j.val) := congrArg (c + ·) h
        _ = c + a + j.val := (Nat.add_assoc _ _ _).symm
    · rintro ⟨i, hi⟩
      change rowPos (chartBeta D) i = c + a + j.val at hi
      have h₁ : rowPos (chartBeta D) i < c ↔ colPos (chartBeta D) i < c := A.before i
      have h₂ : rowPos (chartBeta D) i < c + (S + 1) ↔
          colPos (chartBeta D) i < c + (S + 1) := A.after i
      have hclo : c ≤ colPos (chartBeta D) i := by
        apply Nat.le_of_not_gt
        intro hx
        have hy := h₁.mpr hx
        omega
      have hchi : colPos (chartBeta D) i ≤ c + S := by
        have hh := hScope j
        have he := h₂.mp (by omega)
        omega
      let u := A.seats.symm ⟨i, hclo, hchi⟩
      have hu : (A.seats u).val = i := congrArg Subtype.val (A.seats.apply_symm_apply _)
      have hne : u ≠ 0 := by
        intro he
        have hh := A.rowsPlaced u
        rw [hu, he, row_zero_eq _ A.normalized, A.childSpan] at hh
        have hsmall := hseatBound j
        omega
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hne
      have hu' : (A.seats k.succ).val = i := by rwa [hk]
      refine ⟨k, Fin.ext ?_⟩
      rw [hseatR]
      have he := hplaceR k
      rw [hu', hi] at he
      omega
  · intro j
    rw [hc j]
    constructor
    · rintro ⟨i, hi⟩
      have h := congrArg Fin.val hi
      rw [hseatR] at h
      refine ⟨(A.seats i.castSucc).val, ?_⟩
      calc
        _ = c + (t i).val := hplaceC i
        _ = c + (a + j.val) := congrArg (c + ·) h
        _ = c + a + j.val := (Nat.add_assoc _ _ _).symm
    · rintro ⟨i, hi⟩
      have hclo : c ≤ colPos (chartBeta D) i := by omega
      have hchi : colPos (chartBeta D) i ≤ c + S := by have := hScope j; omega
      let u := A.seats.symm ⟨i, hclo, hchi⟩
      have hu : (A.seats u).val = i := congrArg Subtype.val (A.seats.apply_symm_apply _)
      have hne : u ≠ Fin.last A.rank := by
        intro he
        have hh := A.colsPlaced u
        rw [hu, he, hChildZero, add_zero] at hh
        have hc₀ : colPos (chartBeta D) i = c := Int.ofNat_injective hh
        have ha₀ : 0 < a := Nat.succ_pos _
        omega
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hne
      have hu' : (A.seats k.castSucc).val = i := by rwa [hk]
      refine ⟨k, Fin.ext ?_⟩
      rw [hseatR]
      have he := hplaceC k
      rw [hu', hi] at he
      omega

/-- The two original boundary returns produce a complete central diagonal
on either branch. The occupied branch uses the same placed child's cut and
normalized pole, not a purported ambient cut inside that cell. -/
theorem central_actual_diagonal_of_grid_returns {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hD : IsConnectedSkew D)
    (hwhole : cellSchur D = cellSchur (η.compose C)) {n c d : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hBand : (c + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hl : GridBoundaryReturn D c (η.period.toNat + η.width) (η.width + 1))
    (hh : GridBoundaryReturn D c (η.period.toNat + η.width) η.period.toNat) :
    Nonempty (CentralReadingBoard hTop hBand) := by
  classical
  let p := η.period.toNat
  let S := p + η.width
  by_cases hOcc : PlacedPositiveComponent (chartBeta D) c (c + S)
  · obtain ⟨_, hw, ⟨A⟩⟩ :=
      central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hd hne hD hwhole hTop
        (Or.inr rfl) hOcc
    exact central_actual_occupied_diagonal_of_receipt hTop hw hp hBand A
  · have vacant (l : ℕ) (h : GridBoundaryReturn D c S l) :
        HasPhysicalSquareCutBefore D (c + l) := by
      change (if decide (PlacedPositiveComponent (chartBeta D) c (c + S)) then
        CellSlotPrivateCut (chartBeta D) c S l else HasPhysicalSquareCutBefore D (c + l)) at h
      simpa [hOcc] using h
    have hRight : HasPhysicalSquareCutBefore D (c + p) := vacant p hh
    have hRight' : HasPhysicalSquareCutBefore D ((c + (η.width + 1)) + (d + 1)) := by
      rw [Nat.add_assoc, hp]
      exact hRight
    exact central_actual_free_diagonal_of_cuts hTop hBand (vacant (η.width + 1) hl) hRight'

end SkewRestorationClock
