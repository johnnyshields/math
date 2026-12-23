/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadWindowSets
import SkewRestorationBash.Exit.StraightHeadShift
import SkewRestorationBash.Exit.StraightHeadNativeBoards

/-!
# A central window of the proper square is a central reading board

The window of the proper physical square between two square cuts at `a` and `a + d + 1` has the
determinant of any central reading board at `a`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast letterOf)

theorem whole_proper_rows_val_eq {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (i : Fin r) : (wholeProperRows P hT i).val = rowPos (profileBetaDiagram P) i := by
  have hr := rowPos_cast (profileBetaDiagram P) i
  change (rowPos (profileBetaDiagram P) i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  rw [P.zeta_last, sub_zero] at hr
  exact Int.ofNat_inj.mp ((whole_proper_row_int P hT i).trans hr.symm)

theorem whole_proper_cols_val_eq {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (i : Fin r) : (wholeProperCols P hT i).val = colPos (profileBetaDiagram P) i := by
  have hc := colPos_cast (profileBetaDiagram P) i
  change (colPos (profileBetaDiagram P) i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hc
  exact Int.ofNat_inj.mp ((whole_proper_col_int P hT i).trans hc.symm)

/-- Two square cuts balance the window between them. -/
theorem window_balanced_of_cuts {ι : Type*} {row col : ι → ℕ} {a b : ℕ}
    (ha : HasSquareCutBefore row col a) (hb : HasSquareCutBefore row col b) (i : ι) :
    (a ≤ row i ∧ row i < b) ↔ (a ≤ col i ∧ col i < b) := by
  have h1 := ha i
  have h2 := hb i
  constructor <;> rintro ⟨x, y⟩ <;> refine ⟨?_, ?_⟩ <;> omega

theorem setDetK_of_eq {n : ℕ} {R R' C C' : Finset (Fin n)} (eR : R = R') (eC : C = C') {k : ℕ}
    (hR : R.card = k) (hC : C.card = k) (hR' : R'.card = k) (hC' : C'.card = k) :
    setDetK R C k hR hC = setDetK R' C' k hR' hC' := by
  subst eR
  subst eC
  rfl

open scoped Classical in
/-- The central window of the proper physical square equals the determinant of a central reading
board at that position. -/
theorem central_window_det_eq_board {D : Diagram} {n a d : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {hw : a + (d + 1) ≤ n + 1}
    (B : CentralReadingBoard hT hw)
    (hcw : ∀ i, (a ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val < a + (d + 1)) ↔
      (a ≤ (wholeProperCols (cellProfile D).2 hT i).val ∧
        (wholeProperCols (cellProfile D).2 hT i).val < a + (d + 1))) :
    blockDet (Matrix.of fun i j : Fin (cellProfile D).1 =>
        letterOf physicalLetters (((wholeProperRows (cellProfile D).2 hT i).val : ℤ) -
          ((wholeProperCols (cellProfile D).2 hT j).val : ℤ)))
      (fun i => a ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val < a + (d + 1)) = B.board.det := by
  obtain ⟨k, hR, hC, hdet⟩ := proper_window_det_eq_setDetK (cellProfile D).2 hT a (a + (d + 1)) hcw
  rw [hdet]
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
  have eC : properWindowCols (cellProfile D).2 hT a (a + (d + 1)) =
      B.board.cols.image (shiftFin a hw) := by
    ext x
    simp only [properWindowCols, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have ⟨h1, h2⟩ := (hcw i).1 hi
      have hxa : (wholeProperCols (cellProfile D).2 hT i).val - a < d + 1 := by omega
      refine ⟨⟨(wholeProperCols (cellProfile D).2 hT i).val - a, hxa⟩, ?_, ?_⟩
      · rw [B.cols]
        refine ⟨i, ?_⟩
        simp only [chartBeta]
        rw [← whole_proper_cols_val_eq _ hT]
        omega
      · apply Fin.ext
        simp only [shiftFin]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [B.cols] at hj
      obtain ⟨i, hi⟩ := hj
      simp only [chartBeta] at hi
      have hcj : (wholeProperCols (cellProfile D).2 hT i).val = a + j.val := by
        rw [whole_proper_cols_val_eq _ hT, hi]
      refine ⟨i, ?_, ?_⟩
      · apply (hcw i).2
        have := j.isLt
        omega
      · apply Fin.ext
        simp only [shiftFin]
        exact hcj
  have hRc : (B.board.rows.image (shiftFin a hw)).card = k := by rw [← eR]; exact hR
  have hCc : (B.board.cols.image (shiftFin a hw)).card = k := by rw [← eC]; exact hC
  have hk1 : B.board.rows.card = k := by
    rw [← hRc, Finset.card_image_of_injective _ (shiftFin_strictMono a hw).injective]
  have hk2 : B.board.cols.card = k := by
    rw [← hCc, Finset.card_image_of_injective _ (shiftFin_strictMono a hw).injective]
  rw [setDetK_of_eq eR eC hR hC hRc hCc]
  rw [setDetK_shift a hw _ _ hk1 hk2 hRc hCc, B.board.det_eq_setDet, setDet_eq_setDetK]
  exact (setDetK_congr _ _ _ _ hk1 hk2).symm

end SkewRestorationBash
