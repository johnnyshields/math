/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCapCreation
import SkewRestorationBash.Exit.CellsHeadBoard
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.PureCellHeadWords

/-!
# The pin-zero cap board of a whole proper board

A whole proper board with a square cut at `w + 1` has a head board of its first `w + 1` retained
flags (position zero is never a retained column), and the creation coefficients of the whole are the
creation column of that board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast colPos_pos)

theorem whole_flags_cut {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {a : ℕ}
    (h : HasPhysicalSquareCutBefore D a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hN i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hN i).val) a := by
  let P := (cellProfile D).2
  let E := profileBetaDiagram P
  intro i
  have hr := rowPos_cast E i
  have hc := colPos_cast E i
  change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  have hR : (wholeProperRows P hN i).val = rowPos E i :=
    Int.ofNat_inj.mp ((whole_proper_row_int P hN i).trans hr.symm)
  have hC : (wholeProperCols P hN i).val = colPos E i :=
    Int.ofNat_inj.mp ((whole_proper_col_int P hN i).trans hc.symm)
  change (wholeProperRows P hN i).val < a ↔ (wholeProperCols P hN i).val < a
  rw [hR, hC]
  exact h i

theorem whole_proper_col_pos {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (i) :
    0 < (wholeProperCols (cellProfile D).2 hN i).val := by
  let P := (cellProfile D).2
  let E := profileBetaDiagram P
  have hc := colPos_cast E i
  change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hc
  have hC : (wholeProperCols P hN i).val = colPos E i :=
    Int.ofNat_inj.mp ((whole_proper_col_int P hN i).trans hc.symm)
  rw [hC]
  exact colPos_pos E i

/-- The cap board of a whole with a square cut at `w + 1`. -/
theorem whole_cap_board {D : Diagram} {n w : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) :
    ∃ cap : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ x : Fin (w + 1), x ∈ cap.rows ↔
        ∃ iw, ((wholeProperRows (cellProfile D).2 hN) iw).val = x.val) ∧
      (∀ x : Fin (w + 1), x ∈ cap.cols ↔
        ∃ iw, ((wholeProperCols (cellProfile D).2 hN) iw).val = x.val) ∧
      (0 : Fin (w + 1)) ∉ cap.cols := by
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws (cellProfile D).2 hN
  obtain ⟨cap, -, hr, hc⟩ := head_block_board (w := w) (wholeProperRows (cellProfile D).2 hN)
    (wholeProperCols (cellProfile D).2 hN) (wholeProperInverse (cellProfile D).2) hAB hBA
    (whole_flags_cut hN hcut) hwn
  refine ⟨cap, hr, hc, fun h => ?_⟩
  obtain ⟨iw, hiw⟩ := (hc 0).mp h
  have := whole_proper_col_pos hN iw
  have h0 : ((wholeProperCols (cellProfile D).2 hN) iw).val = 0 := hiw
  omega

theorem whole_cap_coefficients_eq {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile D).2 hN).coefficients =
      wholeCreationCoefficients (cellProfile D).2 hN := by
  unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
  have := (physical_coframe_cap_of_embeddings_preserves (wholeProperRows (cellProfile D).2 hN)
    (wholeProperCols (cellProfile D).2 hN) (wholeProperInverse (cellProfile D).2)
    (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero (cellProfile D).2 hN i hi)
    (fun ⟨j, hj⟩ => whole_proper_cols_ne_zero (cellProfile D).2 hN j hj)
    (whole_proper_inverse_laws (cellProfile D).2 hN).1
    (whole_proper_inverse_laws (cellProfile D).2 hN).2).2.2
  change columnCoefficients (creationColumn
    (physicalCoframeCapOfEmbeddings _ _ _ _ _ _ _).negativeInverse _ _) = _
  rw [this]

/-- The cap of a whole with a square cut at `w + 1`, together with the identification of the
gauge column of any gauge agreeing with the whole cap's coefficients on `[0, w]` with the cap's
creation column. -/
theorem whole_cap_data {D : Diagram} {n w : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hN).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    ∃ cap : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ x : Fin (w + 1), x ∈ cap.rows ↔
        ∃ iw, ((wholeProperRows (cellProfile D).2 hN) iw).val = x.val) ∧
      (∀ x : Fin (w + 1), x ∈ cap.cols ↔
        ∃ iw, ((wholeProperCols (cellProfile D).2 hN) iw).val = x.val) ∧
      (0 : Fin (w + 1)) ∉ cap.cols ∧
      (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
        creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
  obtain ⟨cap, hr, hc, h0⟩ := whole_cap_board hN hwn hcut
  refine ⟨cap, hr, hc, h0, ?_⟩
  refine whole_cap_gauge_creation D hN hwn cap (fun x hx => (hr x).mp hx)
    (fun x _ hx => (hc x).mpr hx) h0 g (fun k hk => ?_)
  rw [← whole_cap_coefficients_eq hN]
  exact (hg k hk).symm

theorem whole_proper_row_pos {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (i) :
    0 < (wholeProperRows (cellProfile D).2 hN i).val := by
  let P := (cellProfile D).2
  let E := profileBetaDiagram P
  have hr := rowPos_cast E i
  change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  rw [P.zeta_last, sub_zero] at hr
  have hR : (wholeProperRows P hN i).val = rowPos E i :=
    Int.ofNat_inj.mp ((whole_proper_row_int P hN i).trans hr.symm)
  rw [hR]
  exact SkewCoframeRigidity.Coframe.rowPos_pos E i

end SkewRestorationBash
