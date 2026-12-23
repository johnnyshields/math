/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstGridFacts
import SkewRestorationBash.Exit.CellsWholeCapBoard
import SkewRestorationBash.Exit.CellsSourceCaps
import SkewRestorationBash.Exit.CellsLiteralCaps
import SkewRestorationBash.Exit.CellsWholeCap
import SkewRestorationBash.Exit.CellsFreeHeadModel
import SkewRestorationBash.Exit.CellsSameIndexZero
import SkewRestorationBash.Exit.CellsFrameData
import SkewRestorationBash.Exit.CellsD0Facts
import SkewRestorationBash.LeastCrossing

/-!
# The grid-`0` window of a source read

A source read has a square cut at `w + 1`, so its window at the grid `0` is the normalized inverse of
the cap board of its first `w + 1` retained flags (`whole_cap_data`), in the gauge agreeing with the
whole through degree `w`.  The words at the grid `0` are those of the initial period, which differ
from the native zero table's only through one contact, so the native zero model differs from this
window by a column `e_0` times a row (`initial_native_head_row_zero`): the positive-index rows agree.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

private theorem gauge_lower_of_cap {N : ℕ} (C : PhysicalCoframeCap N) :
    (C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower C.coefficients (N + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]

/-- **The window at the grid `0` of a read with a square cut at `w + 1` is the normalized inverse of a
cap board whose gauge column is the creation column.** -/
theorem window0_eq_cap {D : Diagram} {n w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) (p : ℕ) :
    ∃ cap : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ x : Fin (w + 1), x ∈ cap.rows ↔
        ∃ iw, ((wholeProperRows (cellProfile D).2 hT) iw).val = x.val) ∧
      (∀ x : Fin (w + 1), x ∈ cap.cols ↔
        ∃ iw, ((wholeProperCols (cellProfile D).2 hT) iw).val = x.val) ∧
      (0 : Fin (w + 1)) ∉ cap.cols ∧
      (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
        creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) ∧
      headWin hT p w 0 = normalizedInverse (capSeriesGauge w g) cap.physicalInverse := by
  obtain ⟨cap, hr, hc, h0, hgc⟩ := whole_cap_data hT hwn hcut g hg
  refine ⟨cap, hr, hc, h0, hgc, ?_⟩
  let P := (cellProfile D).2
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hT
  obtain ⟨cap', hI, hr', hc'⟩ := head_block_board (w := w) (wholeProperRows P hT)
    (wholeProperCols P hT) (wholeProperInverse P) hAB hBA (whole_flags_cut hT hcut) hwn
  have hrr : cap.rows = cap'.rows := Finset.ext fun x => (hr x).trans (hr' x).symm
  have hcc : cap.cols = cap'.cols := Finset.ext fun x => (hc x).trans (hc' x).symm
  have hcap : cap.physicalInverse = cap'.physicalInverse := gapBoard_inverse_eq cap cap' hrr hcc
  have h : 0 + (w + 1) ≤ n + 1 := by omega
  have hflag := whole_flags_cut hT hcut
  have hcut0 : HasSquareCutBefore (fun i => (wholeProperRows P hT i).val)
      (fun i => (wholeProperCols P hT i).val) 0 := fun i => by simp
  have hcutw : HasSquareCutBefore (fun i => (wholeProperRows P hT i).val)
      (fun i => (wholeProperCols P hT i).val) (0 + (w + 1)) := by
    simpa only [Nat.zero_add] using hflag
  unfold headWin
  rw [cellsWin_zero hT h]
  change (normalizedInverse (wholePhysicalCoframeCap P hT).gauge
    (wholePhysicalCoframeCap P hT).negativeInverse).submatrix (strideWindow h) (strideWindow h) = _
  rw [grid_whole_inverse_eq P hT]
  rw [normalized_regular_window h (wholePhysicalCoframeCap P hT).gauge _
    (gauge_lower_of_cap _)
    (physical_embedded_inverse_has_cut _ _ _ 0 hcut0 hAB hBA)
    (physical_embedded_inverse_has_cut _ _ _ (0 + (w + 1)) hcutw hAB hBA)]
  have hU : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
      ((regularWindowGauge h (wholePhysicalCoframeCap P hT).gauge (gauge_lower_of_cap _) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) :=
    h8_original_head_gauge h (wholePhysicalCoframeCap P hT) g hg
  have hU' : capSeriesGauge w g = regularWindowGauge h (wholePhysicalCoframeCap P hT).gauge
      (gauge_lower_of_cap _) := Units.ext hU
  rw [hU', hcap, hI]

/-- **The positive-index rows of a source read's window at the grid `0` are the native zero values.** -/
theorem source_grid0_rows {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {C F : Diagram} (hC : IsConnectedSkew C)
    (hFe : F = η.compose C) {w : ℕ} (hwη : η.width = w) {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (N : H8NativeRead w) (tN : NativeZeroTable η s t N) (tO : NativeOneTable η s t N)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField)) :
    ∀ i j : Fin (w + 1), i ≠ 0 → headWin hFT η.period.toNat w 0 i j = N.zeroModel i j := by
  subst hFe
  subst hwη
  obtain ⟨cap, hr, hc, h0, hgc, hwin⟩ := window0_eq_cap hFT hwn
    (compose_cut_w1 hη.1 hp2 hC).1 N.gauge hGauge η.period.toNat
  have cw : CapWindowFlags η s t cap := source_cap_flags hη hph hp2 hC hFT rfl hwn cap hr hc
  obtain ⟨-, -, hrow, -, hcol⟩ := cap_inclusions_of_words rfl N tN tO cap cw
  obtain ⟨r, hrow0⟩ := initial_native_head_row_zero cap N.zero N.gauge hgc h0 hrow hcol
  intro i j hi
  rw [hwin]
  have := congrFun (congrFun hrow0 i) j
  change N.zeroModel i j = _ at this
  rw [this]
  simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]

/-- **`Grid0Rows` for the two source reads of a frame.** -/
theorem grid0Rows_of_frame {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hCne : C.Nonempty) (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hwn : η.width + 1 ≤ n + 1) :
    Grid0Rows hFT hFrT η.period.toNat η.width D.N D.O := by
  refine ⟨source_grid0_rows hη hph hp2 hC rfl rfl hFT hwn D.N D.tableZ D.tableO
    (D.readF.gauge hFT).1, ?_⟩
  have hFe : rotate (η.compose C) = η.rotate.compose (rotate C) :=
    (MarkedInner.rotate_compose hCne η).symm
  have := source_grid0_rows (η := η.rotate) hη.rotate (hη.isPhases_rotate hph) (by exact hp2)
    (isConnectedSkew_rotate hC) hFe (MarkedInner.width_rotate η) hFrT
    hwn D.O D.tableZR D.tableOR (D.readFr.gauge hFrT).1
  simpa only [MarkedInner.period_rotate] using this

/-- **The grid-`0` windows of two reads with square cuts at `w + 1` agree when their retained flags
below `w + 1` agree.**  With a common gauge through `w`, each window is the normalized inverse of its
cap board, and a cap board is determined by its rows and columns.  For the mate against the source
this reduces `hL0` (and, for the half-turns, `hR0`) to the two statements `hrows`, `hcols`: the mate
has a square cut at `w + 1` and its proper rows and columns in `[0, w]` are the source's, that is, its
words at the positions `1, …, w` are the source's (position `0` is never a retained row or column). -/
theorem window0_eq_of_flags {F H : Diagram} {n w p : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (cF : HasPhysicalSquareCutBefore F (w + 1)) (cH : HasPhysicalSquareCutBefore H (w + 1))
    (g : (PowerSeries CohField)ˣ)
    (hgF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hgH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hrows : ∀ x : Fin (w + 1),
      (∃ iw, ((wholeProperRows (cellProfile H).2 hHT) iw).val = x.val) ↔
        ∃ iw, ((wholeProperRows (cellProfile F).2 hFT) iw).val = x.val)
    (hcols : ∀ x : Fin (w + 1),
      (∃ iw, ((wholeProperCols (cellProfile H).2 hHT) iw).val = x.val) ↔
        ∃ iw, ((wholeProperCols (cellProfile F).2 hFT) iw).val = x.val) :
    headWin hHT p w 0 = headWin hFT p w 0 := by
  obtain ⟨capF, hrF, hcF, -, -, hwF⟩ := window0_eq_cap hFT hwn cF g hgF p
  obtain ⟨capH, hrH, hcH, -, -, hwH⟩ := window0_eq_cap hHT hwn cH g hgH p
  have hr : capH.rows = capF.rows := Finset.ext fun x => (hrH x).trans ((hrows x).trans (hrF x).symm)
  have hc : capH.cols = capF.cols := Finset.ext fun x => (hcH x).trans ((hcols x).trans (hcF x).symm)
  rw [hwH, hwF, gapBoard_inverse_eq capH capF hr hc]

/-- **Row `0` of the grid-`0` window vanishes** for every read with a square cut at `w + 1`: the cap
board has no retained column at position `0`, so the first output row of its inverse is zero and the
unit lower triangular gauge keeps it so.  The row-zero entries of the mate's and the source's
windows therefore always agree. -/
theorem window0_row_zero {D : Diagram} {n w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) (p : ℕ) (j : Fin (w + 1)) :
    headWin hT p w 0 0 j = 0 := by
  obtain ⟨cap, -, -, h0, -, hwin⟩ := window0_eq_cap hT hwn hcut g hg p
  rw [hwin]
  unfold normalizedInverse
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
  intro m _
  by_cases hm : m = 0
  · subst hm
    rw [cap.output_absent h0, mul_zero]
  · have : (0 : Fin (w + 1)) < m := Fin.pos_iff_ne_zero.mpr hm
    rw [gauge_inv_upper_zero g 0 m this, zero_mul]

/-- **The grid-`0` windows agree when their positive-index rows agree** (the row-`0` entries are
automatically equal, `window0_row_zero`). -/
theorem window0_eq_of_rows {F H : Diagram} {n w p : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hwn : w + 1 ≤ n + 1)
    (cF : HasPhysicalSquareCutBefore F (w + 1)) (cH : HasPhysicalSquareCutBefore H (w + 1))
    (g : (PowerSeries CohField)ˣ)
    (hgF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hgH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hrows : ∀ i j : Fin (w + 1), i ≠ 0 → headWin hHT p w 0 i j = headWin hFT p w 0 i j) :
    headWin hHT p w 0 = headWin hFT p w 0 := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    rw [window0_row_zero hHT hwn cH g hgH p j, window0_row_zero hFT hwn cF g hgF p j]
  · exact hrows i j hi

/-- **The mate's square cut at `w + 1`** from the source's two cuts, by the paired transport of the
whole equality. -/
theorem mate_cut_w1 {η : MarkedInner} (hη : η.IsLegal) (hp2 : 2 ≤ η.period) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (hL : η.width + 1 ≤ span (η.compose C)) :
    HasPhysicalSquareCutBefore H (η.width + 1) ∧
      HasPhysicalSquareCutBefore (rotate H) (η.width + 1) := by
  have hc := compose_cut_w1 hη hp2 hC
  exact paired_physical_square_cut_of_whole (hη.isConnectedSkew_compose hC) hH hwhole hL hc.1 hc.2

end SkewRestorationBash
