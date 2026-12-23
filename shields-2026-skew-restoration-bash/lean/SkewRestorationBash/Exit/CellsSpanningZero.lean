/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCorners

/-!
# The corners of a zero/zero pair need no nonspanning hypothesis

`rs:terminal-high-blocks`: "The same conclusion holds at the zero/zero pair if \(N_0\) is itself
connected of full span \(w\)."  The cells argument used the nonspanning property of the zero table
only to make the corner of each native zero model vanish.  For a half-turn pair \(N,O\) of native
reads the corner is the same entry on both sides, so the corner of \(D_0=N_0-O_0\) vanishes whether
or not the zero table spans.  At a grid whose source windows are the two zero models, the four head
windows have the same paired sum, every corner is vacant or a negative monic reciprocal, and the
two source corners are equal, so the corners of the mate's windows are the corner of the source.
Hence the corner of the node difference vanishes at a spanning phase as well, and no
\(\texttt{NonspanningZero}\) hypothesis enters.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section SpanningZero

/-- The corner entry of the physical inverse is fixed by the half-turn. -/
theorem turn_corner_eq {w : ℕ} {P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    (h : ordinaryCapTurn Q = P) : P 0 (Fin.last w) = Q 0 (Fin.last w) := by
  rw [← h]
  simp [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply]

/-- The corners of the two native zero models of a half-turn pair agree, without any
nonspanning hypothesis. -/
theorem zeroModel_corner_eq_of_turn {w : ℕ} (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) :
    N.zeroModel 0 (Fin.last w) = O.zeroModel 0 (Fin.last w) := by
  unfold H8NativeRead.zeroModel
  rw [normalized_corner _ _ hg0, normalized_corner _ _ hh0]
  exact turn_corner_eq hturn

/-- **The corner of \(D_0\) vanishes for every half-turn pair.** -/
theorem D0_corner_zero_of_turn {w : ℕ} (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) :
    (N.zeroModel - O.zeroModel) 0 (Fin.last w) = 0 := by
  rw [Matrix.sub_apply, zeroModel_corner_eq_of_turn N O hg0 hh0 hturn, sub_self]

/-- **`D_0` of a half-turn pair, without the nonspanning hypothesis.** -/
theorem D0_facts_of_turn {w : ℕ} (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) :
    (N.zeroModel - O.zeroModel) 0 (Fin.last w) = 0 ∧
    (∃ L ≤ w, ∀ a : Fin (w + 1), a.val + L < w →
      (N.zeroModel - O.zeroModel) a (Fin.last w) = 0) ∧
    ordinaryCapFrameTurn O.gauge N.gauge (N.zeroModel - O.zeroModel) =
      -(N.zeroModel - O.zeroModel) := by
  refine ⟨D0_corner_zero_of_turn N O hg0 hh0 hturn, ?_, ?_⟩
  · obtain ⟨LN, hLN, hN⟩ := gapBoard_last_col_support N.zero
    obtain ⟨LO, hLO, hO⟩ := gapBoard_last_col_support O.zero
    refine ⟨max LN LO, max_le hLN hLO, fun a ha => ?_⟩
    rw [Matrix.sub_apply]
    unfold H8NativeRead.zeroModel
    rw [normalized_last_col_support N.gauge _ LN hN a (by have := le_max_left LN LO; omega),
      normalized_last_col_support O.gauge _ LO hO a (by have := le_max_right LN LO; omega), sub_zero]
  · have hN : ordinaryCapFrameTurn O.gauge N.gauge N.zeroModel = O.zeroModel := by
      unfold H8NativeRead.zeroModel
      rw [ordinary_cap_frame_turn_normalized O.gauge N.gauge N.zero.physicalInverse, ← hturn]
      rw [cap_turn_turn']
    have hO : ordinaryCapFrameTurn O.gauge N.gauge O.zeroModel = N.zeroModel := by
      rw [← hN, frame_turn_frame_turn]
    have hneg : ordinaryCapFrameTurn O.gauge N.gauge (-O.zeroModel) = -N.zeroModel := by
      rw [← neg_one_smul CohField O.zeroModel, frame_turn_smul, hO, neg_one_smul]
    rw [sub_eq_add_neg, frame_turn_add, hN, hneg]
    abel

/-- **The corners of the mate's head windows are the corner of the source.**  The paired sums of
the four head windows agree; every corner is vacant or a negative monic reciprocal; the two source
corners are equal.  So the two mate corners equal the source corner, whether it is vacant or the
pole of a spanning zero table. -/
theorem head_corner_eq {F H : Diagram} {n p w g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : 0 < w) (h : g * p + 0 + (w + 1) ≤ n + 1)
    (cHL : HasPhysicalSquareCutBefore H (g * p + 0))
    (cHR : HasPhysicalSquareCutBefore H (g * p + 0 + (w + 1)))
    (cHrL : HasPhysicalSquareCutBefore (rotate H) (g * p + 0))
    (cHrR : HasPhysicalSquareCutBefore (rotate H) (g * p + 0 + (w + 1)))
    (cFL : HasPhysicalSquareCutBefore F (g * p + 0))
    (cFR : HasPhysicalSquareCutBefore F (g * p + 0 + (w + 1)))
    (cFrL : HasPhysicalSquareCutBefore (rotate F) (g * p + 0))
    (cFrR : HasPhysicalSquareCutBefore (rotate F) (g * p + 0 + (w + 1)))
    (hFeq : headWin hFT p w g 0 (Fin.last w) = headWin hFrT p w g 0 (Fin.last w)) :
    headWin hHT p w g 0 (Fin.last w) = headWin hFT p w g 0 (Fin.last w) ∧
      headWin hHrT p w g 0 (Fin.last w) = headWin hFT p w g 0 (Fin.last w) := by
  have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT h
  have he := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => M 0 (Fin.last w)) hsum
  simp only [Matrix.add_apply] at he
  rcases ordinary_positive_corner_inventory (head_window_corner hw hHT h cHL cHR)
    (head_window_corner hw hHrT h cHrL cHrR) (head_window_corner hw hFT h cFL cFR)
    (head_window_corner hw hFrT h cFrL cFrR) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.trans hFeq.symm⟩
  · exact ⟨h1.trans hFeq.symm, h2⟩


/-- **The corner hypothesis of a run, at any phase.**  As `run_corner_zero`, with the source windows
the native zero models of a half-turn pair and no nonspanning hypothesis: at a spanning zero table
the corner of each source window is the pole of the table, the mate's two corners are that same
pole, and the node difference has zero corner. -/
theorem run_corner_zero_of_turn {F H : Diagram} {n p w ℓ r : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : 0 < w) (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hX : ∀ j, 1 ≤ j → j ≤ r → X j = headWin hHT p w (ℓ + j) - headWin hFT p w (ℓ + j))
    (hsz : ∀ j, 1 ≤ j → j ≤ r → (ℓ + j) * p + 0 + (w + 1) ≤ n + 1)
    (hFz : ∀ j, 1 ≤ j → j ≤ r → headWin hFT p w (ℓ + j) = N.zeroModel)
    (hFrz : ∀ j, 1 ≤ j → j ≤ r → headWin hFrT p w (ℓ + j) = O.zeroModel)
    (cL : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore H ((ℓ + j) * p + 0))
    (cR : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore H ((ℓ + j) * p + 0 + (w + 1)))
    (cL' : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore (rotate H) ((ℓ + j) * p + 0))
    (cR' : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore (rotate H) ((ℓ + j) * p + 0 + (w + 1)))
    (cFL : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore F ((ℓ + j) * p + 0))
    (cFR : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore F ((ℓ + j) * p + 0 + (w + 1)))
    (cFL' : ∀ j, 1 ≤ j → j ≤ r → HasPhysicalSquareCutBefore (rotate F) ((ℓ + j) * p + 0))
    (cFR' : ∀ j, 1 ≤ j → j ≤ r →
      HasPhysicalSquareCutBefore (rotate F) ((ℓ + j) * p + 0 + (w + 1))) :
    ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0 := by
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; simp [h0]
  by_cases hjr : j = r + 1
  · subst hjr; simp [hr]
  have h1 : 1 ≤ j := by omega
  have h2 : j ≤ r := by omega
  have hc := head_corner_eq hF hH hwhole hFT hFrT hHT hHrT hw (hsz j h1 h2) (cL j h1 h2)
    (cR j h1 h2) (cL' j h1 h2) (cR' j h1 h2) (cFL j h1 h2) (cFR j h1 h2) (cFL' j h1 h2)
    (cFR' j h1 h2) (by rw [hFz j h1 h2, hFrz j h1 h2]; exact zeroModel_corner_eq_of_turn N O hg0 hh0 hturn)
  rw [hX j h1 h2, Matrix.sub_apply, hc.1, sub_self]

end SpanningZero

end SkewRestorationBash
