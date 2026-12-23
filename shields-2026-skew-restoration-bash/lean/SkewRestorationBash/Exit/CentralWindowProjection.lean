/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralDet
import SkewRestorationBash.CentralPrefixReference
import SkewRestorationBash.Exit.CellsPairDataExit
import SkewRestorationBash.CentralPairedDiagonals

/-!
# The central window projection of the mate

The paired normalized central blocks of the unchanged original mate, in the gauge window of each
direction, agree between any two central grids.  Because the gauge windows are invertible, a
coincidence of the two forward boards forces the coincidence of the two reflected boards, and
conversely; the complete inverse of a board determines both of its literal flag lists.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

theorem toeplitz_window_to_small {N s d : ℕ} (h : s + d ≤ N) (u : ℕ → CohField) :
    (Shields.toeplitzLower u N).submatrix (strideWindow h) (strideWindow h) =
      Shields.toeplitzLower u d := by
  ext i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if s + j.val ≤ s + i.val then u (s + i.val - (s + j.val)) else 0) =
    (if j.val ≤ i.val then u (i.val - j.val) else 0)
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]

theorem conj_eq_zero {m : ℕ} (G : (Matrix (Fin m) (Fin m) CohField)ˣ)
    (X : Matrix (Fin m) (Fin m) CohField) (h : G.inv * X * G.val = 0) : X = 0 := by
  have h1 : G.val * G.inv = 1 := G.val_inv
  have h2 : G.inv * G.val = 1 := G.inv_val
  calc X = G.val * (G.inv * X * G.val) * G.inv := by
        simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc X, h1, Matrix.mul_one]
    _ = 0 := by rw [h]; simp

/-- **Native partners.**  In the equation of the paired central blocks, a coincidence of the two
forward boards forces the coincidence of the two reflected boards, and conversely. -/
theorem central_pair_partner {m : ℕ} (G G' : (Matrix (Fin m) (Fin m) CohField)ˣ)
    (P₁ P₂ P₁' P₂' : Matrix (Fin m) (Fin m) CohField)
    (h : G.inv * P₁ * G.val + G'.inv * P₁' * G'.val = G.inv * P₂ * G.val + G'.inv * P₂' * G'.val) :
    P₁ = P₂ ↔ P₁' = P₂' := by
  have hd : G.inv * (P₁ - P₂) * G.val + G'.inv * (P₁' - P₂') * G'.val = 0 := by
    have := sub_eq_zero.mpr h
    rw [← this]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  constructor
  · intro e
    rw [e, sub_self] at hd
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add] at hd
    exact sub_eq_zero.mp (conj_eq_zero G' _ hd)
  · intro e
    rw [e, sub_self] at hd
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hd
    exact sub_eq_zero.mp (conj_eq_zero G _ hd)


theorem whole_cap_coefficients_zero {D : Diagram} {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile D).2 hN).coefficients 0 = 1 := by
  rw [whole_cap_coefficients_eq hN]
  exact embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hN)

/-- The two diagonal blocks of a reading at a central window are the gauge window conjugates of its
board, with one gauge for every window. -/
theorem central_reading_block_eq {D : Diagram} {n a d : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hA : a + (d + 1) ≤ n + 1)
    (A : CentralReadingBoard hT hA) :
    (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix (strideWindow hA)
        (strideWindow hA) =
      (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hT)).inv * A.board.physicalInverse *
        (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hT)).val := by
  have h := A.diagonal
  dsimp only at h
  rw [h]
  have e1 : (↑(wholePhysicalCoframeCap (cellProfile D).2 hT).gauge⁻¹ : Matrix (Fin (n + 1))
      (Fin (n + 1)) CohField).submatrix (strideWindow hA) (strideWindow hA) =
      (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hT)).inv := by
    exact toeplitz_window_to_small hA _
  have e2 : (↑(wholePhysicalCoframeCap (cellProfile D).2 hT).gauge : Matrix (Fin (n + 1))
      (Fin (n + 1)) CohField).submatrix (strideWindow hA) (strideWindow hA) =
      (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hT)).val := by
    exact toeplitz_window_to_small hA _
  rw [e1, e2]


/-- Boards with equal complete inverses are equal. -/
theorem central_board_eq_of_inverse_eq {d : ℕ} (A B : OrdinaryGapBoard (physicalRawMatrix (d + 1)))
    (h : A.physicalInverse = B.physicalInverse) : A = B := by
  obtain ⟨hr, hc⟩ := ordinary_board_flags_eq_of_inverse_eq A B h
  exact gap_board_eq_of_complete_flags A B hr hc

/-- **The paired central blocks of two readings.**  If the paired normalized blocks of a diagram and
its reflected partner agree at two windows, the two boards of the diagram coincide exactly when the
two boards of the partner do.  The complete inverse determines both literal flag lists. -/
theorem central_window_partner {D D' : Diagram} {n a b d : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hT' : (cellProfile D').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hA : a + (d + 1) ≤ n + 1) (hB : b + (d + 1) ≤ n + 1)
    (A : CentralReadingBoard hT hA) (B : CentralReadingBoard hT hB)
    (A' : CentralReadingBoard hT' hA) (B' : CentralReadingBoard hT' hB)
    (hsum : (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix (strideWindow hA)
          (strideWindow hA) +
        (wholePhysicalCoframeCap (cellProfile D').2 hT').normalized.submatrix (strideWindow hA)
          (strideWindow hA) =
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix (strideWindow hB)
          (strideWindow hB) +
        (wholePhysicalCoframeCap (cellProfile D').2 hT').normalized.submatrix (strideWindow hB)
          (strideWindow hB)) :
    A.board = B.board ↔ A'.board = B'.board := by
  rw [central_reading_block_eq hT hA A, central_reading_block_eq hT hB B,
    central_reading_block_eq hT' hA A', central_reading_block_eq hT' hB B'] at hsum
  have h := (central_pair_partner _ _ _ _ _ _ hsum)
  constructor
  · intro e
    exact central_board_eq_of_inverse_eq _ _ (h.mp (by rw [e]))
  · intro e
    exact central_board_eq_of_inverse_eq _ _ (h.mpr (by rw [e]))


/-- **The central window projection of the mate** (`a27local:all-central-pairs`).  At every pair of
central grids `j`, `k` of the unchanged original mate:

1. the paired normalized blocks of the mate at `j` are those of the source at `j`;
2. the paired blocks of the mate, in the common gauge window `G = M_{[U]_{<d}}` of each direction,
   agree between `j` and `k`;
3. the two forward boards coincide exactly when the two reflected boards coincide, so a native
   central board at one grid forces its reflected partner to be native.

At a grid `k` occupied by a high component the boards at `k` are the central boards of that
component, and (2) is the equation `G⁻¹ P_{B_j} G + C⁻¹ P_{B*_{M-1-j}} C = L_Y + R_Y`. -/
theorem central_window_projection {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) {n d j k : ℕ}
    (hj : j < span C) (hk : k < span C) (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (Fj : CentralReadingBoard hFT hA) (Fk : CentralReadingBoard hFT hB)
    (Fj' : CentralReadingBoard hFrT hA) (Fk' : CentralReadingBoard hFrT hB)
    (Hj : CentralReadingBoard hHT hA) (Hk : CentralReadingBoard hHT hB)
    (Hj' : CentralReadingBoard hHrT hA) (Hk' : CentralReadingBoard hHrT hB) :
    ((wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized.submatrix (strideWindow hA)
        (strideWindow hA) +
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized.submatrix
        (strideWindow hA) (strideWindow hA) =
      (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).normalized.submatrix
        (strideWindow hA) (strideWindow hA) +
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).normalized.submatrix
        (strideWindow hA) (strideWindow hA)) ∧
    ((toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).inv * Hj.board.physicalInverse *
        (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).val +
      (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).inv *
        Hj'.board.physicalInverse *
        (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).val =
      (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).inv * Hk.board.physicalInverse *
        (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHT)).val +
      (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).inv *
        Hk'.board.physicalInverse *
        (toeplitzGaugeUnit (d + 1) (whole_cap_coefficients_zero hHrT)).val) ∧
    (Hj.board = Hk.board ↔ Hj'.board = Hk'.board) := by
  have hF := hη.isConnectedSkew_compose hC
  have hst := original_pure_cell_paired_central_stationary hη hq hC hH hwhole hj hk hp hA hB hFT
    hFrT hHT hHrT Fj Fk Fj' Fk'
  have hsrc := original_head_diagonal_pair hF hH hwhole hA hFT hFrT hHT hHrT
  refine ⟨hsrc, ?_, central_window_partner hHT hHrT hA hB Hj Hk Hj' Hk' hst⟩
  rw [← central_reading_block_eq hHT hA Hj, ← central_reading_block_eq hHT hB Hk,
    ← central_reading_block_eq hHrT hA Hj', ← central_reading_block_eq hHrT hB Hk']
  exact hst

/-- Non-vacuity of the partner lemma: one-by-one blocks with trivial gauges, forward blocks `1`, `0`
and reflected blocks `0`, `1`.  The sum equation holds and neither pair coincides. -/
example : (1 : Matrix (Fin 1) (Fin 1) CohField) ≠ 0 ∧
    (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).inv * (1 : Matrix (Fin 1) (Fin 1) CohField) *
        (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).val +
      (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).inv * (0 : Matrix (Fin 1) (Fin 1) CohField) *
        (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).val =
    (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).inv * (0 : Matrix (Fin 1) (Fin 1) CohField) *
        (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).val +
      (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).inv * (1 : Matrix (Fin 1) (Fin 1) CohField) *
        (1 : Units (Matrix (Fin 1) (Fin 1) CohField)).val :=
  ⟨one_ne_zero, by simp [add_comm]⟩

end SkewRestorationBash
