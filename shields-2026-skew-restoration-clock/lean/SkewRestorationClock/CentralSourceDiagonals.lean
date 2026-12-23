/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralActualDiagonals
import SkewRestorationClock.CentralBandChart
import SkewRestorationClock.OrdinaryAsymmetricDriver

/-!
# Stationarity of the complete original source central diagonals

The compiler supplies every private membership bit in the two literal
lists. Comparing these lists and the fixed whole gauge then identifies
the complete central matrices, including retained units and lower entries.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

private theorem val_range_of_flag {I : Type*} {N : ℕ} (r : I ↪ Fin N) (s : I → ℕ)
    (h : ∀ i, (r i).val = s i) (x : Fin N) :
    x ∈ Set.range r ↔ x.val ∈ Set.range s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext ((h i).trans hi)⟩

/-- The two membership bits of a complete actual central window read the
original words at those same absolute interior positions. -/
theorem CentralReadingBoard.word_membership {D : Diagram} (hD : IsConnectedSkew D)
    {n a d : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : a + (d + 1) ≤ n + 1) (B : CentralReadingBoard hTop hw)
    (i : Fin (d + 1)) (hi : 0 < a + i.val) :
    (i ∈ B.board.rows ↔ Xw D ((a + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ B.board.cols ↔ Yw D ((a + i.val : ℕ) : ℤ) = 1) := by
  let x := strideWindow hw i
  have hx : x.val = a + i.val := rfl
  have hr := val_range_of_flag (wholeProperRows (cellProfile D).2 hTop)
    (rowPos (chartBeta D)) (grid_row_coordinates (cellProfile D).2 hTop) x
  have hc := val_range_of_flag (wholeProperCols (cellProfile D).2 hTop)
    (colPos (chartBeta D)) (grid_col_coordinates (cellProfile D).2 hTop) x
  have hTop' := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  have hN : (x.val : ℤ) ≤ span D := by rw [hTop']; exact_mod_cast x.isLt.le
  have hW := native_beta_words hD (by positivity : (0 : ℤ) ≤ x.val) hN
  have hb := driver_proper_flags (n := n) ⟨D, hTop⟩ x (by rwa [hx])
  exact ⟨(B.rows i).trans (hr.symm.trans (hb.1.trans hW.1)),
    (B.cols i).trans (hc.symm.trans (hb.2.trans hW.2))⟩

/-- Every private central position of the literal source compiler reads
its native residue, independently of how previous high components were placed. -/
theorem central_source_compiler_words {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {j r : ℤ} (hj₀ : 0 ≤ j) (hj : j < (span C : ℤ))
    (hr : η.widthZ < r) (hrp : r < η.period) :
    Xw (η.compose C) (j * η.period + r) = Xw η.E r ∧
      Yw (η.compose C) (j * η.period + r) = Yw η.E r := by
  obtain ⟨s, t, hph⟩ := hη.exists_hasPhases
  have hFacts := MarkedInner.HasPhases.facts hη hph
  have hp := hη.period_pos
  have hw : 0 ≤ η.widthZ := hη.2.2.1.1
  have hr₀ : 0 < r := by omega
  have hk₀ : 0 ≤ j * η.period + r := add_nonneg (mul_nonneg hj₀ hp.le) hr₀.le
  have hk : j * η.period + r ≤ (span (η.compose C) : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right (show j + 1 ≤ (span C : ℤ) by omega) hp.le
    rw [add_mul, one_mul] at hm
    rw [MarkedInner.span_compose hC hη]
    change j * η.period + r ≤ (span C : ℤ) * η.period + η.widthZ
    linarith
  have hmod : (j * η.period + r) % η.period = r := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr₀.le hrp]
  have h := hη.compose_native hph hq hC (j * η.period + r) hk₀ hk
  rw [hmod, central_natPos_bulk hp hj₀ hj hr₀ hrp] at h
  exact ⟨h.1 (fun he => (not_le_of_gt hr) (hFacts.2.2.1 r he).2),
    h.2 (fun he => (not_le_of_gt hr) (hFacts.2.1 r he).2)⟩

private theorem same_toeplitz_window {N a b d : ℕ}
    (ha : a + d ≤ N) (hb : b + d ≤ N) (u : ℕ → CohField) :
    (Shields.toeplitzLower u N).submatrix (strideWindow ha) (strideWindow ha) =
      (Shields.toeplitzLower u N).submatrix (strideWindow hb) (strideWindow hb) := by
  ext i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then u (a + i.val - (a + j.val)) else 0) =
    (if b + j.val ≤ b + i.val then u (b + i.val - (b + j.val)) else 0)
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]

/-- Equal literal boards give equal diagonals in two windows of the same
original whole gauge. The two starts do not change its Toeplitz coefficients. -/
theorem central_reading_diagonal_eq_of_board_eq {D : Diagram} {n a b d : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hA : a + (d + 1) ≤ n + 1) (hB : b + (d + 1) ≤ n + 1)
    (A : CentralReadingBoard hTop hA) (B : CentralReadingBoard hTop hB)
    (he : A.board = B.board) :
    let Q := (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized
    Q.submatrix (strideWindow hA) (strideWindow hA) =
      Q.submatrix (strideWindow hB) (strideWindow hB) := by
  let cap := wholePhysicalCoframeCap (cellProfile D).2 hTop
  let U := Shields.toeplitzLower (Shields.recipCoeff cap.coefficients) (n + 1)
  let G := Shields.toeplitzLower cap.coefficients (n + 1)
  have hG := same_toeplitz_window hA hB cap.coefficients
  have hU := same_toeplitz_window hA hB (Shields.recipCoeff cap.coefficients)
  have ha := A.diagonal
  have hb := B.diagonal
  dsimp only at ha hb
  dsimp only
  rw [ha, hb, he]
  change U.submatrix (strideWindow hA) (strideWindow hA) * B.board.physicalInverse *
      G.submatrix (strideWindow hA) (strideWindow hA) =
    U.submatrix (strideWindow hB) (strideWindow hB) * B.board.physicalInverse *
      G.submatrix (strideWindow hB) (strideWindow hB)
  change U.submatrix (strideWindow hA) (strideWindow hA) =
    U.submatrix (strideWindow hB) (strideWindow hB) at hU
  change G.submatrix (strideWindow hA) (strideWindow hA) =
    G.submatrix (strideWindow hB) (strideWindow hB) at hG
  rw [hU, hG]

/-- All actual complete central boards in a directed source are literally
identical, and so are their actual normalized diagonal blocks. This is the
compiler and original gauge statement, before any stationarity of the mate. -/
theorem central_source_diagonal_eq {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) {n d j k : ℕ}
    (hj : j < span C) (hk : k < span C) (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hTop : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hB : (k * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (A : CentralReadingBoard hTop hA) (B : CentralReadingBoard hTop hB) :
    let Q := (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hTop).normalized
    A.board = B.board ∧
      Q.submatrix (strideWindow hA) (strideWindow hA) =
        Q.submatrix (strideWindow hB) (strideWindow hB) := by
  let D := η.compose C
  let p := η.period.toNat
  let a := η.width + 1
  have hD := hη.isConnectedSkew_compose hC
  have hpc : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hb (i : Fin (d + 1)) : a + i.val < p := by
    have hi := i.isLt
    change η.width + 1 + i.val < η.period.toNat
    omega
  have hWord (u : ℕ) (hu : u < span C) (i : Fin (d + 1)) :
      Xw D (((u * p + a) + i.val : ℕ) : ℤ) = Xw η.E ((a + i.val : ℕ) : ℤ) ∧
        Yw D (((u * p + a) + i.val : ℕ) : ℤ) = Yw η.E ((a + i.val : ℕ) : ℤ) := by
    have hh : (((u * p + a) + i.val : ℕ) : ℤ) =
        (u : ℤ) * η.period + ((a + i.val : ℕ) : ℤ) := by
      push_cast
      rw [hpc]
      ring
    have hlt : ((a + i.val : ℕ) : ℤ) < η.period := by
      rw [← hpc]
      exact_mod_cast hb i
    rw [hh]
    apply central_source_compiler_words hη hq hC (by positivity) (by exact_mod_cast hu) _ hlt
    have hraw : (η.width : ℤ) < ((a + i.val : ℕ) : ℤ) := by
      exact_mod_cast (show η.width < a + i.val by dsimp only [a]; omega)
    exact hraw
  have hlists : A.board.rows = B.board.rows ∧ A.board.cols = B.board.cols := by
    constructor <;> ext i
    · have hAl := (CentralReadingBoard.word_membership hD hTop hA A i (by omega)).1
      have hBl := (CentralReadingBoard.word_membership hD hTop hB B i (by omega)).1
      rw [hAl, hBl, (hWord j hj i).1, (hWord k hk i).1]
    · have hAl := (CentralReadingBoard.word_membership hD hTop hA A i (by omega)).2
      have hBl := (CentralReadingBoard.word_membership hD hTop hB B i (by omega)).2
      rw [hAl, hBl, (hWord j hj i).2, (hWord k hk i).2]
  have he : A.board = B.board := gap_board_eq_of_complete_flags A.board B.board hlists.1 hlists.2
  exact ⟨he, central_reading_diagonal_eq_of_board_eq hTop hA hB A B he⟩

end SkewRestorationClock
