/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadNativeBoards
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists

/-!
# Reflection of the central boards

The closed words of the half-turn are the reflected opposite words:
`Xw (rotate D) x = 1 ↔ Yw D (span D - x) = 1`, and the same with `X`, `Y` exchanged.  So the row
flags of the central board of the rotation at one interval are the reflected column flags of the
central board at the reflected interval (`a27central:identities`, reflection).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The row word of the half-turn is the reflected column word. -/
theorem Xw_rotate_eq_one_iff {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x ≤ span D) : Xw (rotate D) x = 1 ↔ Yw D ((span D : ℤ) - x) = 1 := by
  have hr : x ≤ (span (rotate D) : ℤ) := by rw [span_rotate]; exact h1
  rw [← (native_beta_words (isConnectedSkew_rotate hD) h0 hr).1,
    ← (native_beta_words hD (by omega) (by omega)).2, SkewRibbonPeriod.mem_betaX_rotate hD]

/-- The column word of the half-turn is the reflected row word. -/
theorem Yw_rotate_eq_one_iff {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x ≤ span D) : Yw (rotate D) x = 1 ↔ Xw D ((span D : ℤ) - x) = 1 := by
  have hr : x ≤ (span (rotate D) : ℤ) := by rw [span_rotate]; exact h1
  rw [← (native_beta_words (isConnectedSkew_rotate hD) h0 hr).2,
    ← (native_beta_words hD (by omega) (by omega)).1, SkewRibbonPeriod.mem_betaY_rotate hD]


/-- Row flags of the central board of the half-turn at interval `j` are the reflected column
flags of the central board at the reflected interval `M - 1 - j`. -/
theorem rotate_board_rows_iff {H : Diagram} (hH : IsConnectedSkew H) {n d p w M j : ℕ}
    (hN : n + 1 = M * p + w) (hp : w + 1 + (d + 1) = p) (hj : j < M)
    {hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hA : j * p + (w + 1) + (d + 1) ≤ n + 1}
    {hB : (M - 1 - j) * p + (w + 1) + (d + 1) ≤ n + 1}
    (B' : CentralReadingBoard hTr hA) (Bk : CentralReadingBoard hT hB) (i : Fin (d + 1)) :
    i ∈ B'.board.rows ↔ Fin.rev i ∈ Bk.board.cols := by
  have hs : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hT
  have hpos : 0 < j * p + (w + 1) := by omega
  have hpos' : 0 < (M - 1 - j) * p + (w + 1) := by omega
  have e1 := B'.rows_eq (isConnectedSkew_rotate hH) hpos
  have e2 := Bk.cols_eq hH hpos'
  rw [e1, e2]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi := i.isLt
  have hrev : (Fin.rev i).val = d - i.val := by rw [Fin.val_rev]; omega
  have hmul : (M - 1 - j) * p + j * p + p = M * p := by
    have : (M - 1 - j) + j + 1 = M := by omega
    calc (M - 1 - j) * p + j * p + p = ((M - 1 - j) + j + 1) * p := by ring
      _ = M * p := by rw [this]
  rw [Xw_rotate_eq_one_iff hH (by positivity) (by rw [hs]; omega)]
  have hidx : (span H : ℤ) - ((j * p + (w + 1) + i.val : ℕ) : ℤ) =
      (((M - 1 - j) * p + (w + 1) + (Fin.rev i).val : ℕ) : ℤ) := by
    rw [hs, hrev]
    push_cast [Nat.cast_sub (show i.val ≤ d by omega)]
    have := hmul
    zify at this ⊢
    omega
  rw [hidx]

/-- Column flags of the central board of the half-turn at interval `j` are the reflected row
flags of the central board at the reflected interval `M - 1 - j`. -/
theorem rotate_board_cols_iff {H : Diagram} (hH : IsConnectedSkew H) {n d p w M j : ℕ}
    (hN : n + 1 = M * p + w) (hp : w + 1 + (d + 1) = p) (hj : j < M)
    {hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hA : j * p + (w + 1) + (d + 1) ≤ n + 1}
    {hB : (M - 1 - j) * p + (w + 1) + (d + 1) ≤ n + 1}
    (B' : CentralReadingBoard hTr hA) (Bk : CentralReadingBoard hT hB) (i : Fin (d + 1)) :
    i ∈ B'.board.cols ↔ Fin.rev i ∈ Bk.board.rows := by
  have hs : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hT
  have hpos : 0 < j * p + (w + 1) := by omega
  have hpos' : 0 < (M - 1 - j) * p + (w + 1) := by omega
  have e1 := B'.cols_eq (isConnectedSkew_rotate hH) hpos
  have e2 := Bk.rows_eq hH hpos'
  rw [e1, e2]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi := i.isLt
  have hrev : (Fin.rev i).val = d - i.val := by rw [Fin.val_rev]; omega
  have hmul : (M - 1 - j) * p + j * p + p = M * p := by
    have : (M - 1 - j) + j + 1 = M := by omega
    calc (M - 1 - j) * p + j * p + p = ((M - 1 - j) + j + 1) * p := by ring
      _ = M * p := by rw [this]
  rw [Yw_rotate_eq_one_iff hH (by positivity) (by rw [hs]; omega)]
  have hidx : (span H : ℤ) - ((j * p + (w + 1) + i.val : ℕ) : ℤ) =
      (((M - 1 - j) * p + (w + 1) + (Fin.rev i).val : ℕ) : ℤ) := by
    rw [hs, hrev]
    push_cast [Nat.cast_sub (show i.val ≤ d by omega)]
    have := hmul
    zify at this ⊢
    omega
  rw [hidx]


section SetDet

variable {n : ℕ}

/-- The sorted enumeration of the reflected set is the reflected reversed enumeration. -/
theorem orderEmbOfFin_image_rev (S : Finset (Fin n)) {k : ℕ} (hk : S.card = k)
    (hk' : (S.image Fin.rev).card = k) (a : Fin k) :
    ((S.image Fin.rev).orderEmbOfFin hk' a : Fin n) =
      Fin.rev (S.orderEmbOfFin hk (Fin.rev a) : Fin n) := by
  have hmono : StrictMono (fun a : Fin k => Fin.rev (S.orderEmbOfFin hk (Fin.rev a) : Fin n)) := by
    intro a b hab
    have h1 : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
    have h2 := (S.orderEmbOfFin hk).strictMono h1
    exact Fin.rev_lt_rev.mpr h2
  have hmem : ∀ x : Fin k, Fin.rev (S.orderEmbOfFin hk (Fin.rev x) : Fin n) ∈ S.image Fin.rev :=
    fun x => Finset.mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem S hk _, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique hk' hmem hmono) a).symm

/-- The sorted determinant on flag sets with a common length `k`. -/
noncomputable def setDetK (R C : Finset (Fin n)) (k : ℕ) (hR : R.card = k) (hC : C.card = k) :
    CohField :=
  ((physicalRawMatrix n).submatrix (fun a => (R.orderEmbOfFin hR a : Fin n))
    (fun a => (C.orderEmbOfFin hC a : Fin n))).det

theorem setDetK_congr (R C : Finset (Fin n)) {k k' : ℕ} (hR : R.card = k) (hC : C.card = k)
    (hR' : R.card = k') (hC' : C.card = k') : setDetK R C k hR hC = setDetK R C k' hR' hC' := by
  obtain rfl : k = k' := hR.symm.trans hR'
  rfl

theorem setDet_eq_setDetK (R C : Finset (Fin n)) (h : C.card = R.card) :
    setDet R C h = setDetK R C R.card rfl h := rfl

/-- Reflecting both flag sets (and exchanging rows with columns) preserves the determinant. -/
theorem setDetK_reflect (R C : Finset (Fin n)) {k : ℕ} (hR : R.card = k) (hC : C.card = k)
    (hR' : (C.image Fin.rev).card = k) (hC' : (R.image Fin.rev).card = k) :
    setDetK (C.image Fin.rev) (R.image Fin.rev) k hR' hC' = setDetK R C k hR hC := by
  unfold setDetK
  set A := (physicalRawMatrix n).submatrix (fun a => (R.orderEmbOfFin hR a : Fin n))
    (fun a => (C.orderEmbOfFin hC a : Fin n)) with hA
  have hent : ∀ x y : Fin n, physicalRawMatrix n (Fin.rev x) (Fin.rev y) = physicalRawMatrix n y x := by
    intro x y
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
    congr 1
    simp only [Fin.val_rev]
    have := x.isLt
    have := y.isLt
    omega
  have e : (physicalRawMatrix n).submatrix
      (fun a => ((C.image Fin.rev).orderEmbOfFin hR' a : Fin n))
      (fun a => ((R.image Fin.rev).orderEmbOfFin hC' a : Fin n)) =
      (A.submatrix Fin.rev Fin.rev).transpose := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, hA,
      orderEmbOfFin_image_rev C hC hR', orderEmbOfFin_image_rev R hR hC', hent]
  rw [e, Matrix.det_transpose]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm A

end SetDet


/-- The central board of the half-turn at interval `j` has the same determinant as the central
board at the reflected interval `M - 1 - j`. -/
theorem rotate_board_det_eq {H : Diagram} (hH : IsConnectedSkew H) {n d p w M j : ℕ}
    (hN : n + 1 = M * p + w) (hp : w + 1 + (d + 1) = p) (hj : j < M)
    {hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hA : j * p + (w + 1) + (d + 1) ≤ n + 1}
    {hB : (M - 1 - j) * p + (w + 1) + (d + 1) ≤ n + 1}
    (B' : CentralReadingBoard hTr hA) (Bk : CentralReadingBoard hT hB) :
    B'.board.det = Bk.board.det := by
  have hR : B'.board.rows = Bk.board.cols.image Fin.rev := by
    ext i
    rw [rotate_board_rows_iff hH hN hp hj B' Bk i, Finset.mem_image]
    constructor
    · intro h
      exact ⟨Fin.rev i, h, Fin.rev_rev i⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [Fin.rev_rev]
  have hC : B'.board.cols = Bk.board.rows.image Fin.rev := by
    ext i
    rw [rotate_board_cols_iff hH hN hp hj B' Bk i, Finset.mem_image]
    constructor
    · intro h
      exact ⟨Fin.rev i, h, Fin.rev_rev i⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [Fin.rev_rev]
  have hcard := Bk.board.card_rows_eq_card_cols
  have c1 : (Bk.board.cols.image Fin.rev).card = Bk.board.rows.card := by
    rw [Finset.card_image_of_injective _ Fin.rev_injective, ← hcard]
  have c2 : (Bk.board.rows.image Fin.rev).card = Bk.board.rows.card := by
    rw [Finset.card_image_of_injective _ Fin.rev_injective]
  rw [B'.board.det_eq_setDet, Bk.board.det_eq_setDet,
    setDet_congr (R' := Bk.board.cols.image Fin.rev) (C' := Bk.board.rows.image Fin.rev)
      _ (by rw [c1, c2]) hR hC]
  rw [setDet_eq_setDetK, setDet_eq_setDetK,
    setDetK_congr _ _ (k := (Bk.board.cols.image Fin.rev).card) (k' := Bk.board.rows.card) rfl
      (by rw [c2, c1]) c1 c2]
  exact setDetK_reflect Bk.board.rows Bk.board.cols rfl hcard.symm c1 c2


/-- If the central words of `H` at every interval equal the words of a fixed child `Y` at its
window (the conclusion of `cells_central_words_gap`), all central boards of `H` have the same
determinant as the board at the first interval. -/
theorem central_board_det_const {H Y : Diagram} (hH : IsConnectedSkew H) {n d p w M k : ℕ}
    {hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hwords : ∀ k < M, ∀ i : Fin (d + 1),
      Xw H (((k * p + (w + 1)) + i.val : ℕ) : ℤ) = Xw Y (((w + 1) + i.val : ℕ) : ℤ) ∧
        Yw H (((k * p + (w + 1)) + i.val : ℕ) : ℤ) = Yw Y (((w + 1) + i.val : ℕ) : ℤ))
    (hk : k < M) (hM : 0 < M)
    {hA : k * p + (w + 1) + (d + 1) ≤ n + 1} {h0 : 0 * p + (w + 1) + (d + 1) ≤ n + 1}
    (Bk : CentralReadingBoard hT hA) (B0 : CentralReadingBoard hT h0) :
    Bk.board.det = B0.board.det := by
  apply Bk.det_eq_of_words hH hH B0 (by omega) (by omega)
  · intro i
    rw [(hwords k hk i).1, show 0 * p + (w + 1) + i.val = (w + 1) + i.val by ring,
      ← (hwords 0 hM i).1]
    simp
  · intro i
    rw [(hwords k hk i).2, show 0 * p + (w + 1) + i.val = (w + 1) + i.val by ring,
      ← (hwords 0 hM i).2]
    simp

end SkewRestorationBash

