/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.RowCap.Basic
import SkewCoframeRigidity.Splice
import SkewCoframeRigidity.Unshifted.Components

/-!
# Native diagrams and the opposite row cap

Identifies the increasing flags with the existing normalized beta diagrams and the opposite
cap with a half-turn, as used in `sc:row-cap-modular`.
-/

namespace SkewCoframeRigidity.RowCap.Flags

open SkewCofactorIndependence

variable {n : ℕ}

/-- Read increasing flags in the decreasing order of `BetaDiagram`. -/
def toBetaDiagram (J : Flags n) : BetaDiagram (n + 1) where
  row i := J.x i.rev
  col i := J.y i.rev
  row_strictAnti := fun _ _ h => J.x_strictMono (Fin.rev_lt_rev.mpr h)
  col_strictAnti := fun _ _ h => J.y_strictMono (Fin.rev_lt_rev.mpr h)
  row_nonempty i := J.diag_pos i.rev

private theorem rev_neighbor (i : Fin n) :
    (i.succ.rev : Fin (n + 1)).val + 1 = i.castSucc.rev.val := by
  simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  omega

lemma toBetaDiagram_connected (J : Flags n) : J.toBetaDiagram.Connected := by
  refine ⟨Nat.succ_pos n, fun i hi => ?_⟩
  let k : Fin n := ⟨n - (i.val + 1), by omega⟩
  have e₁ : k.succ.rev = i := by ext; simp [k, Fin.val_rev]; omega
  have e₂ : k.castSucc.rev = ⟨i.val + 1, hi⟩ := by
    ext
    rw [← rev_neighbor, e₁]
  have h := J.adjacent k
  change J.y i.rev ≤ J.x (⟨i.val + 1, hi⟩ : Fin (n + 1)).rev
  have e₃ : i.rev = k.succ := by rw [← e₁, Fin.rev_rev]
  have e₄ : (⟨i.val + 1, hi⟩ : Fin (n + 1)).rev = k.castSucc := by
    rw [← e₂, Fin.rev_rev]
  rw [e₃, e₄]
  exact h

lemma toBetaDiagram_col_last (J : Flags n) : J.toBetaDiagram.col (Fin.last n) = 0 := by
  simpa only [toBetaDiagram, Fin.rev_last] using J.y_zero

/-- Read a normalized connected beta diagram in increasing order. -/
def ofBetaDiagram (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (hn : D.col (Fin.last n) = 0) : Flags n where
  x i := D.row i.rev
  y i := D.col i.rev
  x_strictMono := fun _ _ h => D.row_strictAnti (Fin.rev_lt_rev.mpr h)
  y_strictMono := fun _ _ h => D.col_strictAnti (Fin.rev_lt_rev.mpr h)
  y_zero := by simpa only [Fin.rev_zero] using hn
  diag_pos i := D.row_nonempty i.rev
  adjacent i := by
    have he := rev_neighbor i
    have h := hD.2 i.succ.rev (by omega)
    change D.col i.succ.rev ≤ D.row i.castSucc.rev
    convert h using 2
    exact Fin.ext he.symm

@[simp] lemma ofBetaDiagram_toBetaDiagram (J : Flags n) :
    ofBetaDiagram J.toBetaDiagram J.toBetaDiagram_connected J.toBetaDiagram_col_last = J := by
  apply ext_xy <;> intro i <;> simp [ofBetaDiagram, toBetaDiagram]

@[simp] lemma toBetaDiagram_ofBetaDiagram (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (hn : D.col (Fin.last n) = 0) : (ofBetaDiagram D hD hn).toBetaDiagram = D := by
  cases D with
  | mk row col hr hc hd =>
    simp only [toBetaDiagram, ofBetaDiagram, Fin.rev_rev]

/-- The determinant is unchanged by simultaneous reversal. -/
@[simp] lemma schur_toBetaDiagram (J : Flags n) : J.toBetaDiagram.schur = J.whole := by
  have h : J.toBetaDiagram.matrix = (board J.x J.y).submatrix Fin.revPerm Fin.revPerm := rfl
  rw [BetaDiagram.schur, h, Matrix.det_submatrix_equiv_self, whole]

/-- The diagram at the other end, obtained by normalization after rotation. -/
def rotate (J : Flags n) : Flags n :=
  ofBetaDiagram J.toBetaDiagram.rotation J.toBetaDiagram_connected.rotation
    (J.toBetaDiagram.rotation_col_last J.toBetaDiagram_col_last)

@[simp] lemma rotate_rotate (J : Flags n) : J.rotate.rotate = J := by
  simp [rotate]

@[simp] lemma whole_rotate (J : Flags n) : J.rotate.whole = J.whole := by
  rw [← schur_toBetaDiagram, ← schur_toBetaDiagram J]
  simp [rotate, BetaDiagram.schur_rotation]

private lemma rotate_x (J : Flags n) (i : Fin (n + 1)) :
    J.rotate.x i = J.toBetaDiagram.largestLabel - J.y i.rev := by
  change J.toBetaDiagram.largestLabel - J.y i.rev.rev.rev = _
  rw [Fin.rev_rev]

private lemma rotate_y (J : Flags n) (i : Fin (n + 1)) :
    J.rotate.y i = J.toBetaDiagram.largestLabel - J.x i.rev := by
  change J.toBetaDiagram.largestLabel - J.x i.rev.rev.rev = _
  rw [Fin.rev_rev]

/-- Adding the cap at the opposite end moves the last row flag by `c`. -/
lemma cap_rotate (J : Flags n) (c : ℤ) : J.rotate.cap c =
    (board (fun i => if i = Fin.last n then J.x i + c else J.x i) J.y).det := by
  let M := board (fun i => if i = Fin.last n then J.x i + c else J.x i) J.y
  have h : board J.rotate.x (capCols J.rotate.y c) =
      M.transpose.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [M, board, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Fin.revPerm_apply, capCols, rotate_x, rotate_y]
    congr 1
    by_cases hj : j = 0
    · subst j
      rw [Fin.rev_zero, ite_eq_left rfl, ite_eq_left rfl]
      ring_nf
    · have hj' : j.rev ≠ Fin.last n := by
        intro he
        apply hj
        simpa only [Fin.rev_rev, Fin.rev_last] using congrArg Fin.rev he
      rw [ite_eq_right hj, ite_eq_right hj']
      ring_nf
  rw [cap, h, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- The normalized diagram with a single row of length `c`. -/
def straightRow (c : ℤ) (hc : 0 < c) : BetaDiagram 1 where
  row := fun _ => c
  col := fun _ => 0
  row_strictAnti := fun _ j h => by have := j.isLt; omega
  col_strictAnti := fun _ j h => by have := j.isLt; omega
  row_nonempty := fun _ => hc

private theorem straight_row_splice (J : Flags n) (c : ℤ) (hc : 0 < c) :
    (splice (straightRow c hc) J.toBetaDiagram rfl J.toBetaDiagram_col_last).schur =
      J.rotate.cap c := by
  let D := splice (straightRow c hc) J.toBetaDiagram rfl J.toBetaDiagram_col_last
  let e : Fin (n + 1) ≃ Fin (0 + n + 1) := finCongr (by omega)
  let M := board (fun i => if i = Fin.last n then J.x i + c else J.x i) J.y
  have hm : D.matrix.submatrix e e = M.submatrix Fin.revPerm Fin.revPerm := by
    have hrev (i : Fin (n + 1)) : i.rev = Fin.last n ↔ i = 0 := by
      rw [← Fin.rev_zero, Fin.rev_inj]
    have hi (i : Fin (n + 1)) : (e i).val < 0 + 1 ↔ i = 0 := by
      rw [show (e i).val = i.val from rfl, ← Fin.val_eq_zero_iff]
      omega
    have he (i : Fin (n + 1)) : (⟨(e i).val - 0, i.isLt⟩ : Fin (n + 1)) = i := rfl
    apply Matrix.ext
    intro i j
    change complete (spliceRow (straightRow c hc) J.toBetaDiagram (e i) -
      spliceCol (straightRow c hc) J.toBetaDiagram (e j)) =
      complete ((if i.rev = Fin.last n then J.x i.rev + c else J.x i.rev) - J.y j.rev)
    simp only [hrev]
    congr 1
    have hcol : spliceCol (straightRow c hc) J.toBetaDiagram (e j) = J.y j.rev := by
      rw [spliceCol_bot _ _ _ (Nat.not_lt_zero _), he]
      rfl
    rw [hcol]
    by_cases h : i = 0
    · subst i
      rw [spliceRow_top _ _ _ ((hi 0).mpr rfl), ite_eq_left rfl]
      rfl
    · rw [spliceRow_bot _ _ _ (h ∘ (hi i).mp), he, ite_eq_right h]
      rfl
  rw [cap_rotate]
  change D.matrix.det = M.det
  rw [← Matrix.det_submatrix_equiv_self e D.matrix, hm, Matrix.det_submatrix_equiv_self]

/-- The physical row cap is the rotation of a straight-row splice on the rotated diagram. -/
theorem cap_eq_straight_row_splice (J : Flags n) (c : ℤ) (hc : 0 < c) :
    J.cap c = (splice (straightRow c hc) J.rotate.toBetaDiagram rfl
      J.rotate.toBetaDiagram_col_last).rotation.schur := by
  rw [BetaDiagram.schur_rotation, straight_row_splice, rotate_rotate]

end SkewCoframeRigidity.RowCap.Flags
