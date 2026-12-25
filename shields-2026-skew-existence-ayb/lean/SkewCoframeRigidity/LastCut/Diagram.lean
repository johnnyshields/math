/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Diagram.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Core
import SkewCoframeRigidity.Coframe.Algebra

/-!
# The physical coframe of a normalized connected diagram

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The complete boundary solve»
(`sec:coframe-coordinates`, `sc:coframe-definition`).

The physical right coframe `U_D` is the coframe of `sc:coframe-definition` at the physical letters
`h_0 = 1`, `h_k = 0` for `k < 0`.  For a normalized connected diagram its proper rows and columns
form an increasing array (`properArr`) whose solution list is the list of native coefficients
(`properSol`); the coefficient of `U_D` at a position is read off this list.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap SkewCoframeRigidity.Coframe
open Polynomial

/-- The physical letter sequence `h_0 = 1`, `h_k` the generic letters, in the fraction field. -/
noncomputable def physLetters : ℕ → K := fun k => hh k

lemma letterOf_phys (k : ℤ) : letterOf physLetters k = hh k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [letterOf_of_neg _ hk, hh_of_neg hk]
  · rw [letterOf_of_nonneg _ hk]
    simp only [physLetters]
    congr 2
    exact Int.toNat_of_nonneg hk

/-- The physical right coframe `U_D` of a diagram (`sc:coframe-definition` at `h_0 = 1`). -/
noncomputable def physCoframe {n : ℕ} (D : BetaDiagram (n + 1)) : K[X] :=
  coframeOf physLetters D

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- The proper rows in increasing order (`D.row 1 … D.row n`, reversed). -/
def properRow (k : ℕ) : ℤ := if h : k < n then D.row (Fin.rev ⟨k, h⟩).succ else 0

/-- The proper columns in increasing order (the columns other than the last, reversed). -/
def properCol (k : ℕ) : ℤ := if h : k < n then D.col (Fin.rev ⟨k, h⟩).castSucc else 0

/-- The native coefficients `G_s` in the order of the increasing proper columns. -/
noncomputable def properSol (k : ℕ) : K :=
  if h : k < n then coframeVecOf physLetters D (Fin.rev ⟨k, h⟩) else 0

lemma properRow_fin (l : Fin n) : properRow D l = D.row (Fin.rev l).succ := by
  simp [properRow, l.isLt]

lemma properCol_fin (l : Fin n) : properCol D l = D.col (Fin.rev l).castSucc := by
  simp [properCol, l.isLt]

lemma properSol_fin (l : Fin n) : properSol D l = coframeVecOf physLetters D (Fin.rev l) := by
  simp [properSol, l.isLt]

lemma normalized_last {D : BetaDiagram (n + 1)} (hN : D.Normalized) : D.col (Fin.last n) = 0 :=
  hN (Nat.succ_pos n)

/-- The increasing proper array of a normalized connected diagram. -/
def properArr (hD : D.Connected) (hN : D.Normalized) : Arr n where
  x := properRow D
  y := properCol D
  x_lt i j hij hj := by
    have hi : i < n := by omega
    rw [properRow, properRow, dite_eq_left hi, dite_eq_left hj]
    apply D.row_strictAnti
    exact Fin.succ_lt_succ_iff.mpr (Fin.rev_lt_rev.mpr (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij))
  y_lt i j hij hj := by
    have hi : i < n := by omega
    rw [properCol, properCol, dite_eq_left hi, dite_eq_left hj]
    apply D.col_strictAnti
    exact Fin.castSucc_lt_castSucc_iff.mpr
      (Fin.rev_lt_rev.mpr (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij))
  y_pos j hj := by
    rw [properCol, dite_eq_left hj]
    have := D.col_strictAnti (Fin.castSucc_lt_last (Fin.rev ⟨j, hj⟩))
    rw [normalized_last hN] at this
    exact this
  feas i hi := by
    rw [properRow, properCol, dite_eq_left hi, dite_eq_left hi]
    have := hD.2 (Fin.rev ⟨i, hi⟩).castSucc (by simp; omega)
    exact this


lemma properMatrix_phys_det_ne_zero (hD : D.Connected) :
    (properMatrixOf physLetters D).det ≠ 0 := by
  have hm : properMatrixOf physLetters D = D.cornerBoard.map toFrac := by
    ext i j
    simp [properMatrixOf, BetaDiagram.cornerBoard, betaBoard, letterOf_phys, hh]
  rw [hm, det_map_toFrac]
  exact toFrac_ne_zero.mpr (D.cornerPolynomial_ne_zero hD)

/-- The native coefficients solve the coframe equations of the proper array. -/
theorem properArr_solves (hD : D.Connected) (hN : D.Normalized) :
    (properArr D hD hN).toBlk.Solves (properSol D) := by
  intro i
  have e := congrFun (properMatrix_mulVec_coframeVecOf physLetters D
    (properMatrix_phys_det_ne_zero D hD)) (Fin.rev i)
  simp only [Matrix.mulVec, dotProduct, properMatrixOf, Matrix.of_apply, topVecOf, Pi.neg_apply,
    letterOf_phys, normalized_last hN, sub_zero] at e
  change hh (properRow D i) + ∑ j : Fin n, hh (properRow D i - properCol D j) * properSol D j = 0
  rw [properRow_fin]
  have h2 : ∑ j : Fin n, hh (D.row (Fin.rev i).succ - properCol D j) * properSol D j =
      ∑ j : Fin n, hh (D.row (Fin.rev i).succ - D.col j.castSucc) *
        coframeVecOf physLetters D j := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j' : Fin n => hh (D.row (Fin.rev i).succ -
      D.col j'.castSucc) * coframeVecOf physLetters D j')]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.revPerm_apply, properCol_fin, properSol_fin]
  rw [h2, e]
  ring


lemma colPos_eq (hN : D.Normalized) (j : Fin n) : colPos D j = (D.col j.castSucc).toNat := by
  simp [colPos, normalized_last hN]

/-- The constant coefficient of the physical coframe is one. -/
theorem physCoframe_coeff_zero : (physCoframe D).coeff 0 = 1 := by
  unfold physCoframe
  rw [coframeOf_eq_uniPoly, uniPoly_coeff_zero_of_pos _ _ (colPos_pos D)]

/-- The coefficient of the physical coframe at the `l`-th proper column is the native
coefficient. -/
theorem physCoframe_coeff_col (hN : D.Normalized) {l : ℕ} (hl : l < n) :
    (physCoframe D).coeff (properCol D l).toNat = properSol D l := by
  unfold physCoframe
  rw [coframeOf_eq_uniPoly]
  have h := uniPoly_coeff_apply (coframeVecOf physLetters D) (colPos D) (colPos_injective D)
    (colPos_pos D) (Fin.rev ⟨l, hl⟩)
  have e : colPos D (Fin.rev ⟨l, hl⟩) = (properCol D l).toNat := by
    rw [colPos_eq D hN, properCol, dite_eq_left hl]
  rw [e] at h
  rw [h, properSol, dite_eq_left hl]

/-- The coefficient of the physical coframe vanishes at a positive position that is not a proper
column. -/
theorem physCoframe_coeff_of_not_col (hN : D.Normalized) {k : ℕ} (hk : 0 < k)
    (h : ∀ l, l < n → properCol D l ≠ k) : (physCoframe D).coeff k = 0 := by
  unfold physCoframe
  rw [coframeOf_eq_uniPoly]
  apply uniPoly_coeff_of_ne _ _ _ hk
  intro j hj
  rw [colPos_eq D hN] at hj
  have h1 := h (Fin.rev j).val (Fin.rev j).isLt
  apply h1
  rw [properCol_fin, Fin.rev_rev]
  have hpos : 0 < D.col j.castSucc := by
    have := D.col_strictAnti (Fin.castSucc_lt_last j)
    rw [normalized_last hN] at this
    exact this
  omega

end SkewCoframeRigidity.LastCut
