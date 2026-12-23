/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/OrdinaryAnchorCoframes.lean (dependency closure of the cell admission)
import SkewRestorationClock.PhysicalPoleTensor
import SkewCoframeRigidity.Coframe.Algebra
import SkewCoframeRigidity.Unshifted.Components

/-!
# Placed anchor coframes over a field

The lower bordered solve gives both full coefficient lists in their own
physical coordinates before any map or pole specialization.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe

variable {w r : ℕ}
local notation "Seat" => Fin (w + 1)

private theorem toeplitz_letter {K : Type*} [CommRing K] (h : ℕ → K) (i j : Seat) :
    Shields.toeplitzLower h (w + 1) i j = letterOf h ((i.val : ℤ) - j.val) := by
  rw [Shields.toeplitzLower_apply, letterOf]
  by_cases hij : j.val ≤ i.val
  · have h0 : ¬ (i.val : ℤ) - j.val < 0 := by omega
    have hsub : ((i.val : ℤ) - j.val).toNat = i.val - j.val := by omega
    rw [ite_eq_left hij, ite_eq_right h0, hsub]
  · have h0 : (i.val : ℤ) - j.val < 0 := by omega
    rw [ite_eq_right hij, ite_eq_left h0]

private theorem placed_output_coeff {K : Type*} [Field K] (D : BetaDiagram (r + 1))
    (h : ℕ → K) (cols : (Fin r ⊕ Unit) ↪ Seat) (B : Matrix (Fin r) (Fin r) K)
    (b : Fin r → K) (hc : cols (Sum.inr ()) = 0)
    (hp : ∀ j, (cols (Sum.inl j)).val = colPos D j)
    (hv : ∀ j, -(B *ᵥ b) j = coframeVecOf h D j) (i : Seat) :
    placedAnchorOutput cols B b i = (coframeOf h D).coeff i.val := by
  classical
  change (((1 : Matrix Seat Seat K).submatrix cols id).transpose *ᵥ anchorOutput B b) i = _
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_sum_type, coframeOf_eq_uniPoly, uniPoly_coeff]
  have hseat (j : Fin r) : cols (Sum.inl j) = i ↔ colPos D j = i.val := by
    rw [Fin.ext_iff, hp j]
  have hzero : (0 : Seat) = i ↔ i.val = 0 := by
    rw [Fin.ext_iff, Fin.val_zero, eq_comm]
  simp only [Matrix.one_apply, id_eq, anchorOutput, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Fintype.sum_unique, hc, hseat, hzero, ite_mul, one_mul, zero_mul, mul_one, hv, add_comm]

private theorem placed_input_coeff {K : Type*} [Field K] (D : BetaDiagram (r + 1))
    (hW : span D = w) (h : ℕ → K) (rows : (Fin r ⊕ Unit) ↪ Seat)
    (B : Matrix (Fin r) (Fin r) K) (v : Fin r → K)
    (hr : rows (Sum.inr ()) = Fin.last w)
    (hp : ∀ j, (rows (Sum.inl j)).val = rowPos D j)
    (hv : ∀ j, -(v ᵥ* B) j = coframeVecOf h D.rotation j.rev) (i : Seat) :
    placedAnchorInput rows B v i.rev = (coframeOf h D.rotation).coeff i.val := by
  classical
  change (anchorInput B v ᵥ* (1 : Matrix Seat Seat K).submatrix rows id) i.rev = _
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
  rw [Fintype.sum_sum_type, coframeOf_eq_uniPoly, uniPoly_coeff]
  have hseat (j : Fin r) : rows (Sum.inl j) = i.rev ↔ colPos D.rotation j.rev = i.val := by
    have h := colPos_rotation_add D j.rev
    rw [Fin.rev_rev, hW] at h
    have hi := i.isLt
    rw [Fin.ext_iff, hp j, Fin.val_rev]
    omega
  have hzero : Fin.last w = i.rev ↔ i.val = 0 := by
    constructor
    · intro he
      have h := congrArg Fin.rev he
      rw [Fin.rev_last, Fin.rev_rev] at h
      exact (congrArg Fin.val h).symm
    · intro he
      have hi : i = 0 := Fin.ext he
      simp [hi, Fin.rev_zero]
  simp only [Matrix.one_apply, id_eq, anchorInput, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Fintype.sum_unique, hr, hseat, hzero, mul_ite, mul_one, mul_zero, hv]
  rw [add_comm]
  exact congrArg (fun x : K => (if i.val = 0 then 1 else 0) + x)
    (Equiv.sum_comp Fin.revPerm (fun j =>
      if colPos D.rotation j = i.val then coframeVecOf h D.rotation j else 0))

/-- The complete proper solve gives the right coframe on the actual columns
and the reflected right coframe on the reversed actual rows. This comparison
uses the same letter sequence in the matrix and in both coframes. -/
theorem ordinary_anchor_coframes {K : Type*} [Field K] (D : BetaDiagram (r + 1))
    (hW : span D = w) (h : ℕ → K) (rows cols : (Fin r ⊕ Unit) ↪ Seat)
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (hrows : ∀ i, (rows (Sum.inl i)).val = rowPos D i)
    (hcols : ∀ j, (cols (Sum.inl j)).val = colPos D j)
    (B : Matrix (Fin r) (Fin r) K)
    (hAB : (Shields.toeplitzLower h (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    let H := Shields.toeplitzLower h (w + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    ∀ i : Seat, placedAnchorOutput cols B b i = (coframeOf h D).coeff i.val ∧
      placedAnchorInput rows B v i.rev = (coframeOf h D.rotation).coeff i.val := by
  intro H b v i
  have hproper : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = properMatrixOf h D := by
    apply Matrix.ext
    intro j k
    change Shields.toeplitzLower h (w + 1) (rows (Sum.inl j)) (cols (Sum.inl k)) =
      letterOf h (D.row j.succ - D.col k.castSucc)
    rw [toeplitz_letter (K := K), hrows j, hcols k, rowPos_cast, colPos_cast]
    congr 1
    ring
  have hB : (properMatrixOf h D)⁻¹ = B := by
    apply Matrix.inv_eq_right_inv
    rw [← hproper]
    exact hAB
  have hb : b = topVecOf h D := by
    funext j
    change Shields.toeplitzLower h (w + 1) (rows (Sum.inl j)) (cols (Sum.inr ())) =
      letterOf h (D.row j.succ - D.col (Fin.last r))
    rw [hc, toeplitz_letter (K := K), hrows j, rowPos_cast, Fin.val_zero, Nat.cast_zero, sub_zero]
  have hbV (j : Fin r) : -(B *ᵥ b) j = coframeVecOf h D j := by
    simp only [coframeVecOf, Pi.neg_apply, hB, hb]
  have hv : topVecOf h D.rotation = v ∘ Fin.rev := by
    funext j
    change letterOf h (D.rotation.row j.succ - D.rotation.col (Fin.last r)) =
      Shields.toeplitzLower h (w + 1) (rows (Sum.inr ())) (cols (Sum.inl j.rev))
    rw [hr, toeplitz_letter (K := K), hcols j.rev, ← rowPos_cast, Fin.val_last]
    have hl := rowPos_rotation_add D j
    rw [hW] at hl
    congr 1
    omega
  have hBr : (properMatrixOf h D.rotation)⁻¹ = B.transpose.submatrix Fin.revPerm Fin.revPerm := by
    rw [properMatrixOf_rotation]
    change ((properMatrixOf h D).transpose.submatrix Fin.revPerm Fin.revPerm)⁻¹ = _
    rw [Matrix.inv_submatrix_equiv, ← Matrix.transpose_nonsing_inv, hB]
  have hvV (j : Fin r) : -(v ᵥ* B) j = coframeVecOf h D.rotation j.rev := by
    simp only [coframeVecOf, Pi.neg_apply, hBr, hv]
    congr 1
    change (∑ k : Fin r, v k * B k j) = ∑ k : Fin r, B k.rev j.rev.rev * v k.rev
    rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin r => v k * B k j)]
    exact Finset.sum_congr rfl fun k _ => by simp only [Fin.revPerm_apply, Fin.rev_rev, mul_comm]
  exact ⟨placed_output_coeff D h cols B b hc hcols hbV i,
    placed_input_coeff D hW h rows B v hr hrows hvV i⟩

end SkewRestorationClock
