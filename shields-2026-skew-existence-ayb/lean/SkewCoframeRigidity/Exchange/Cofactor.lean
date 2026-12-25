/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Cofactor.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Defs

/-!
# The rank-one adjugate of a singular Jacobi–Trudi matrix

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`, `eq:exchange-cofactor`).  For a letter sequence `h` in a field with an
invertible proper matrix `T_D` and `s_D(h) = 0`, the Jacobi–Trudi matrix has rank `r - 1`; its
right kernel is spanned by the coframe vector and its left kernel by the coframe vector of the
half-turn, and the adjugate is `κ · u vᵀ`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} {E : Type*} [Field E]

section Kernel

variable (h : ℕ → E) (D : BetaDiagram (n + 1))

/-- The coframe vector with the entry one at the last column: the coefficients of `U_D`. -/
noncomputable def kerVec : Fin (n + 1) → E := Fin.snoc (α := fun _ => E) (coframeVecOf h D) 1

theorem fullMatrix_mulVec_kerVec (hT : (properMatrixOf h D).det ≠ 0) (hs : schurOf h D = 0) :
    fullMatrixOf h D *ᵥ kerVec h D = 0 := by
  have hg := properMatrix_mulVec_coframeVecOf h D hT
  have hκ : cornerOf h D ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hT
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have h1 := schurOf_eq_corner_mul h D _ hg
    rw [hs] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left hκ
    rw [coeff_span] at h2
    simp only [Matrix.mulVec, dotProduct, kerVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.zero_apply, mul_one]
    rw [← h2]
    unfold fullMatrixOf
    simp only [Matrix.of_apply]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have := congrFun hg i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, topVecOf, properMatrixOf,
      Matrix.of_apply] at this
    simp only [Matrix.mulVec, dotProduct, kerVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.zero_apply, mul_one, fullMatrixOf, Matrix.of_apply]
    linear_combination this

theorem eq_smul_kerVec (hT : (properMatrixOf h D).det ≠ 0) (w : Fin (n + 1) → E)
    (hw : fullMatrixOf h D *ᵥ w = 0) : w = w (Fin.last n) • kerVec h D := by
  have hg := properMatrix_mulVec_coframeVecOf h D hT
  have hrows : properMatrixOf h D *ᵥ (fun j : Fin n => w j.castSucc - w (Fin.last n) *
      coframeVecOf h D j) = 0 := by
    funext i
    have h1 := congrFun hw i.succ
    have h2 := congrFun hg i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, topVecOf, properMatrixOf,
      Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_castSucc, fullMatrixOf] at h1 h2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e : ∑ x : Fin n, letterOf h (D.row i.succ - D.col x.castSucc) *
        (w (Fin.last n) * coframeVecOf h D x) =
        w (Fin.last n) * ∑ x : Fin n, letterOf h (D.row i.succ - D.col x.castSucc) *
          coframeVecOf h D x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    linear_combination h1 - w (Fin.last n) * h2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hT hrows
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [kerVec]
  · have := congrFun h0 j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    simp [kerVec, this]

theorem det_proper_rotation (hT : (properMatrixOf h D).det ≠ 0) :
    (properMatrixOf h D.rotation).det ≠ 0 := by
  rw [properMatrixOf_rotation, Matrix.det_transpose_submatrix_rev]; exact hT

theorem rotation_mulVec_apply (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    (fullMatrixOf h D.rotation *ᵥ v) i = Matrix.vecMul (fun a => v a.rev) (fullMatrixOf h D) i.rev := by
  rw [fullMatrixOf_rotation]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.vecMul]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  ring

/-- The coefficients of `U_{D*}` read in the order of the rows of `D`: a left kernel vector. -/
noncomputable def leftVec : Fin (n + 1) → E := fun a => kerVec h D.rotation a.rev

/-- The left kernel: `vᵀ N = 0`.  No consumer: the left-kernel half of the rank-one description
in `eq:exchange-cofactor`, stated for completeness. -/
theorem vecMul_leftVec (hT : (properMatrixOf h D).det ≠ 0) (hs : schurOf h D = 0) :
    Matrix.vecMul (leftVec h D) (fullMatrixOf h D) = 0 := by
  have := fullMatrix_mulVec_kerVec h D.rotation (det_proper_rotation h D hT)
    (by rw [schurOf_rotation]; exact hs)
  funext j
  have h2 := congrFun this j.rev
  rw [rotation_mulVec_apply, Fin.rev_rev] at h2
  exact h2

theorem eq_smul_leftVec (hT : (properMatrixOf h D).det ≠ 0) (w : Fin (n + 1) → E)
    (hw : Matrix.vecMul w (fullMatrixOf h D) = 0) : w = w 0 • leftVec h D := by
  have h1 : fullMatrixOf h D.rotation *ᵥ (fun a => w a.rev) = 0 := by
    funext i
    rw [rotation_mulVec_apply]
    simp only [Fin.rev_rev]
    exact congrFun hw i.rev
  have := eq_smul_kerVec h D.rotation (det_proper_rotation h D hT) _ h1
  funext a
  have h2 := congrFun this a.rev
  simp only [Fin.rev_rev, Pi.smul_apply, smul_eq_mul, Fin.rev_last] at h2
  rw [h2]
  simp [leftVec]

/-- The adjugate of the singular Jacobi–Trudi matrix is the rank-one matrix `κ · u vᵀ`. -/
theorem adjugate_fullMatrix (hT : (properMatrixOf h D).det ≠ 0) (hs : schurOf h D = 0)
    (b a : Fin (n + 1)) :
    (fullMatrixOf h D).adjugate b a = cornerOf h D * kerVec h D b * leftVec h D a := by
  set N := fullMatrixOf h D with hN
  have hdet : N.det = 0 := hs
  have hcol : ∀ i, (fun j => N.adjugate j i) = N.adjugate (Fin.last n) i • kerVec h D := by
    intro i
    have h0 : N *ᵥ (fun j => N.adjugate j i) = 0 := by
      funext r
      have := congrFun (congrFun (Matrix.mul_adjugate N) r) i
      simpa [Matrix.mulVec, dotProduct, hdet, Matrix.smul_apply, Matrix.one_apply,
        Matrix.mul_apply] using this
    exact eq_smul_kerVec h D hT _ h0
  have hrow : ∀ j, (fun i => N.adjugate j i) = N.adjugate j 0 • leftVec h D := by
    intro j
    have h0 : Matrix.vecMul (fun i => N.adjugate j i) N = 0 := by
      funext r
      have := congrFun (congrFun (Matrix.adjugate_mul N) j) r
      simpa [Matrix.vecMul, dotProduct, hdet, Matrix.smul_apply, Matrix.one_apply,
        Matrix.mul_apply] using this
    exact eq_smul_leftVec h D hT _ h0
  have h1 : N.adjugate b a = N.adjugate (Fin.last n) a * kerVec h D b := by
    have := congrFun (hcol a) b
    simpa [mul_comm] using this
  have h2 : N.adjugate (Fin.last n) a = N.adjugate (Fin.last n) 0 * leftVec h D a := by
    have := congrFun (hrow (Fin.last n)) a
    simpa using this
  have h3 : N.adjugate (Fin.last n) 0 = cornerOf h D := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, cornerOf]
    simp only [Fin.val_last, Fin.succAbove_zero, Fin.succAbove_last, Fin.val_zero, zero_add]
    rfl
  rw [h1, h2, h3]
  ring

/-- The coefficient of `U_D` at `k` is the sum of the kernel entries of the columns with flag
`k`. -/
theorem coeff_coframeOf_eq_sum (hDn : D.col (Fin.last n) = 0) (k : ℕ) :
    (coframeOf h D).coeff k = ∑ b, if D.col b = (k : ℤ) then kerVec h D b else 0 := by
  rw [coframeOf_eq_uniPoly, uniPoly_coeff, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, kerVec, hDn]
  have : ∀ j : Fin n, (D.col j.castSucc = (k : ℤ)) ↔ colPos D j = k := fun j => by
    rw [col_castSucc_eq D hDn j]; exact_mod_cast Iff.rfl
  simp only [this]
  have h0 : (0 : ℤ) = (k : ℤ) ↔ k = 0 := by omega
  simp only [h0]
  rw [add_comm]

theorem coeff_coframeOf_zero' : (coframeOf h D).coeff 0 = 1 := by
  rw [coframeOf_eq_uniPoly]; exact uniPoly_coeff_zero_of_pos _ _ (colPos_pos D)

/-- The signed cofactor at flags `(x, y)` equals `κ [U_D]_y [U_{D*}]_{M-x}`. -/
theorem cofactorAt_eq (hT : (properMatrixOf h D).det ≠ 0) (hs : schurOf h D = 0)
    (hDn : D.col (Fin.last n) = 0) {x : ℕ} (hx : x ≤ span D) (y : ℕ) :
    cofactorAt h D x y = cornerOf h D * (coframeOf h D).coeff y *
      (coframeOf h D.rotation).coeff (span D - x) := by
  have hn' : D.rotation.col (Fin.last n) = 0 := BetaDiagram.rotation_col_last D hDn
  have hy : (coframeOf h D).coeff y = ∑ b, if D.col b = (y : ℤ) then kerVec h D b else 0 :=
    coeff_coframeOf_eq_sum h D hDn y
  have hxx : (coframeOf h D.rotation).coeff (span D - x) =
      ∑ a, if D.row a = (x : ℤ) then leftVec h D a else 0 := by
    rw [coeff_coframeOf_eq_sum h D.rotation hn']
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.revPerm_apply, BetaDiagram.rotation_col, Fin.rev_rev, leftVec]
    have hM := span_cast D
    have : (D.largestLabel - D.row a = ((span D - x : ℕ) : ℤ)) ↔ D.row a = (x : ℤ) := by
      push_cast [Nat.cast_sub hx]
      omega
    simp only [this]
  rw [hy, hxx]
  unfold cofactorAt
  simp only [adjugate_fullMatrix h D hT hs, ite_and]
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : D.row a = (x : ℤ)
  · simp only [ha, ite_true, mul_comm _ (leftVec h D a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  · simp [ha]

end Kernel

end SkewCoframeRigidity.Exchange
