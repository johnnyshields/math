/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Kernel.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Minors.Irreducible

/-!
# The kernel vector of a singular matrix with an invertible proper pivot

Formalizes the generic kernel vector used in `shields-2026-skew-coframe-rigidity.tex`,
`thm:finite-exchange`: over a domain, a singular `(n+1) × (n+1)` matrix whose proper submatrix
(first row and last column deleted) has a unit determinant has a kernel vector with last entry
one.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The determinant of a matrix, in terms of its action on a vector with last entry one that
solves the proper equations. -/
theorem det_eq_mul_of_snoc (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (g : Fin n → K)
    (hg : ∀ i : Fin n, (N *ᵥ Fin.snoc (α := fun _ => K) g 1) i.succ = 0) :
    N.det = (-1) ^ n * (N.submatrix Fin.succ Fin.castSucc).det *
      (N *ᵥ Fin.snoc (α := fun _ => K) g 1) 0 := by
  classical
  set v : Fin (n + 1) → K := Fin.snoc (α := fun _ => K) g 1 with hv
  have hdet := Matrix.det_updateCol_sum N (Fin.last n) v
  have hc : v (Fin.last n) = 1 := by simp [hv]
  rw [hc, one_smul] at hdet
  set N' := N.updateCol (Fin.last n) fun k => ∑ i, v i • N k i with hN'
  have hsum : ∀ k, (∑ i, v i • N k i) = (N *ᵥ v) k := by
    intro k
    simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcol : ∀ k, N' k (Fin.last n) = (N *ᵥ v) k := by
    intro k
    rw [hN', Matrix.updateCol_self]
    exact hsum k
  have hsub : N'.submatrix (Fin.succAbove 0) (Fin.last n).succAbove =
      N.submatrix Fin.succ Fin.castSucc := by
    ext i j
    simp [hN', Fin.succAbove_last, (Fin.castSucc_lt_last j).ne]
  rw [← hdet, Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, N' i.succ (Fin.last n) = 0 := fun i => by rw [hcol]; exact hg i
  simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsub, hcol]
  simp
  ring

theorem exists_kernel [IsDomain K] (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hT : IsUnit (N.submatrix Fin.succ Fin.castSucc).det) (hN : N.det = 0) :
    ∃ v : Fin (n + 1) → K, v (Fin.last n) = 1 ∧ N *ᵥ v = 0 := by
  set T := N.submatrix Fin.succ Fin.castSucc with hT'
  let top : Fin n → K := fun i => N i.succ (Fin.last n)
  let g : Fin n → K := -(T⁻¹ *ᵥ top)
  have hTg : T *ᵥ g = -top := by
    simp only [g, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT,
      Matrix.one_mulVec]
  have hrows : ∀ i : Fin n, (N *ᵥ Fin.snoc (α := fun _ => K) g 1) i.succ = 0 := by
    intro i
    have := congrFun hTg i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, T, Matrix.submatrix_apply, top] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      mul_one]
    linear_combination this
  have h0 := det_eq_mul_of_snoc N g hrows
  rw [hN] at h0
  have h1 : (N *ᵥ Fin.snoc (α := fun _ => K) g 1) 0 = 0 := by
    have hu : IsUnit ((-1 : K) ^ n * T.det) :=
      (IsUnit.pow n isUnit_one.neg).mul hT
    have : ((-1 : K) ^ n * T.det) * (N *ᵥ Fin.snoc (α := fun _ => K) g 1) 0 = 0 := h0.symm
    exact (hu.mul_right_eq_zero).mp this
  refine ⟨Fin.snoc (α := fun _ => K) g 1, by simp, ?_⟩
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h1
  · exact hrows i

end SkewCoframeRigidity.Exchange
