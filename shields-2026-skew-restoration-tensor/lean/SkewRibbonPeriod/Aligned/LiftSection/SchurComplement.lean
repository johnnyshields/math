-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SchurComplement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SchurComplement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SchurComplement.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SkewGluing.Irreducibility

/-!
# The Schur complement of the bordered matrix of a profile

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): the source determinant of a profile is its proper
determinant times the top residual of the source inverse.

For a square matrix `M` of size `n + 1` whose proper block `A = M[1..n, 0..n-1]` is invertible,
with border `b_i = M_{i+1, n}` and top row `r_j = M_{0 j}`, and `u = A⁻¹ b`,
`det M = (-1)^n det A (M_{0 n} - ∑_j r_j u_j)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **Schur complement of the bordered matrix.**  If `A u = b`, where `A` is the block of rows
`1, …, n` and columns `0, …, n - 1` and `b` the last column below the top row, then
`det M = (-1)^n det A (M_{0 n} - ∑_j M_{0 j} u_j)`. -/
theorem det_bordered_eq (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (u : Fin n → K)
    (hu : ∀ i : Fin n, ∑ j : Fin n, M i.succ j.castSucc * u j = M i.succ (Fin.last n)) :
    M.det = (-1) ^ n * (M.submatrix Fin.succ Fin.castSucc).det *
      (M 0 (Fin.last n) - ∑ j : Fin n, M 0 j.castSucc * u j) := by
  set c : Fin (n + 1) → K := Fin.snoc (fun j : Fin n => -u j) 1 with hc
  set M' := M.updateCol (Fin.last n) (fun k => ∑ i, c i • M k i) with hM'
  have hdet : M'.det = M.det := by
    rw [hM', det_updateCol_sum]
    simp [hc]
  have hlast : ∀ k, M' k (Fin.last n) = M k (Fin.last n) - ∑ j : Fin n, u j * M k j.castSucc := by
    intro k
    simp only [hM', updateCol_self, Fin.sum_univ_castSucc, hc, Fin.snoc_castSucc, Fin.snoc_last,
      smul_eq_mul, one_mul, neg_mul]
    rw [sub_eq_add_neg, add_comm, Finset.sum_neg_distrib]
  have hcol : ∀ k : Fin n, M' k.succ (Fin.last n) = 0 := by
    intro k
    rw [hlast, sub_eq_zero]
    rw [← hu k]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← hdet, det_succ_column M' (Fin.last n), Fin.sum_univ_succ]
  have hz : ∀ k : Fin n, (-1 : K) ^ ((k.succ : ℕ) + (Fin.last n : ℕ)) * M' k.succ (Fin.last n) *
      det (M'.submatrix k.succ.succAbove (Fin.last n).succAbove) = 0 := by
    intro k; rw [hcol]; simp
  rw [Finset.sum_eq_zero (fun k _ => hz k)]
  have hA : M'.submatrix (Fin.succ : Fin n → Fin (n + 1))
      (Fin.last n).succAbove = M.submatrix Fin.succ Fin.castSucc := by
    ext a b
    simp [hM', Fin.succAbove_last, updateCol_ne (Fin.castSucc_lt_last b).ne]
  rw [add_zero, hlast]
  simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succ_zero_eq_one, Fin.succAbove_zero]
  rw [show M'.submatrix (Fin.succ : Fin n → Fin (n + 1)) (Fin.last n).succAbove = _ from hA]
  simp only [mul_comm (u _) (M 0 _)]
  ring


open SkewGluing in
/-- **The source determinant of a profile at a point.**  Let `φ : Λ → K` be a ring homomorphism
(the raw labels `h_m ↦ φ(h_m)`) and `c` the coefficients of a coframe `∑_j c_j z^{ζ_j}` with
`c_n = 1`, whose product with `∑ φ(h_m) z^m` vanishes at every proper row label `ξ_i`, `i ≥ 1`.
Then `φ(s_P) = (-1)^n det A · [z^{ξ_0}] (H G)`, where `A` is the proper matrix. -/
theorem eval_schur_eq_of_coframe {n : ℕ} (P : Profile n) (φ : Lambda →+* K) (c : Fin (n + 1) → K)
    (hlast : c (Fin.last n) = 1)
    (hrows : ∀ i : Fin n, ∑ j, c j * φ (hh (P.xi i.succ - P.zeta j)) = 0) :
    φ P.schur = (-1) ^ n *
      ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det *
      ∑ j, c j * φ (hh (P.xi 0 - P.zeta j)) := by
  have hz : P.zeta (Fin.last n) = 0 := Profile.zeta_last P
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (jtMatrix P.xi P.zeta).map φ
  have hM : φ P.schur = M.det := by
    rw [schur_eq_det_jtMatrix, RingHom.map_det]; rfl
  have hA : M.submatrix Fin.succ Fin.castSucc =
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ := by
    ext a b; simp [M, jtMatrix]
  have := det_bordered_eq M (fun j => -c j.castSucc) (by
    intro i
    have h := hrows i
    rw [Fin.sum_univ_castSucc, hlast, hz] at h
    simp only [M, Matrix.map_apply, jtMatrix, Matrix.of_apply, hz, sub_zero]
    simp only [mul_neg, Finset.sum_neg_distrib, sub_zero, one_mul] at h ⊢
    have e : ∑ j : Fin n, φ (hh (P.xi i.succ - P.zeta j.castSucc)) * c j.castSucc =
        ∑ j : Fin n, c j.castSucc * φ (hh (P.xi i.succ - P.zeta j.castSucc)) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e]; linear_combination -h)
  rw [hM, this, hA]
  congr 1
  rw [Fin.sum_univ_castSucc, hlast, hz]
  simp only [M, Matrix.map_apply, jtMatrix, Matrix.of_apply, hz, sub_zero, one_mul]
  simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end SkewRibbonPeriod
