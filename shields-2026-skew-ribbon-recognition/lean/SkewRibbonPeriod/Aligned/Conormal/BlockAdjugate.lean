-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/BlockAdjugate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# Adjugates of block-triangular matrices, and rank-one adjugates

Supports the ordered conormal chain of `lem:conormal-caps` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`, `eq:ordered-conormal-chain`).

* `adjugate_fromBlocks_zero₂₁`: for an upper block-triangular `M = [[A, B], [0, D]]` over a
  commutative ring, `adj M = [[det D · adj A, -adj A · B · adj D], [0, det A · adj D]]`.  The
  off-diagonal block is the link term `adj(G_i) E_{i,i+1} adj(G_{i+1})` of the chain; its entry at
  the last column of `A` and the first row of `D` is, up to sign, the determinant of `M` with that
  row and column deleted (`adjugate_fin_succ_eq_det_submatrix`), the raw determinant of a link
  numerator.
* `adjugate_rank_one`: over a field, a singular matrix with a nonzero cofactor `κ = adj(M)_{a,b}`
  has rank-one adjugate, `κ · adj(M)_{i,j} = adj(M)_{i,b} · adj(M)_{a,j}`.  Modulo a component
  prime, each occurrence `G_i` has rank one less than its size and a nonzero proper corner, so its
  adjugate is the product of the normalized vectors `a_i`, `b_i` of the chain.

The block identity is proved for regular determinants and transferred by the `X • 1 + C M`
deformation, as in Mathlib's `adjugate_mul_distrib`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

section Block

variable {α : Type*} [CommRing α] {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
  [DecidableEq m]

theorem adjugate_fromBlocks_zero₂₁_aux (A : Matrix n n α) (B : Matrix n m α) (D : Matrix m m α)
    (hA : IsLeftRegular A.det) (hD : IsLeftRegular D.det) :
    adjugate (fromBlocks A B 0 D) =
      fromBlocks (D.det • adjugate A) (-(adjugate A * B * adjugate D)) 0 (A.det • adjugate D) := by
  have hM : IsLeftRegular (fromBlocks A B 0 D).det := by
    rw [det_fromBlocks_zero₂₁]; exact hA.mul hD
  refine (isRegular_of_isLeftRegular_det hM).left ?_
  simp only
  rw [mul_adjugate, det_fromBlocks_zero₂₁, fromBlocks_multiply]
  simp only [Matrix.mul_smul, mul_adjugate, smul_smul, Matrix.mul_zero, add_zero, Matrix.zero_mul,
    zero_add, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
  rw [← fromBlocks_one, fromBlocks_smul]
  congr 1 <;> simp [mul_comm]

/-- **The adjugate of an upper block-triangular matrix.** -/
theorem adjugate_fromBlocks_zero₂₁ (A : Matrix n n α) (B : Matrix n m α) (D : Matrix m m α) :
    adjugate (fromBlocks A B 0 D) =
      fromBlocks (D.det • adjugate A) (-(adjugate A * B * adjugate D)) 0 (A.det • adjugate D) := by
  let f : Polynomial α →+* α := Polynomial.evalRingHom 0
  set A' : Matrix n n (Polynomial α) := (Polynomial.X : Polynomial α) • 1 + A.map Polynomial.C
    with hA'
  set D' : Matrix m m (Polynomial α) := (Polynomial.X : Polynomial α) • 1 + D.map Polynomial.C
    with hD'
  set B' : Matrix n m (Polynomial α) := B.map Polynomial.C with hB'
  have hAm : A'.map f = A := by
    ext i j; simp only [hA', f, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply]; split_ifs <;> simp
  have hDm : D'.map f = D := by
    ext i j; simp only [hD', f, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply]; split_ifs <;> simp
  have hBm : B'.map f = B := by ext i j; simp [hB', f]
  have hAr : IsRegular A'.det :=
    Polynomial.Monic.isRegular (Polynomial.leadingCoeff_det_X_one_add_C A)
  have hDr : IsRegular D'.det :=
    Polynomial.Monic.isRegular (Polynomial.leadingCoeff_det_X_one_add_C D)
  have key := adjugate_fromBlocks_zero₂₁_aux A' B' D' hAr.left hDr.left
  have h : (adjugate (fromBlocks A' B' 0 D')).map f = _ := congrArg (fun M => M.map f) key
  have hadj : ∀ {k : Type _} [Fintype k] [DecidableEq k] (M : Matrix k k (Polynomial α)),
      (adjugate M).map f = adjugate (M.map f) := fun M => by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [hadj, fromBlocks_map, fromBlocks_map, hAm, hDm, hBm,
    show (0 : Matrix m n (Polynomial α)).map f = 0 from Matrix.map_zero _ (map_zero f)] at h
  rw [h]
  have hadjA : A'.adjugate.map f = adjugate A := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hAm]
  have hadjD : D'.adjugate.map f = adjugate D := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hDm]
  have hdA : f A'.det = A.det := by
    rw [← hAm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdD : f D'.det = D.det := by
    rw [← hDm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  congr 1
  · ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hdD,
      ← hadjA]
  · rw [Matrix.map_neg _ (map_neg f), Matrix.map_mul, Matrix.map_mul, hadjA, hadjD, hBm]
  · ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hdA,
      ← hadjD]

end Block

section RankOne

variable {K : Type*} [Field K] {n : ℕ}

/-- **A singular matrix with a nonzero cofactor has a rank-one adjugate.** -/
theorem adjugate_rank_one (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hdet : A.det = 0)
    {a b : Fin (n + 1)} (hκ : adjugate A a b ≠ 0) (i j : Fin (n + 1)) :
    adjugate A a b * adjugate A i j = adjugate A i b * adjugate A a j := by
  have hker : ∀ c, A *ᵥ (fun r => adjugate A r c) = 0 := by
    intro c
    funext r
    have := congrFun (congrFun (mul_adjugate A) r) c
    rw [hdet, zero_smul] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  set z : Fin (n + 1) → K :=
    fun r => adjugate A a b * adjugate A r j - adjugate A a j * adjugate A r b with hz
  have hAz : A *ᵥ z = 0 := by
    have e : z = adjugate A a b • (fun r => adjugate A r j) -
        adjugate A a j • (fun r => adjugate A r b) := by
      funext r; simp [hz]
    rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hker, hker, smul_zero,
      smul_zero, sub_zero]
  have hza : z a = 0 := by simp only [hz]; ring
  set S := A.submatrix b.succAbove a.succAbove with hS
  have hSdet : S.det ≠ 0 := by
    intro h0
    apply hκ
    rw [adjugate_fin_succ_eq_det_submatrix, ← hS, h0, mul_zero]
  have hSz : S *ᵥ (z ∘ a.succAbove) = 0 := by
    funext r
    have h1 := congrFun hAz (b.succAbove r)
    simp only [mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
    rw [Fin.sum_univ_succAbove _ a, hza, mul_zero, zero_add] at h1
    simpa [hS] using h1
  have hz0 := Matrix.eq_zero_of_mulVec_eq_zero hSdet hSz
  have hzi : z i = 0 := by
    rcases Fin.eq_self_or_eq_succAbove a i with h | ⟨r, rfl⟩
    · rw [h]; exact hza
    · exact congrFun hz0 r
  simp only [hz] at hzi
  linear_combination hzi

end RankOne

end SkewRibbonPeriod
