/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Coframe.Defs
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A square cut splits a Toeplitz board determinant

For a Toeplitz matrix `(h_{r i - c j})` with `h_k = 0` for `k < 0`, a *square cut before `a`*
(`r i < a ↔ c i < a` for every index `i`) makes the matrix block triangular, so its determinant is
the product of the determinants of the blocks below and above the cut.  This is the step that
factors the proper determinant of a diagram over its grid cuts into window determinants
(`a27geometry:combined-det`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (letterOf)

/-- The determinant of a Toeplitz board with a square cut factors over the cut. -/
theorem det_toeplitz_cut {K : Type*} [CommRing K] (h : ℕ → K) {m : ℕ} (r c : Fin m → ℕ) (a : ℕ)
    (hcut : ∀ i, r i < a ↔ c i < a) :
    (Matrix.of fun i j : Fin m => letterOf h ((r i : ℤ) - (c j : ℤ))).det =
      (Matrix.toSquareBlockProp (Matrix.of fun i j : Fin m => letterOf h ((r i : ℤ) - (c j : ℤ)))
          (fun i => ¬ r i < a)).det *
        (Matrix.toSquareBlockProp (Matrix.of fun i j : Fin m => letterOf h ((r i : ℤ) - (c j : ℤ)))
          (fun i => ¬ ¬ r i < a)).det := by
  apply Matrix.twoBlockTriangular_det
  intro i hi j hj
  simp only [not_not] at hi
  have h1 : a ≤ r j := not_lt.mp hj
  have h2 : a ≤ c j := not_lt.mp (fun hc => absurd ((hcut j).mpr hc) (not_lt.mpr h1))
  simp only [Matrix.of_apply, letterOf]
  rw [if_pos (by have := hi; omega)]


section Blocks

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- The determinant of the square block of `M` on the indices satisfying `P`. -/
noncomputable def blockDet (M : Matrix ι ι K) (P : ι → Prop) [DecidablePred P] : K :=
  (Matrix.toSquareBlockProp M P).det

/-- Nested blocks: the block of a block is the block on the intersection. -/
theorem det_block_block (M : Matrix ι ι K) (q u : ι → Prop) [DecidablePred q] [DecidablePred u] :
    (Matrix.toSquareBlockProp (Matrix.toSquareBlockProp M q) (fun x => u x.1)).det =
      blockDet M (fun i => q i ∧ u i) := by
  unfold blockDet
  have : Matrix.toSquareBlockProp (Matrix.toSquareBlockProp M q) (fun x => u x.1) =
      (Matrix.toSquareBlockProp M (fun i => q i ∧ u i)).submatrix
        (Equiv.subtypeSubtypeEquivSubtypeInter q u) (Equiv.subtypeSubtypeEquivSubtypeInter q u) :=
    rfl
  rw [this]
  exact Matrix.det_submatrix_equiv_self _ _

/-- A block-triangular split of a square block. -/
theorem blockDet_split (M : Matrix ι ι K) (q u : ι → Prop) [DecidablePred q] [DecidablePred u]
    (h : ∀ i j, q i → q j → ¬ u i → u j → M i j = 0) :
    blockDet M q = blockDet M (fun i => q i ∧ u i) * blockDet M (fun i => q i ∧ ¬ u i) := by
  have h1 := Matrix.twoBlockTriangular_det (Matrix.toSquareBlockProp M q) (fun x => u x.1)
    (fun x hx y hy => h x.1 y.1 x.2 y.2 hx hy)
  unfold blockDet
  rw [h1]
  have a := det_block_block M q u
  have b := det_block_block M q (fun i => ¬ u i)
  unfold blockDet at a b
  rw [a, b]

end Blocks


section Cuts

open scoped Classical

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

theorem blockDet_congr (M : Matrix ι ι K) {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ Q i) :
    blockDet M P = blockDet M Q := by
  have hPQ : P = Q := funext fun i => propext (h i)
  subst hPQ
  congr

/-- The determinant of a Toeplitz board over a nested sequence of square cuts is the product of the
determinants of its windows. -/
theorem blockDet_toeplitz_windows (h : ℕ → K) (r c : ι → ℕ) (a : ℕ → ℕ) (ha : Monotone a)
    (hcut : ∀ t i, r i < a t ↔ c i < a t) (N : ℕ) :
    blockDet (Matrix.of fun i j : ι => letterOf h ((r i : ℤ) - (c j : ℤ)))
        (fun i => a 0 ≤ r i ∧ r i < a N) =
      ∏ t ∈ Finset.range N, blockDet (Matrix.of fun i j : ι => letterOf h ((r i : ℤ) - (c j : ℤ)))
        (fun i => a t ≤ r i ∧ r i < a (t + 1)) := by
  induction N with
  | zero =>
    rw [Finset.prod_range_zero]
    unfold blockDet
    have : IsEmpty {i : ι // a 0 ≤ r i ∧ r i < a 0} := ⟨fun x => by have := x.2; omega⟩
    exact Matrix.det_isEmpty
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    set M : Matrix ι ι K := Matrix.of fun i j : ι => letterOf h ((r i : ℤ) - (c j : ℤ)) with hM
    have hsplit := blockDet_split M (fun i => a 0 ≤ r i ∧ r i < a (N + 1)) (fun i => a N ≤ r i)
      (fun i j hi hj hni huj => by
        have h2 : a N ≤ c j := by
          by_contra hlt
          push Not at hlt
          have := (hcut N j).mpr hlt
          omega
        simp only [hM, Matrix.of_apply, letterOf]
        rw [ite_eq_left (by omega)])
    have e1 : blockDet M (fun i => (a 0 ≤ r i ∧ r i < a (N + 1)) ∧ ¬ a N ≤ r i) =
        blockDet M (fun i => a 0 ≤ r i ∧ r i < a N) := by
      apply blockDet_congr
      intro i
      have := ha (show N ≤ N + 1 by omega)
      omega
    have e2 : blockDet M (fun i => (a 0 ≤ r i ∧ r i < a (N + 1)) ∧ a N ≤ r i) =
        blockDet M (fun i => a N ≤ r i ∧ r i < a (N + 1)) := by
      apply blockDet_congr
      intro i
      have := ha (show 0 ≤ N by omega)
      omega
    rw [hsplit, e1, e2, mul_comm]

end Cuts

end SkewRestorationBash

