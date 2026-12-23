-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockKernel.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveUpperKernel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# The top block of a left kernel

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:gradient-product`).

Let `M` be an `(m+1) × m` matrix whose rows below the `c`th vanish on the first `c` columns, and
`w_i = (-1)^i det (M minus row i)` the signed maximal minors, so `w^T M = 0`
(`signedMinors_vecMul`).  The first `c + 1` entries of `w` lie in the left kernel of the
`(c+1) × c` top-left block `B` (`topBlock_vecMul`); when the minor of `B` without its first row is
nonzero, that kernel is one-dimensional, so the entries are proportional to the signed minors of
`B` (`kernel_proportional`, `signedMinors_topBlock`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K]

/-- The signed maximal minor of an `(n+1) × n` matrix with row `i` deleted. -/
def signedMinor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) K) (i : Fin (n + 1)) : K :=
  (-1 : K) ^ (i : ℕ) * (A.submatrix i.succAbove id).det

/-- **A left kernel vector of a `(c+1) × c` matrix with nonzero first-row-deleted minor is
proportional to the signed minors.** -/
theorem kernel_proportional {c : ℕ} (B : Matrix (Fin (c + 1)) (Fin c) K) (u : Fin (c + 1) → K)
    (hu : Matrix.vecMul u B = 0) (hb0 : signedMinor B 0 ≠ 0) (i : Fin (c + 1)) :
    signedMinor B 0 * u i = u 0 * signedMinor B i := by
  have hbB : Matrix.vecMul (signedMinor B) B = 0 := signedMinors_vecMul B
  have hdet : (B.submatrix Fin.succ id).det ≠ 0 := by
    simpa [signedMinor, Fin.succAbove_zero] using hb0
  set v : Fin (c + 1) → K := fun i => signedMinor B 0 * u i - u 0 * signedMinor B i with hv
  have hvB : Matrix.vecMul v B = 0 := by
    have : v = signedMinor B 0 • u - u 0 • signedMinor B := by
      funext i; simp [hv]
    rw [this, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hu, hbB]
    simp
  have hv0 : v 0 = 0 := by simp [hv]; ring
  have hvs : Matrix.vecMul (fun j : Fin c => v j.succ) (B.submatrix Fin.succ id) = 0 := by
    funext k
    have h := congrFun hvB k
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hv0, zero_mul, zero_add] at h
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using h
  have hz : (fun j : Fin c => v j.succ) = 0 := by
    have hU : IsUnit (B.submatrix Fin.succ id) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet)
    refine Matrix.vecMul_injective_iff_isUnit.2 hU ?_
    change Matrix.vecMul _ _ = Matrix.vecMul _ _
    rw [hvs]; simp
  have hvi : v i = 0 := by
    refine Fin.cases hv0 (fun j => ?_) i
    exact congrFun hz j
  simp only [hv] at hvi
  linear_combination hvi

/-- **The top entries of the signed minors of a block-triangular matrix.**  Rows of `M` below index
`c` vanish on the first `c` columns; then the first `c + 1` signed maximal minors of `M` are
proportional to the signed maximal minors of its top-left `(c+1) × c` block `B`, whenever `B` has
nonzero first-row-deleted minor. -/
theorem signedMinors_topBlock {m c : ℕ} (hc : c ≤ m) (M : Matrix (Fin (m + 1)) (Fin m) K)
    (hz : ∀ (i : Fin (m + 1)) (k : Fin m), c < (i : ℕ) → (k : ℕ) < c → M i k = 0)
    (hb0 : signedMinor
      (M.submatrix (Fin.castLE (by omega : c + 1 ≤ m + 1)) (Fin.castLE hc)) 0 ≠ 0)
    (i : Fin (c + 1)) :
    signedMinor (M.submatrix (Fin.castLE (by omega : c + 1 ≤ m + 1)) (Fin.castLE hc)) 0 *
        signedMinor M (Fin.castLE (by omega : c + 1 ≤ m + 1) i) =
      signedMinor M (Fin.castLE (by omega : c + 1 ≤ m + 1) 0) *
        signedMinor (M.submatrix (Fin.castLE (by omega : c + 1 ≤ m + 1)) (Fin.castLE hc)) i := by
  set r : Fin (c + 1) → Fin (m + 1) := Fin.castLE (by omega : c + 1 ≤ m + 1) with hr
  refine kernel_proportional (M.submatrix r (Fin.castLE hc)) (fun i => signedMinor M (r i)) ?_ hb0 i
  funext k
  have h : ∑ x : Fin (m + 1), signedMinor M x * M x (Fin.castLE hc k) = 0 := by
    have := congrFun (signedMinors_vecMul M) (Fin.castLE hc k)
    simpa [Matrix.vecMul, dotProduct, signedMinor] using this
  have hsub : ∑ x : Fin (m + 1), signedMinor M x * M x (Fin.castLE hc k) =
      ∑ x ∈ Finset.univ.image r, signedMinor M x * M x (Fin.castLE hc k) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have : c < (x : ℕ) := by
      by_contra hle
      exact hx (Finset.mem_image.2 ⟨⟨x, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [hr])⟩)
    rw [hz x (Fin.castLE hc k) this (by simp)]
    simp
  rw [hsub, Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective _ hab)] at h
  simpa [Matrix.vecMul, dotProduct] using h

end SkewRibbonPeriod
