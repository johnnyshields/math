/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoarseSquare.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import Mathlib.LinearAlgebra.Matrix.ToLin
import SkewRestorationClock.Grid.Gridded

/-!
# The coarse Jacobi--Trudi square

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof, `eq:coarse-square`): "Thus set `d_{a+j} = 0` off `Y_c` and solve
`∑_{y ∈ Y_c} c_{j-y} d_{a+y} = -∑_{i<a} c_{a+j-i} d_i` for `j ∈ X_c`.  The matrix in
`eq:coarse-square` is the full coarse Jacobi--Trudi square.  Its determinant is nonzero by
independence of the `c_j`."

For the coarse letters `c` (a series with `c_0 = 1`) and the flags `Y_c`, `X_c` of a coarse child
(finite sets of block offsets), `coarseSquare c Yc Xc` is the matrix `(c_{j-y})` with rows
`j ∈ X_c` and columns `y ∈ Y_c`.  `CoarseNonsingular` says that it has trivial kernel, which is
the nonvanishing of its determinant when `|Y_c| = |X_c|`.

`exists_coarse_extension`: given the coarse values `d_i` for `i < a`, and equal flag cardinalities
with a nonsingular square, there is a series `d` agreeing with the given values below `a`, zero at
`a + j` for the offsets `j` off `Y_c`, and with `[z^{a+j}] c d = 0` for `j ∈ X_c`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open PowerSeries Finset

variable {K : Type*} [Field K]

/-- The coarse Jacobi--Trudi square: entry `(j, y)` is `c_{j-y}`, zero for `y > j`. -/
noncomputable def coarseSquare (c : K⟦X⟧) (Yc Xc : Finset ℕ) : Matrix Xc Yc K :=
  Matrix.of fun j y => if (y : ℕ) ≤ j then coeff ((j : ℕ) - y) c else 0

/-- The coarse square has trivial kernel (nonzero determinant when it is square). -/
def CoarseNonsingular (c : K⟦X⟧) (Yc Xc : Finset ℕ) : Prop :=
  Function.Injective (coarseSquare c Yc Xc).mulVec

/-- With equal flag cardinalities a nonsingular coarse square solves every right side. -/
theorem CoarseNonsingular.surjective {c : K⟦X⟧} {Yc Xc : Finset ℕ} (hcard : Yc.card = Xc.card)
    (h : CoarseNonsingular c Yc Xc) : Function.Surjective (coarseSquare c Yc Xc).mulVec := by
  have hl : Function.Injective (Matrix.mulVecLin (coarseSquare c Yc Xc)) := h
  have hfin : Module.finrank K (Yc → K) = Module.finrank K (Xc → K) := by
    simp [Module.finrank_fintype_fun_eq_card, hcard]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hl

/-- **The extension step of `lem:extension` (`eq:coarse-square`).**  Given the coarse values
`d₀` below `a`, equal flag cardinalities and a nonsingular coarse square, there is a series `d`
agreeing with `d₀` below `a`, vanishing at `a + j` for every `j` off `Y_c`, and with
`[z^{a+j}] c d = 0` for `j ∈ X_c`. -/
theorem exists_coarse_extension {c : K⟦X⟧} {Yc Xc : Finset ℕ}
    (hcard : Yc.card = Xc.card) (hns : CoarseNonsingular c Yc Xc)
    (a : ℕ) (d₀ : K⟦X⟧) :
    ∃ d : K⟦X⟧, AgreeBelow a d d₀ ∧ (∀ j, j ∉ Yc → coeff (a + j) d = 0) ∧
      ∀ j ∈ Xc, coeff (a + j) (c * d) = 0 := by
  classical
  set P : K⟦X⟧ := PowerSeries.mk fun i => if i < a then coeff i d₀ else 0 with hP
  obtain ⟨z, hz⟩ := hns.surjective hcard (fun j => -coeff (a + (j : ℕ)) (c * P))
  set Q : K⟦X⟧ := ∑ y : Yc, PowerSeries.C (z y) * X ^ (a + (y : ℕ)) with hQ
  have hQcoeff : ∀ n, coeff n Q = ∑ y : Yc, if n = a + (y : ℕ) then z y else 0 := by
    intro n
    rw [hQ, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  have hcQ : ∀ j : ℕ, coeff (a + j) (c * Q) = ∑ y : Yc, if (y : ℕ) ≤ j then
      z y * coeff (j - y) c else 0 := by
    intro j
    rw [hQ, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show c * (PowerSeries.C (z y) * X ^ (a + (y : ℕ))) =
      PowerSeries.C (z y) * (c * X ^ (a + (y : ℕ))) by ring, coeff_C_mul,
      coeff_mul_X_pow']
    by_cases hy : (y : ℕ) ≤ j
    · simp [hy, show a + (y : ℕ) ≤ a + j by omega, show a + j - (a + (y : ℕ)) = j - y by omega]
    · simp [hy, show ¬ a + (y : ℕ) ≤ a + j by omega]
  refine ⟨P + Q, ?_, ?_, ?_⟩
  · intro k hk
    have hQk : coeff k Q = 0 := by
      rw [hQcoeff]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : k ≠ a + (y : ℕ) := by omega
      simp [this]
    simp [hQk, hP, hk]
  · intro j hjY
    have hQk : coeff (a + j) Q = 0 := by
      rw [hQcoeff]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : j ≠ (y : ℕ) := fun h => hjY (h ▸ y.2)
      simp [this]
    simp [hQk, hP]
  · intro j hj
    have h1 := congrFun hz ⟨j, hj⟩
    simp only [Matrix.mulVec, dotProduct, coarseSquare, Matrix.of_apply] at h1
    rw [mul_add, map_add, hcQ]
    have h2 : (∑ y : Yc, if (y : ℕ) ≤ j then z y * coeff (j - y) c else 0) =
        ∑ y : Yc, (if (y : ℕ) ≤ j then coeff (j - y) c else 0) * z y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [h2]
    linear_combination h1

end SkewRestorationClock.Grid
