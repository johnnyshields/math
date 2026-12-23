-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/DetDerivation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/DetDerivation.lean
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/DetDerivation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/DetDerivation.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations of determinants as marked-entry cofactor sums

Supplies the determinant derivation for `shields-2026-skew-ribbon-period.tex#eq:physical-cut-sum`
and `shields-2026-skew-ribbon-period.tex#eq:cut-creation` in the proof of
`shields-2026-skew-ribbon-period.tex#thm:cell-cut`
(`shields-2026-skew-ribbon-period.tex#app:cell-cut`).

For a derivation `D` and a square matrix `A`, `D (det A)` is the sum over entries `(i, j)` of
`D (A i j)` times the cofactor `cof A i j`, the determinant of `A` with column `j` replaced by the
`i`-th unit vector.  Applied to the weighted and Hall derivations this is the sum over marked
entries of a Jacobi--Trudi determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The cofactor of entry `(i, j)`: `A` with column `j` replaced by the unit vector at `i`. -/
def cof {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n S) (i j : n) : S :=
  (A.updateCol j (Pi.single i 1)).det

/-- Leibniz rule for a finite product. -/
theorem derivation_prod (D : Derivation R S S) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → S) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ k ∈ s.erase i, f k) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert
        (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- A derivation of a determinant is the sum of the determinants with one column differentiated. -/
theorem derivation_det_eq_sum_updateCol {n : Type*} [DecidableEq n] [Fintype n]
    (D : Derivation R S S) (A : Matrix n n S) :
    D A.det = ∑ j, (A.updateCol j (fun i => D (A i j))).det := by
  have hcol : ∀ j, (A.updateCol j (fun i => D (A i j))).det =
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : S) *
        ((∏ k ∈ Finset.univ.erase j, A (σ k) k) * D (A (σ j) j)) := by
    intro j
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    have hp : ∏ k, (A.updateCol j (fun i => D (A i j))) (σ k) k =
        D (A (σ j) j) * ∏ k ∈ Finset.univ.erase j, A (σ k) k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp
      · apply Finset.prod_congr rfl
        intro k hk
        simp [Finset.ne_of_mem_erase hk]
    rw [hp]; ring
  simp only [hcol]
  rw [Matrix.det_apply', map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_intCast, derivation_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_zero, add_zero, Finset.mul_sum]

/-- Determinant with one column replaced is the cofactor combination of that column. -/
theorem det_updateCol_eq_sum_cof {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n S)
    (j : n) (w : n → S) :
    (A.updateCol j w).det = ∑ i, w i * cof A i j := by
  have h := map_sum (Matrix.cramer A) (fun i => w i • (Pi.single i 1 : n → S)) Finset.univ
  have hw : (∑ i, w i • (Pi.single i 1 : n → S)) = w := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw] at h
  have := congrFun h j
  rw [Matrix.cramer_apply] at this
  rw [this, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  simp [cof, Matrix.cramer_apply]

/-- The derivative of a determinant is the sum, over entries, of the derivative of the entry
times its cofactor. -/
theorem derivation_det {n : Type*} [DecidableEq n] [Fintype n]
    (D : Derivation R S S) (A : Matrix n n S) :
    D A.det = ∑ i, ∑ j, D (A i j) * cof A i j := by
  rw [derivation_det_eq_sum_updateCol, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact det_updateCol_eq_sum_cof A j _

/-- A derivation of a determinant is also the sum of the determinants with one row
differentiated. -/
theorem derivation_det_eq_sum_updateRow {n : Type*} [DecidableEq n] [Fintype n]
    (D : Derivation R S S) (A : Matrix n n S) :
    D A.det = ∑ i, (A.updateRow i (fun j => D (A i j))).det := by
  rw [← Matrix.det_transpose, derivation_det_eq_sum_updateCol]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  rfl

/-- The cofactor is also the determinant with row `i` replaced by the unit vector at `j`. -/
theorem cof_eq_updateRow {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n S) (i j : n) :
    cof A i j = (A.updateRow i (Pi.single j 1)).det := by
  unfold cof
  have h1 := Matrix.cramer_apply A (Pi.single i 1) j
  have h2 : Matrix.cramer A (Pi.single i 1) = A.adjugate.mulVec (Pi.single i 1) :=
    Matrix.cramer_eq_adjugate_mulVec A _
  rw [← h1, h2]
  simp [Matrix.adjugate_apply]

/-- Determinant with one row replaced is the cofactor combination of that row. -/
theorem det_updateRow_eq_sum_cof {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n S)
    (i : n) (w : n → S) :
    (A.updateRow i w).det = ∑ j, w j * cof A i j := by
  have h := map_sum (Matrix.cramer A.transpose) (fun j => w j • (Pi.single j 1 : n → S)) Finset.univ
  have hw : (∑ j, w j • (Pi.single j 1 : n → S)) = w := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw] at h
  have := congrFun h i
  rw [Matrix.cramer_transpose_apply] at this
  rw [this, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, cof_eq_updateRow]
  simp [Matrix.cramer_transpose_apply]

end SkewRibbonRecognition.Comparison
