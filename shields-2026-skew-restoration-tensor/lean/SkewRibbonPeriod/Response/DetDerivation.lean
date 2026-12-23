-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/DetDerivation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/DetDerivation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/DetDerivation.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Derivations of a determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`), the entry-occurrence differentiation behind `lem:shifted-gradient`.

For a derivation `D` the derivative of `det M` is the sum, over the columns (or over the rows), of
the determinants obtained by replacing that column (row) with its image under `D`; and a sum of
row replacements equals the sum of the matching column replacements.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix Finset

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [DecidableEq ι]

/-- The Leibniz rule for a finite product. -/
theorem derivation_prod (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hi),
          Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring

variable [Fintype ι]

theorem prod_replace (f : ι → A) (i : ι) (b : A) :
    ∏ j, (if j = i then b else f j) = b * ∏ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- Column expansion of the derivative of a determinant. -/
theorem derivation_det_col (D : Derivation R A A) (M : Matrix ι ι A) :
    D M.det = ∑ c, (M.updateCol c fun r => D (M r c)).det := by
  rw [Matrix.det_apply, map_sum]
  simp_rw [Matrix.det_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∏ j, (M.updateCol c fun r => D (M r c)) (σ j) j
      = D (M (σ c) c) * ∏ j ∈ Finset.univ.erase c, M (σ j) j := by
    rw [← prod_replace (fun j => M (σ j) j) c (D (M (σ c) c))]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = c
    · subst hj; simp
    · simp [hj]
  rw [Units.smul_def, h, mul_comm]


/-- Row expansion of the derivative of a determinant. -/
theorem derivation_det_row (D : Derivation R A A) (M : Matrix ι ι A) :
    D M.det = ∑ r, (M.updateRow r fun c => D (M r c)).det := by
  rw [← Matrix.det_transpose, derivation_det_col]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  rfl

theorem det_updateCol_expand (M : Matrix ι ι A) (c : ι) (v : ι → A) :
    (M.updateCol c v).det
      = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ j, (if j = c then v (σ j) else M (σ j) j) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.updateCol_apply]

theorem det_updateRow_expand (M : Matrix ι ι A) (r : ι) (w : ι → A) :
    (M.updateRow r w).det
      = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ j, (if j = r then w (σ j) else M j (σ j)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, Matrix.updateRow_apply]

/-- A sum of row replacements equals the sum of the matching column replacements. -/
theorem sum_updateRow_eq_sum_updateCol (M : Matrix ι ι A) (F : ι → ι → A) :
    ∑ r, (M.updateRow r (F r)).det = ∑ c, (M.updateCol c fun r => F r c).det := by
  simp_rw [det_updateRow_expand, det_updateCol_expand]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ (fun σ => ?_)).symm
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = c
  · subst h; simp
  · simp [h, σ.injective.eq_iff]

end SkewRibbonPeriod.Response
