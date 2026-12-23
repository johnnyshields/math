/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The corner of an inverse is a simple fraction in the one raw that occurs there

If one entry \(t=M_{r_0c_0}\) of an invertible matrix is the only entry outside a subfield \(K'\),
then \((M^{-1})_{c_0r_0}=(t-\alpha)^{-1}\) with \(\alpha\in K'\), provided the cofactor of that
entry is nonzero.  This is the top-cofactor form of the corner of the inverse of a block in which
one raw \(h_v\) occurs only at the corner.
-/

namespace SkewRestorationBash

namespace CornerInverse

open Matrix

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_mem {K' : Subfield L} (A : Matrix ι ι L) (h : ∀ i j, A i j ∈ K') : A.det ∈ K' := by
  let A' : Matrix ι ι K' := fun i j => ⟨A i j, h i j⟩
  have : A = (algebraMap K' L).mapMatrix A' := by
    ext i j; rfl
  rw [this, ← RingHom.map_det]
  exact (A'.det).property

/-- The inverse corner entry is a simple fraction in the raw at that corner. -/
theorem inverse_corner {K' : Subfield L} (M N : Matrix ι ι L) (h1 : M * N = 1) (r0 c0 : ι)
    (hK : ∀ i j, (i, j) ≠ (r0, c0) → M i j ∈ K')
    (hC : M.adjugate c0 r0 ≠ 0) :
    ∃ α ∈ K', N c0 r0 = (M r0 c0 - α)⁻¹ := by
  have hdet : M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hN : N = M⁻¹ := (Matrix.inv_eq_right_inv h1).symm
  -- the cofactors along row `r0` do not involve row `r0`
  have hadj' : ∀ j, M.adjugate j r0 ∈ K' := by
    intro j
    rw [Matrix.adjugate_apply]
    refine det_mem _ fun i k => ?_
    by_cases hi : i = r0
    · subst hi
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs
      · exact K'.one_mem
      · exact K'.zero_mem
    · rw [Matrix.updateRow_ne hi]
      exact hK i k (fun e => hi (congrArg Prod.fst e))
  have hadj : M.adjugate c0 r0 ∈ K' := hadj' c0
  -- Laplace expansion along row `r0`
  have hlap := Matrix.det_eq_sum_mul_adjugate_row M r0
  set e : L := ∑ j ∈ Finset.univ.erase c0, M r0 j * M.adjugate j r0 with he
  have heK : e ∈ K' := by
    refine K'.sum_mem fun j hj => K'.mul_mem (hK r0 j fun x => ?_) (hadj' j)
    exact (Finset.mem_erase.mp hj).1 (congrArg Prod.snd x)
  have hdecomp : M.det = M r0 c0 * M.adjugate c0 r0 + e := by
    rw [hlap, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  refine ⟨-(e / M.adjugate c0 r0), K'.neg_mem (K'.div_mem heK hadj), ?_⟩
  rw [hN, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', hdecomp, smul_eq_mul]
  field_simp
  rw [sub_neg_eq_add]


/-- The corner of the inverse of a square matrix whose rows and columns are indexed by different
types of equal size, transported along a bijection of the index types. -/
theorem inverse_corner_rect {κ : Type*} [Fintype κ] [DecidableEq κ] {K' : Subfield L}
    (e : κ ≃ ι) (M : Matrix ι κ L) (N : Matrix κ ι L) (h1 : M * N = 1) (r0 : ι) (c0 : κ)
    (hK : ∀ i j, (i, j) ≠ (r0, c0) → M i j ∈ K')
    (hC : (M.submatrix id e.symm).adjugate (e c0) r0 ≠ 0) :
    ∃ α ∈ K', N c0 r0 = (M r0 c0 - α)⁻¹ := by
  have h1' : M.submatrix id e.symm * N.submatrix e.symm id = 1 := by
    ext i i'
    have h := congrFun (congrFun h1 i) i'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at h ⊢
    rw [Equiv.sum_comp e.symm (fun j => M i j * N j i')]
    exact h
  obtain ⟨α, hα, h⟩ := inverse_corner (K' := K') (M.submatrix id e.symm) (N.submatrix e.symm id)
    h1' r0 (e c0) (fun i j hij => hK i (e.symm j) (fun x => by
      rw [Prod.mk.injEq] at x
      apply hij
      rw [Prod.mk.injEq]
      exact ⟨x.1, by rw [← e.apply_symm_apply j, x.2]⟩)) hC
  refine ⟨α, hα, ?_⟩
  simpa using h

end CornerInverse

end SkewRestorationBash
