/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Jacobi.lean (the cited common cut window of the coframe paper)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Derivation.Basic

/-!
# The derivative of a determinant

Formalizes the step of `shields-2026-skew-coframe-rigidity.tex`, `eq:inclusive-exchange`, that
differentiates a determinant in a letter: for a derivation `d`, `d (det M) = ∑_{k,a} adj(M)_{k,a}
d(M_{a,k})`, the derivative summing the cofactors over the entries it moves.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open Finset

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The Leibniz rule for a finite product. -/
theorem derivation_prod {ι : Type*} [DecidableEq ι] (d : Derivation R A A) (s : Finset ι)
    (f : ι → A) :
    d (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have key : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j) * d (f i) =
        f a * ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * d (f i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, key, smul_eq_mul, smul_eq_mul]
    ring

/-- The Jacobi formula `d (det M) = ∑_{k,a} adj(M)_{k,a} d(M_{a,k})`. -/
theorem derivation_det {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Derivation R A A)
    (M : Matrix ι ι A) :
    d M.det = ∑ k, ∑ a, M.adjugate k a * d (M a k) := by
  have h1 : ∀ σ : Equiv.Perm ι, d (∏ i, M (σ i) i) =
      ∑ k, (∏ j ∈ Finset.univ.erase k, M (σ j) j) * d (M (σ k) k) := fun σ =>
    derivation_prod d Finset.univ _
  have h2 : ∀ k, (M.updateCol k fun a => d (M a k)).det =
      ∑ a, M.adjugate k a * d (M a k) := by
    intro k
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  have h3 : ∀ k, (M.updateCol k fun a => d (M a k)).det =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : A) * ((∏ j ∈ Finset.univ.erase k,
        M (σ j) j) * d (M (σ k) k)) := by
    intro k
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (M.updateCol k fun a => d (M a k)) (σ i) i)
      (Finset.mem_univ k)]
    simp only [Matrix.updateCol_self]
    rw [mul_comm (d (M (σ k) k))]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [Matrix.det_apply', map_sum]
  have h4 : ∀ σ : Equiv.Perm ι, d (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, M (σ i) i) =
      ∑ k, ((Equiv.Perm.sign σ : ℤ) : A) * ((∏ j ∈ Finset.univ.erase k, M (σ j) j) *
        d (M (σ k) k)) := by
    intro σ
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul, h1,
      Finset.mul_sum]
  simp only [h4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h2, h3]

end SkewCoframeRigidity.Exchange
