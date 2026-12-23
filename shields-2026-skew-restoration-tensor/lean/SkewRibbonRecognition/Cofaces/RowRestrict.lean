-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRestrict.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRestrict.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRestrict.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A row of the inverse supported on a sub-board is a row of the inverse of the sub-board

Formalizes the passage of `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`,
from the three full copies of the native block to the square baseline `B_s`, whose top copy keeps
only the mark rows and columns: if a row `w` of `T⁻¹` vanishes at the deleted rows, then it solves
the restricted system, so it is the corresponding row of the inverse of the restricted board, for
any relabelling of the kept rows and columns by `Fin N`.

* `row_restrict`: `(B⁻¹ *ᵥ b)(eC ρ) = ∑_{x kept} w x · b(eR x)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem row_restrict (T : Matrix ι ι K) (qR qC : ι → Prop) [DecidablePred qR] [DecidablePred qC] (eR : {x // qR x} ≃ Fin N)
    (eC : {x // qC x} ≃ Fin N) (B : Matrix (Fin N) (Fin N) K)
    (hB : ∀ i j, B (eR i) (eC j) = T i.val j.val) (hdet : IsUnit B.det) (w : ι → K)
    (hsupp : ∀ x, ¬ qR x → w x = 0) (ρ : {x // qC x})
    (hw : ∀ j : {x // qC x}, ∑ x, w x * T x j.val = if j = ρ then 1 else 0)
    (bvec : Fin N → K) :
    (B⁻¹ *ᵥ bvec) (eC ρ) = ∑ x : {x // qR x}, w x.val * bvec (eR x) := by
  classical
  set w' : Fin N → K := fun i => w (eR.symm i).val with hw'
  have h1 : w' ᵥ* B = Pi.single (eC ρ) 1 := by
    funext j'
    obtain ⟨j, rfl⟩ := eC.surjective j'
    have := hw j
    have hsum : ∑ x, w x * T x j.val = ∑ x : {x // qR x}, w x.val * T x.val j.val := by
      rw [← Fintype.sum_subtype_add_sum_subtype qR (fun x => w x * T x j.val)]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {x // ¬ qR x}))
        (fun x _ => by rw [hsupp x.val x.property, zero_mul]), add_zero]
    rw [hsum] at this
    simp only [Matrix.vecMul, dotProduct, hw']
    rw [show (∑ i : Fin N, w (eR.symm i).val * B i (eC j)) =
        ∑ x : {x // qR x}, w x.val * T x.val j.val from by
      rw [← Equiv.sum_comp eR]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.symm_apply_apply, hB]]
    rw [this, Pi.single_apply]
    simp [eC.injective.eq_iff]
  have h2 : w' = (Pi.single (eC ρ) 1 : Fin N → K) ᵥ* B⁻¹ := by
    rw [← h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  have h3 : (B⁻¹ *ᵥ bvec) (eC ρ) = ∑ i, w' i * bvec i := by
    rw [h2]; simp [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm]
  rw [h3, ← Equiv.sum_comp eR]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [hw']

end SkewRibbonRecognition
