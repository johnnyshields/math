/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EmbeddedInverse

/-!
# Entries of the embedded negative inverse

The embedded negative inverse of a board has entry \(-B_{c,r}\) at the retained output and input
flags, and zero at every other output or input.
-/

namespace SkewRestorationBash

open scoped Matrix

variable {ι I C K : Type*} [DecidableEq ι] [Fintype ι] [Fintype I] [Fintype C] [CommRing K]

theorem embeddedNegativeInverse_apply_flags (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K)
    (c : C) (r : I) : embeddedNegativeInverse rows cols B (cols c) (rows r) = -B c r := by
  classical
  change (-(((1 : Matrix ι ι K).submatrix cols id)ᵀ * B * (1 : Matrix ι ι K).submatrix rows id))
    (cols c) (rows r) = _
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply, cols.injective.eq_iff, rows.injective.eq_iff]
  simp [Finset.sum_ite_eq]

theorem embeddedNegativeInverse_apply_of_notMem_cols (rows : I ↪ ι) (cols : C ↪ ι)
    (B : Matrix C I K) {x : ι} (hx : x ∉ Set.range cols) (y : ι) :
    embeddedNegativeInverse rows cols B x y = 0 := by
  classical
  change (-(((1 : Matrix ι ι K).submatrix cols id)ᵀ * B * (1 : Matrix ι ι K).submatrix rows id))
    x y = 0
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply]
  have : ∀ a : C, ¬ cols a = x := fun a h => hx ⟨a, h⟩
  simp [this]

theorem embeddedNegativeInverse_apply_of_notMem_rows (rows : I ↪ ι) (cols : C ↪ ι)
    (B : Matrix C I K) (x : ι) {y : ι} (hy : y ∉ Set.range rows) :
    embeddedNegativeInverse rows cols B x y = 0 := by
  classical
  change (-(((1 : Matrix ι ι K).submatrix cols id)ᵀ * B * (1 : Matrix ι ι K).submatrix rows id))
    x y = 0
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply]
  have : ∀ b : I, ¬ rows b = y := fun b h => hy ⟨b, h⟩
  simp [this]

end SkewRestorationBash
