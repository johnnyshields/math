/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: proofs of `padded_rows_ne_zero`, `padded_cols_ne_zero`, `padded_raw_restrict`,
-- `padded_matrix_laws` and `padded_whole_raw_eq` in `OrdinaryBalancedProjection.lean`, where they
-- are private.
import SkewRestorationBash.OrdinaryBalancedProjection
import SkewRestorationBash.OrdinaryBalancedTurn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWCut

/-!
# The padded whole cap restricts to the unpadded embedded inverse

The negative inverse of the padded whole cap agrees, on the old indices, with the embedded
negative inverse of the whole proper matrix; so does its half-turn with the rotated profile's.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {n r : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

theorem asym_padded_raw_restrict (i j : Fin (n + 1)) :
    physicalRawMatrix (n + 1 + 1) i.castSucc j.castSucc = physicalRawMatrix (n + 1) i j := by
  rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
  rfl

/-- The negative inverse of the padded whole cap is the embedded negative inverse on the padded
flags. -/
theorem padded_negativeInverse_eq (P : Profile r) (hP : P.xi 0 = Top) :
    (paddedWholeCoframeCap P hP).negativeInverse =
      embeddedNegativeInverse ((wholeProperRows P hP).trans Fin.castSuccEmb)
        ((wholeProperCols P hP).trans Fin.castSuccEmb) (wholeProperInverse P) := by
  have he : (physicalRawMatrix (n + 1 + 1)).submatrix
      ((wholeProperRows P hP).trans Fin.castSuccEmb) ((wholeProperCols P hP).trans Fin.castSuccEmb) =
      (physicalRawMatrix (n + 1)).submatrix (wholeProperRows P hP) (wholeProperCols P hP) := by
    apply Matrix.ext
    intro i j
    exact asym_padded_raw_restrict _ _
  exact (physical_coframe_cap_of_embeddings_preserves
    ((wholeProperRows P hP).trans Fin.castSuccEmb) ((wholeProperCols P hP).trans Fin.castSuccEmb)
    (wholeProperInverse P)
    (by
      rintro ⟨i, hi⟩
      apply whole_proper_rows_ne_zero P hP i
      exact Fin.ext (congrArg (fun k : Fin (n + 1 + 1) => k.val) hi))
    (by
      rintro ⟨i, hi⟩
      apply whole_proper_cols_ne_zero P hP i
      exact Fin.ext (congrArg (fun k : Fin (n + 1 + 1) => k.val) hi))
    (by rw [he]; exact (whole_proper_inverse_laws P hP).1)
    (by rw [he]; exact (whole_proper_inverse_laws P hP).2)).2.2

/-- Extending the flags by `castSucc` does not change the old entries. -/
theorem embeddedNegativeInverse_castSucc {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    [DecidableEq C] (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (B : Matrix C I CohField) (u v : Fin (n + 1)) :
    embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) B
        u.castSucc v.castSucc = embeddedNegativeInverse rows cols B u v := by
  change (-(((1 : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField).submatrix
      (cols.trans Fin.castSuccEmb) id).transpose * B *
      (1 : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField).submatrix
        (rows.trans Fin.castSuccEmb) id)) u.castSucc v.castSucc =
    (-(((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix cols id).transpose * B *
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix rows id)) u v
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Function.Embedding.trans_apply, Fin.castSuccEmb_apply, Matrix.one_apply,
    Fin.castSucc_inj]

/-- The embedded negative inverse of the rotated profile is the half-turn of the original, on
the old indices that stay below the top. -/
theorem wholeW_rotate_entry (P : Profile r) (hP : P.xi 0 = Top) (x y : Fin (n + 1))
    (hx : 1 ≤ x.val) (hy : 1 ≤ y.val) :
    embeddedNegativeInverse (wholeProperRows P.rotate ((profile_rotate_top P).trans hP))
        (wholeProperCols P.rotate ((profile_rotate_top P).trans hP))
        (wholeProperInverse P.rotate) x y =
      embeddedNegativeInverse (wholeProperRows P hP) (wholeProperCols P hP)
        (wholeProperInverse P) ⟨n + 1 - y.val, by omega⟩ ⟨n + 1 - x.val, by omega⟩ := by
  have h := congrFun (congrFun (balanced_padded_raw_reflection P hP) x.castSucc) y.castSucc
  rw [padded_negativeInverse_eq P hP, padded_negativeInverse_eq P.rotate _,
    embeddedNegativeInverse_castSucc] at h
  rw [← h]
  change embeddedNegativeInverse ((wholeProperRows P hP).trans Fin.castSuccEmb)
      ((wholeProperCols P hP).trans Fin.castSuccEmb) (wholeProperInverse P)
      (Fin.rev y.castSucc) (Fin.rev x.castSucc) = _
  have e1 : Fin.rev y.castSucc = (⟨n + 1 - y.val, by omega⟩ : Fin (n + 1)).castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.coe_castSucc]
    omega
  have e2 : Fin.rev x.castSucc = (⟨n + 1 - x.val, by omega⟩ : Fin (n + 1)).castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.coe_castSucc]
    omega
  rw [e1, e2, embeddedNegativeInverse_castSucc]

end SkewRestorationBash
