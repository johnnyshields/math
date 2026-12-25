/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/OperatorTurn.lean (cited tensor)
import SkewRestorationClock.Operators.ChiDet

/-!
# Rotation of the proper padded inverse

The proper selections interchange and reverse under a half-turn.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators PowerSeries
open scoped Matrix

/-- A profile and its half-turn have the same operator span. -/
theorem operator_span_rotate {n : ℕ} (P : Profile n) : Prof.span P.rotate = Prof.span P := by
  unfold Prof.span
  rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]
  simp

/-- Each selected column of the turned profile is the reversed selected row. -/
theorem proper_col_rotate {n : ℕ} (P : Profile n) (i : Fin n) :
    Fin.cast (congrArg (· + 1) (operator_span_rotate P)) (Prof.properCol P.rotate i) =
      (Prof.properRow P i.rev).rev := by
  apply Fin.ext
  simp only [Fin.val_cast, Prof.properCol, Prof.colIdx, Prof.properRow, Prof.rowIdx,
    Fin.val_rev, Profile.zeta_rotate, Fin.rev_castSucc]
  have hxi := P.xi_pos i.rev.succ
  have hmax := P.xi_strictAnti.antitone (Fin.zero_le i.rev.succ)
  simp only [Prof.span]
  omega

/-- Each selected row of the turned profile is the reversed selected column. -/
theorem proper_row_rotate {n : ℕ} (P : Profile n) (i : Fin n) :
    Fin.cast (congrArg (· + 1) (operator_span_rotate P)) (Prof.properRow P.rotate i) =
      (Prof.properCol P i.rev).rev := by
  apply Fin.ext
  simp only [Fin.val_cast, Prof.properCol, Prof.colIdx, Prof.properRow, Prof.rowIdx,
    Fin.val_rev, Profile.xi_rotate, Fin.rev_succ]
  have hz := P.zeta_nonneg i.rev.castSucc
  have hx := P.xi_pos i.rev.castSucc
  have hr := P.xi_sub_zeta i.rev.castSucc
  have hmax := P.xi_strictAnti.antitone (Fin.zero_le i.rev.castSucc)
  simp only [Prof.span]
  omega

/-- Uniqueness after transporting the two selections across equal board sizes. -/
private theorem padded_inverse_transport_unique {m m' : ℕ} (h : m' = m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField)
    (C I : Finset (Fin (m + 1))) (C' I' : Finset (Fin (m' + 1)))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m' jtSeries) L' C' I')
    (hC : ∀ k : Fin (m' + 1), k ∈ C' ↔ Fin.cast (congrArg (· + 1) h) k ∈ C)
    (hI : ∀ k : Fin (m' + 1), k ∈ I' ↔ Fin.cast (congrArg (· + 1) h) k ∈ I) :
    h ▸ L' = L := by
  subst m'
  have hc : C' = C := Finset.ext fun k => by simpa using hC k
  have hi : I' = I := Finset.ext fun k => by simpa using hI k
  subst C'
  subst I'
  exact hL'.unique hL

/-- The proper padded inverse of a rotated profile is the antidiagonal
transpose of the original proper padded inverse. -/
theorem proper_padded_inverse_rotate {n : ℕ} (P : Profile n) :
    (operator_span_rotate P) ▸ Prof.properPaddedInverse P.rotate =
      antiT (Prof.properPaddedInverse P) := by
  have hA := (Prof.isPaddedInverse_properPaddedInverse P).antiT
  rw [antiT_mulMat] at hA
  apply padded_inverse_transport_unique (operator_span_rotate P)
    (antiT (Prof.properPaddedInverse P)) (Prof.properPaddedInverse P.rotate) _ _ _ _
    hA (Prof.isPaddedInverse_properPaddedInverse P.rotate)
  · intro k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.rev, ?_⟩
      simpa using congrArg Fin.rev (proper_col_rotate P i).symm
    · rintro ⟨i, hi⟩
      refine ⟨i.rev, ?_⟩
      apply Fin.cast_injective (congrArg (· + 1) (operator_span_rotate P))
      rw [proper_col_rotate, Fin.rev_rev]
      simpa using congrArg Fin.rev hi
  · intro k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.rev, ?_⟩
      simpa using congrArg Fin.rev (proper_row_rotate P i).symm
    · rintro ⟨i, hi⟩
      refine ⟨i.rev, ?_⟩
      apply Fin.cast_injective (congrArg (· + 1) (operator_span_rotate P))
      rw [proper_row_rotate, Fin.rev_rev]
      simpa using congrArg Fin.rev hi

end SkewRestorationTensor
