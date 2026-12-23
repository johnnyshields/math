/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap
import SkewRestorationBash.EmbeddedInverse
import SkewRestorationBash.Exit.StraightHeadPhysicalLogDeriv

/-!
# The determinant of a gap board and its logarithmic derivative

A gap board has separate row and column flag sets.  Ordering both sets reindexes its raw square
by `Fin m`, and the board determinant is the determinant of that square.  The trace of the
embedded negative inverse against any matrix `T` is minus the trace of the inverse against
`T` restricted to the board, so the board determinant satisfies
`∂_{h_t} det A_B = - det A_B · tr (P_B T_t)` (`a27central:identities`).
-/

open scoped Matrix

namespace SkewRestorationBash

section Embedded

variable {ι I C K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype C] [CommRing K]

private theorem sel_mul (e : I ↪ ι) (A : Matrix ι ι K) :
    ((1 : Matrix ι ι K).submatrix e id) * A = A.submatrix e id := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [Matrix.one_apply]
  · intro k _ hk
    simp [Matrix.one_apply, Ne.symm hk]
  · simp

private theorem mul_sel_transpose {J : Type*} (A : Matrix J ι K) (e : C ↪ ι) :
    A * ((1 : Matrix ι ι K).submatrix e id).transpose = A.submatrix id e := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [Matrix.one_apply]
  · intro k _ hk
    simp [Matrix.one_apply, Ne.symm hk]
  · simp

/-- The trace of the embedded negative inverse against any matrix. -/
theorem trace_embeddedNegativeInverse_mul [DecidableEq C] (rows : I ↪ ι) (cols : C ↪ ι)
    (B : Matrix C I K) (T : Matrix ι ι K) :
    Matrix.trace (embeddedNegativeInverse rows cols B * T) =
      -Matrix.trace (B * T.submatrix rows cols) := by
  have h : embeddedNegativeInverse rows cols B =
      -(((1 : Matrix ι ι K).submatrix cols id).transpose * B *
        ((1 : Matrix ι ι K).submatrix rows id)) := rfl
  rw [h, Matrix.neg_mul, Matrix.trace_neg]
  congr 1
  calc
    Matrix.trace (((1 : Matrix ι ι K).submatrix cols id).transpose * B *
        ((1 : Matrix ι ι K).submatrix rows id) * T)
        = Matrix.trace (((1 : Matrix ι ι K).submatrix cols id).transpose *
          (B * (((1 : Matrix ι ι K).submatrix rows id) * T))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((B * (((1 : Matrix ι ι K).submatrix rows id) * T)) *
          ((1 : Matrix ι ι K).submatrix cols id).transpose) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (B * T.submatrix rows cols) := by
      rw [Matrix.mul_assoc, sel_mul rows T, mul_sel_transpose (T.submatrix rows id) cols]
      simp [Matrix.submatrix_submatrix]

end Embedded


section Board

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {H : Matrix ι ι K}

/-- The raw square of a gap board, with rows and columns the actual flag sets. -/
def OrdinaryGapBoard.square (B : OrdinaryGapBoard H) : Matrix B.rows B.cols K :=
  H.submatrix (Function.Embedding.subtype _) (Function.Embedding.subtype _)

theorem OrdinaryGapBoard.square_mul_inverse (B : OrdinaryGapBoard H) :
    B.square * B.inverse = 1 := B.raw_mul_inverse

theorem OrdinaryGapBoard.inverse_mul_square (B : OrdinaryGapBoard H) :
    B.inverse * B.square = 1 := B.inverse_mul_raw

/-- The two flag lists of a gap board have the same length. -/
theorem OrdinaryGapBoard.card_rows_eq_card_cols (B : OrdinaryGapBoard H) :
    B.rows.card = B.cols.card := by
  have h1 : B.rows.card ≤ B.cols.card := by
    have h := Matrix.rank_mul_le_left B.square B.inverse
    rw [B.square_mul_inverse, Matrix.rank_one] at h
    have h2 := Matrix.rank_le_card_width B.square
    simp only [Fintype.card_coe] at h h2
    omega
  have h2 : B.cols.card ≤ B.rows.card := by
    have h := Matrix.rank_mul_le_left B.inverse B.square
    rw [B.inverse_mul_square, Matrix.rank_one] at h
    have h2 := Matrix.rank_le_card_width B.inverse
    simp only [Fintype.card_coe] at h h2
    omega
  omega

end Board


section PhysicalBoard

open SkewCoframeRigidity.Coframe (CohField)

variable {n : ℕ}

/-- The common length of the two flag lists of a physical gap board. -/
abbrev OrdinaryGapBoard.rank (B : OrdinaryGapBoard (physicalRawMatrix n)) : ℕ := B.rows.card

/-- The row flags in increasing order. -/
noncomputable def OrdinaryGapBoard.rowIso (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    Fin B.rank ≃o B.rows := B.rows.orderIsoOfFin rfl

/-- The column flags in increasing order. -/
noncomputable def OrdinaryGapBoard.colIso (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    Fin B.rank ≃o B.cols := B.cols.orderIsoOfFin B.card_rows_eq_card_cols.symm

/-- The board square reindexed by `Fin m` through the sorted flag lists. -/
noncomputable def OrdinaryGapBoard.sortedSquare (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    Matrix (Fin B.rank) (Fin B.rank) CohField := B.square.submatrix B.rowIso B.colIso

/-- The determinant of a physical gap board. -/
noncomputable def OrdinaryGapBoard.det (B : OrdinaryGapBoard (physicalRawMatrix n)) : CohField :=
  B.sortedSquare.det

/-- The sorted row and column flag embeddings into the ambient interval. -/
noncomputable def OrdinaryGapBoard.rowEmb (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    Fin B.rank ↪ Fin n :=
  B.rowIso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

noncomputable def OrdinaryGapBoard.colEmb (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    Fin B.rank ↪ Fin n :=
  B.colIso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem OrdinaryGapBoard.sortedSquare_eq (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    B.sortedSquare = (physicalRawMatrix n).submatrix B.rowEmb B.colEmb := rfl

/-- The sorted inverse. -/
noncomputable def OrdinaryGapBoard.sortedInverse (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    Matrix (Fin B.rank) (Fin B.rank) CohField := B.inverse.submatrix B.colIso B.rowIso

theorem OrdinaryGapBoard.sortedSquare_mul_sortedInverse
    (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    B.sortedSquare * B.sortedInverse = 1 := by
  unfold OrdinaryGapBoard.sortedSquare OrdinaryGapBoard.sortedInverse
  change B.square.submatrix B.rowIso B.colIso.toEquiv * B.inverse.submatrix B.colIso.toEquiv B.rowIso = 1
  rw [Matrix.submatrix_mul_equiv B.square B.inverse B.rowIso B.colIso.toEquiv B.rowIso,
    B.square_mul_inverse]
  exact Matrix.submatrix_one_equiv B.rowIso.toEquiv

theorem OrdinaryGapBoard.sortedInverse_mul_sortedSquare
    (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    B.sortedInverse * B.sortedSquare = 1 := by
  unfold OrdinaryGapBoard.sortedSquare OrdinaryGapBoard.sortedInverse
  change B.inverse.submatrix B.colIso B.rowIso.toEquiv * B.square.submatrix B.rowIso.toEquiv B.colIso = 1
  rw [Matrix.submatrix_mul_equiv B.inverse B.square B.colIso B.rowIso.toEquiv B.colIso,
    B.inverse_mul_square]
  exact Matrix.submatrix_one_equiv B.colIso.toEquiv

theorem OrdinaryGapBoard.isUnit_det (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    IsUnit B.det :=
  Matrix.isUnit_det_of_right_inverse B.sortedSquare_mul_sortedInverse


/-- The trace of the negative inverse against a matrix is minus the trace of the sorted inverse
against the sorted restriction. -/
theorem OrdinaryGapBoard.trace_physicalInverse_mul (B : OrdinaryGapBoard (physicalRawMatrix n))
    (T : Matrix (Fin n) (Fin n) CohField) :
    Matrix.trace (B.physicalInverse * T) =
      -Matrix.trace (B.sortedInverse * T.submatrix B.rowEmb B.colEmb) := by
  have h : B.physicalInverse = embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) B.inverse := rfl
  rw [h, trace_embeddedNegativeInverse_mul]
  congr 1
  have e : B.sortedInverse * T.submatrix B.rowEmb B.colEmb =
      (B.inverse * T.submatrix (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols))).submatrix B.colIso B.colIso := by
    unfold OrdinaryGapBoard.sortedInverse
    change B.inverse.submatrix B.colIso B.rowIso.toEquiv *
      (T.submatrix (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols))).submatrix B.rowIso.toEquiv B.colIso = _
    rw [Matrix.submatrix_mul_equiv]
  rw [e]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp B.colIso.toEquiv (fun i => (B.inverse * T.submatrix
    (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols))) i i)).symm

/-- The logarithmic derivative of a physical gap board determinant in a positive raw:
`∂_{h_t} det A_B = - det A_B · tr (P_B · T_t)`. -/
theorem OrdinaryGapBoard.det_logderiv (B : OrdinaryGapBoard (physicalRawMatrix n)) {t : ℕ}
    (ht : 0 < t) :
    rawLetterDerivation t B.det =
      -(B.det * Matrix.trace (B.physicalInverse * physicalShift n t)) := by
  have hu : IsUnit ((physicalRawMatrix n).submatrix B.rowEmb B.colEmb).det := B.isUnit_det
  have h := physical_board_det_logderiv ht B.rowEmb B.colEmb hu
  have hinv : ((physicalRawMatrix n).submatrix B.rowEmb B.colEmb)⁻¹ = B.sortedInverse :=
    Matrix.inv_eq_left_inv B.sortedInverse_mul_sortedSquare
  rw [hinv] at h
  rw [B.trace_physicalInverse_mul, mul_neg, neg_neg]
  exact h

end PhysicalBoard

end SkewRestorationBash

