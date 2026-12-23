/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Embedded inverses and coframes

The row and column embeddings in `handover:eq:P` retain their separate physical
coordinates, even when a row and a column have the same coordinate. The inverse
is the inverse of the restricted raw matrix, not of the square matrix obtained
by padding the flags with zeros.

This file proves the static identities in `a24cap:definitions` and
`a24cap:Q-identities`. A commuting matrix unit with the prescribed first column
abstracts the invertible Toeplitz multiplier. No derivative in the physical
raws is used.
-/

open scoped Matrix

namespace SkewRestorationBash

section Flags

variable {ι I C K : Type*} [DecidableEq ι] [CommRing K]

/-- The transpose of the coordinate inclusion for a retained flag list. -/
private def flagSelector (e : I ↪ ι) : Matrix I ι K :=
  (1 : Matrix ι ι K).submatrix e id

variable [Fintype ι]

private theorem flagSelector_mul {J : Type*} (e : I ↪ ι) (A : Matrix ι J K) :
    flagSelector e * A = A.submatrix e id := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [flagSelector, Matrix.one_apply]
  · intro k _ hk
    simp [flagSelector, Ne.symm hk]
  · simp

private theorem mul_flagSelector_transpose {J : Type*} (A : Matrix J ι K) (e : I ↪ ι) :
    A * (flagSelector (K := K) e).transpose = A.submatrix id e := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [flagSelector, Matrix.one_apply]
  · intro k _ hk
    simp [flagSelector, Ne.symm hk]
  · simp

private theorem flagSelector_mul_matrix_mul_transpose
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) :
    flagSelector rows * H * (flagSelector (K := K) cols).transpose = H.submatrix rows cols := by
  simp only [flagSelector_mul, mul_flagSelector_transpose, Matrix.submatrix_submatrix,
    Function.comp_id, Function.id_comp]

private theorem flagSelector_mulVec (e : I ↪ ι) (v : ι → K) :
    flagSelector (K := K) e *ᵥ v = v ∘ e := by
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e i)]
  · simp [flagSelector, Matrix.one_apply]
  · intro k _ hk
    simp [flagSelector, Ne.symm hk]
  · simp

variable [Fintype I] [Fintype C]

/-- The negative inverse on the physical flags, zero off the retained output columns and
input rows (`handover:eq:P`). The supplied `B` has column-to-row indices. -/
def embeddedNegativeInverse (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) :
    Matrix ι ι K :=
  -((flagSelector cols).transpose * B * flagSelector rows)

/-- The retained-row contraction of the negative embedded inverse is minus row selection. -/
private theorem flagSelector_mul_embedded_negative_inverse [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) :
    flagSelector rows * H * embeddedNegativeInverse rows cols B = -flagSelector rows := by
  simp only [embeddedNegativeInverse, Matrix.mul_neg]
  congr 1
  calc
    _ = (flagSelector rows * H * (flagSelector cols).transpose * B) * flagSelector rows := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [flagSelector_mul_matrix_mul_transpose, hAB, Matrix.one_mul]

/-- The full ambient contraction `P * H * P = -P` retains the actual embedded inverse. -/
theorem embedded_negative_inverse_contract [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) :
    embeddedNegativeInverse rows cols B * H * embeddedNegativeInverse rows cols B =
      -embeddedNegativeInverse rows cols B := by
  let L := (flagSelector cols).transpose * B
  let S := flagSelector rows (K := K)
  let P := embeddedNegativeInverse rows cols B
  have hP : P = (-L) * S := by
    simp only [P, L, S, embeddedNegativeInverse, Matrix.neg_mul]
  have hS : S * H * P = -S :=
    flagSelector_mul_embedded_negative_inverse rows cols H B hAB
  change P * H * P = -P
  calc
    P * H * P = ((-L) * S) * H * P := congrArg (fun X => X * H * P) hP
    _ = (-L) * (S * H * P) := by
      rw [Matrix.mul_assoc (-L) S H, Matrix.mul_assoc (-L) (S * H) P]
    _ = -P := by rw [hS, hP, Matrix.mul_neg]

/-- The negative ambient trace counts every retained column, including columns of genuine
units. The inverse equation is checked on the physical submatrix, not on its padded ambient
matrix. -/
theorem neg_trace_embedded_negative_inverse [DecidableEq C]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) (B : Matrix C I K)
    (hBA : B * H.submatrix rows cols = 1) :
    -Matrix.trace (embeddedNegativeInverse rows cols B * H) = (Fintype.card C : K) := by
  simp only [embeddedNegativeInverse, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  calc
    _ = Matrix.trace ((flagSelector cols).transpose * (B * (flagSelector rows * H))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((B * (flagSelector rows * H)) * (flagSelector cols).transpose) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (B * H.submatrix rows cols) := by
      rw [Matrix.mul_assoc, flagSelector_mul_matrix_mul_transpose]
    _ = _ := by rw [hBA, Matrix.trace_one]

/-- The physical creation column `e₀ + P * H * e₀` (`a24cap:definitions`). -/
def creationColumn (P H : Matrix ι ι K) (e₀ : ι → K) : ι → K :=
  e₀ + P *ᵥ (H *ᵥ e₀)

/-- The raw equation for the creation column vanishes on every retained input row. -/
theorem creation_column_on_retained_rows [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) (B : Matrix C I K) (e₀ : ι → K)
    (hAB : H.submatrix rows cols * B = 1) :
    (H *ᵥ creationColumn (embeddedNegativeInverse rows cols B) H e₀) ∘ rows = 0 := by
  rw [← flagSelector_mulVec, Matrix.mulVec_mulVec, creationColumn, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, flagSelector_mul_embedded_negative_inverse rows cols H B hAB,
    Matrix.neg_mulVec, Matrix.mulVec_mulVec, add_neg_cancel]

end Flags

section Normalization

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

local notation "Mat" => Matrix ι ι K

/-- The coframe-conjugated inverse in the supplied own gauge `G` (`a24cap:definitions`). -/
def normalizedInverse (G : Matˣ) (P : Mat) : Mat := (↑G⁻¹ : Mat) * P * (↑G : Mat)

private theorem normalized_inverse_mul_commute (G : Matˣ) (P H : Mat)
    (hGH : Commute (G : Mat) H) :
    normalizedInverse G P * H = normalizedInverse G (P * H) := by
  calc
    _ = ((↑G⁻¹ : Mat) * P) * ((↑G : Mat) * H) := Matrix.mul_assoc _ _ _
    _ = ((↑G⁻¹ : Mat) * P) * (H * (↑G : Mat)) := by rw [hGH.eq]
    _ = _ := by simp only [normalizedInverse, Matrix.mul_assoc]

/-- Conjugation by the own multiplier preserves the physical contraction when it commutes
with the raw matrix (`a24cap:Q-identities`). -/
theorem normalized_inverse_contract (G : Matˣ) (P H : Mat)
    (hGH : Commute (G : Mat) H) (hP : P * H * P = -P) :
    normalizedInverse G P * H * normalizedInverse G P = -normalizedInverse G P := by
  rw [normalized_inverse_mul_commute G P H hGH]
  calc
    _ = ((↑G⁻¹ : Mat) * (P * H)) * ((↑G : Mat) * (↑G⁻¹ : Mat)) * P * (↑G : Mat) := by
      simp only [normalizedInverse, Matrix.mul_assoc]
    _ = (↑G⁻¹ : Mat) * (P * H * P) * (↑G : Mat) := by
      rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc (↑G⁻¹ : Mat) (P * H) P]
    _ = _ := by
      simp only [normalizedInverse, hP, Matrix.mul_neg, Matrix.neg_mul]

/-- Commuting own normalization leaves the contracted ambient trace unchanged. -/
theorem trace_normalized_inverse_mul (G : Matˣ) (P H : Mat)
    (hGH : Commute (G : Mat) H) :
    Matrix.trace (normalizedInverse G P * H) = Matrix.trace (P * H) := by
  rw [normalized_inverse_mul_commute G P H hGH]
  simpa only [normalizedInverse, inv_inv] using Matrix.trace_units_conj G⁻¹ (P * H)

/-- In the own coframe, the negative contracted trace still counts the actual retained
columns. -/
theorem neg_trace_normalized_embedded_inverse {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq C] (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (B : Matrix C I K) (G : Matˣ)
    (hBA : B * H.submatrix rows cols = 1) (hGH : Commute (G : Mat) H) :
    -Matrix.trace (normalizedInverse G (embeddedNegativeInverse rows cols B) * H) =
      (Fintype.card C : K) := by
  rw [trace_normalized_inverse_mul G _ H hGH, neg_trace_embedded_negative_inverse rows cols H B hBA]

omit [DecidableEq ι] in
/-- Before normalizing, `P * H` kills the creation column. -/
theorem inverse_annihilates_creation (P H : Mat) (e₀ : ι → K) (hP : P * H * P = -P) :
    (P * H) *ᵥ creationColumn P H e₀ = 0 := by
  rw [creationColumn, Matrix.mulVec_add, Matrix.mulVec_mulVec, hP, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec, add_neg_cancel]

/-- If the supplied multiplier sends `e₀` to the actual creation column, the normalized
inverse kills the raw column `H * e₀` (`a24cap:Q-identities`). -/
theorem normalized_inverse_annihilates_raw (G : Matˣ) (P H : Mat) (e₀ : ι → K)
    (hGH : Commute (G : Mat) H) (hP : P * H * P = -P)
    (hG : (↑G : Mat) *ᵥ e₀ = creationColumn P H e₀) :
    normalizedInverse G P *ᵥ (H *ᵥ e₀) = 0 := by
  have h : (↑G : Mat) *ᵥ (H *ᵥ e₀) = H *ᵥ creationColumn P H e₀ := by
    rw [Matrix.mulVec_mulVec, hGH.eq, ← Matrix.mulVec_mulVec, hG]
  calc
    _ = ((↑G⁻¹ : Mat) * P) *ᵥ ((↑G : Mat) *ᵥ (H *ᵥ e₀)) := by
      simp only [normalizedInverse, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (↑G⁻¹ : Mat) *ᵥ ((P * H) *ᵥ creationColumn P H e₀) := by
      rw [h]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [inverse_annihilates_creation P H e₀ hP, Matrix.mulVec_zero]

end Normalization

end SkewRestorationBash
