/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Diagram.lean (proper square)
import SkewRestorationClock.Operators.Selection
import SkewRestorationClock.Operators.Border
import SkewGluing.Irreducibility

/-!
# The Jacobi--Trudi matrix of a connected diagram as a selection of `M_H`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, the full and proper matrices and `L_B`).

A connected diagram has a profile `P` (`SkewGluing.Profile`) with strictly decreasing beta lists
`ξ`, `ζ`; the diagram has span `m = ξ_0`, `ζ_last = 0`, and its Jacobi--Trudi function is
`det (h_{ξ_i - ζ_j})`.  Over the fraction field `K` of `Λ = ℚ[h₁, h₂, …]` put
`H = ∑ h_i z^i` (`jtSeries`).  The full matrix of the paper is the selection of the rows `ξ_i` and
the columns `ζ_j` of `M_H` (degrees `0, …, m`): `Profile.fullSquare`.  The proper matrix deletes
row `m = ξ_0` and column `0 = ζ_last`: `Profile.properSquare`, with rows `ξ_{i+1}` and columns
`ζ_i`, `0 ≤ i < n`.

Results: the determinant of the full selection is the image of `P.schur`
(`det_fullSquare`); the determinant of the proper one is the image of the corner determinant of
`SkewGluing.det_jtMatrix_decomp` and is nonzero (`det_properSquare_ne_zero`); consequently the
padded inverse `L_B` of the proper square exists, is unique, and is an `IsPaddedInverse` with
`0 ∉ C` and `m ∉ I` (`properPaddedInverse`, `properPadded_zero_notMem`,
`properPadded_last_notMem`).

`fullPaddedInverse_eq_border` is `eq:border`: the padded inverse of the full square is that of the
proper square plus `U_B ⊗ rev U_{B*} / χ_B` (`Border.lean`), with `χ_B ≠ 0`
(`borderChi_properPaddedInverse_ne_zero`).

The identification of the supports of the words `X_B`, `Y_B` (`wordX`, `wordY`) with the ranges of
`ξ`, `ζ`, and of the corner determinant with `s_{B^-}` of the interior diagram, are not in this
file.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing PowerSeries Matrix Finset

/-- The fraction field of `Λ`, in which all matrices of the operator layer are taken. -/
abbrev LambdaField : Type := FractionRing Lambda

/-- `H = ∑ h_i z^i` with `h_0 = 1`, as a series over `K = Frac Λ`. -/
noncomputable def jtSeries : PowerSeries LambdaField :=
  PowerSeries.mk fun i => algebraMap Lambda LambdaField (hh (i : ℤ))

theorem constantCoeff_jtSeries : constantCoeff jtSeries = 1 := by
  simp [jtSeries, hh, hPos]

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- The span `m = ξ_0` of the diagram of `P`. -/
def span : ℕ := (P.xi 0).toNat

theorem xi_le_span (i : Fin (n + 1)) : (P.xi i).toNat ≤ span P :=
  Int.toNat_le_toNat (P.xi_strictAnti.antitone (Fin.zero_le i))

/-- The row `ξ_i` of the full matrix, as an index in `0, …, m`. -/
def rowIdx (i : Fin (n + 1)) : Fin (span P + 1) := ⟨(P.xi i).toNat, by
  have := xi_le_span P i; omega⟩

/-- The column `ζ_i` of the full matrix, as an index in `0, …, m`. -/
def colIdx (i : Fin (n + 1)) : Fin (span P + 1) := ⟨(P.zeta i).toNat, by
  have h1 := xi_le_span P i
  have h2 := P.xi_sub_zeta i
  have h3 := P.r_pos i
  have h4 := P.xi_pos i
  have h5 := P.zeta_nonneg i
  omega⟩

theorem rowIdx_injective : Function.Injective (rowIdx P) := fun i j h => by
  have h1 := congrArg Fin.val h
  have := P.xi_pos i
  have := P.xi_pos j
  simp only [rowIdx] at h1
  exact P.xi_strictAnti.injective (by omega)

theorem colIdx_injective : Function.Injective (colIdx P) := fun i j h => by
  have h1 := congrArg Fin.val h
  have := P.zeta_nonneg i
  have := P.zeta_nonneg j
  simp only [colIdx] at h1
  exact P.zeta_strictAnti.injective (by omega)

/-- The entries of `M_H` at the selected rows and columns are the Jacobi--Trudi entries. -/
theorem mulMat_jtSeries_rowIdx_colIdx (i j : Fin (n + 1)) :
    mulMat (span P) jtSeries (rowIdx P i) (colIdx P j) =
      algebraMap Lambda LambdaField (hh (P.xi i - P.zeta j)) := by
  have hx := P.xi_pos i
  have hz := P.zeta_nonneg j
  simp only [mulMat_apply, rowIdx, colIdx, jtSeries, coeff_mk]
  by_cases h : P.zeta j ≤ P.xi i
  · simp only [show (P.zeta j).toNat ≤ (P.xi i).toNat by omega, ↓reduceIte]
    congr 2
    omega
  · simp only [show ¬ (P.zeta j).toNat ≤ (P.xi i).toNat by omega, ↓reduceIte]
    rw [hh_of_neg (by omega), map_zero]

/-- The full matrix: rows `ξ_i`, columns `ζ_i` of `M_H`, each row `ξ_i` paired with column `ζ_i`. -/
noncomputable def fullPairing : (Finset.univ.image (colIdx P)) ≃ (Finset.univ.image (rowIdx P)) :=
  selectEquiv (rowIdx P) (colIdx P) (rowIdx_injective P) (colIdx_injective P)

/-- **The determinant of the full selected square is `s_B`** (image of `P.schur` in `K`). -/
theorem det_fullSquare :
    (squareOf (mulMat (span P) jtSeries) (fullPairing P)).det =
      algebraMap Lambda LambdaField P.schur := by
  rw [fullPairing, det_squareOf_selectEquiv, schur_eq_det_jtMatrix, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jtMatrix]
  exact mulMat_jtSeries_rowIdx_colIdx P i j

theorem det_fullSquare_ne_zero : (squareOf (mulMat (span P) jtSeries) (fullPairing P)).det ≠ 0 := by
  rw [det_fullSquare]
  refine fun h => ?_
  have := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
  rw [schur_eq_det_jtMatrix] at this
  exact det_jtMatrix_ne_zero P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega) this

/-- Rows of the proper matrix: `ξ_{i+1}`, `0 ≤ i < n` (the row `m = ξ_0` is deleted). -/
def properRow (i : Fin n) : Fin (span P + 1) := rowIdx P i.succ

/-- Columns of the proper matrix: `ζ_i`, `0 ≤ i < n` (the column `0 = ζ_last` is deleted). -/
def properCol (i : Fin n) : Fin (span P + 1) := colIdx P i.castSucc

theorem properRow_injective : Function.Injective (properRow P) :=
  (rowIdx_injective P).comp (Fin.succ_injective n)

theorem properCol_injective : Function.Injective (properCol P) :=
  (colIdx_injective P).comp (Fin.castSucc_injective n)

/-- The proper matrix with row `ξ_{i+1}` paired with column `ζ_i`. -/
noncomputable def properPairing :
    (Finset.univ.image (properCol P)) ≃ (Finset.univ.image (properRow P)) :=
  selectEquiv (properRow P) (properCol P) (properRow_injective P) (properCol_injective P)

/-- **The determinant of the proper selected square** is the corner determinant of
`det_jtMatrix_decomp`, the coefficient (up to the sign `(-1)^n`) of the largest generator in `s_B`. -/
theorem det_properSquare :
    (squareOf (mulMat (span P) jtSeries) (properPairing P)).det =
      algebraMap Lambda LambdaField (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  rw [properPairing, det_squareOf_selectEquiv, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jtMatrix,
    Function.comp_apply]
  exact mulMat_jtSeries_rowIdx_colIdx P i.succ j.castSucc

/-- The proper square is invertible: its determinant is nonzero. -/
theorem det_properSquare_ne_zero :
    (squareOf (mulMat (span P) jtSeries) (properPairing P)).det ≠ 0 := by
  rw [det_properSquare]
  refine fun h => ?_
  have := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
  exact det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
    (fun i => P.zeta_le_xi_succ i) this

/-- **The padded inverse `L_B`** of the proper square: output seats the columns `ζ_i`, input seats
the rows `ξ_{i+1}`. -/
noncomputable def properPaddedInverse : Matrix (Fin (span P + 1)) (Fin (span P + 1)) LambdaField :=
  paddedInv (mulMat (span P) jtSeries) (properPairing P)

theorem isPaddedInverse_properPaddedInverse :
    IsPaddedInverse (mulMat (span P) jtSeries) (properPaddedInverse P)
      (Finset.univ.image (properCol P)) (Finset.univ.image (properRow P)) :=
  isPaddedInverse_paddedInv _ _ (det_properSquare_ne_zero P)

/-- Column zero is not a selected column of the proper square. -/
theorem properPadded_zero_notMem : (0 : Fin (span P + 1)) ∉ Finset.univ.image (properCol P) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i h
  have h1 := congrArg Fin.val h
  have h2 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at h2
  simp only [properCol, colIdx, Fin.val_zero] at h1
  omega

/-- The last row `m` is not a selected row of the proper square. -/
theorem properPadded_last_notMem :
    Fin.last (span P) ∉ Finset.univ.image (properRow P) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i h
  have h1 := congrArg Fin.val h
  have h2 := P.xi_strictAnti (Fin.succ_pos i)
  have h3 := P.xi_pos i.succ
  simp only [properRow, rowIdx, span, Fin.val_last] at h1
  omega

theorem colIdx_last : colIdx P (Fin.last n) = 0 :=
  Fin.ext (by simp [colIdx, P.zeta_last])

theorem rowIdx_zero : rowIdx P 0 = Fin.last (span P) :=
  Fin.ext (by simp [rowIdx, span])

/-- The selected columns of the full square are those of the proper square and column `0`. -/
theorem image_colIdx :
    Finset.univ.image (colIdx P) = insert 0 (Finset.univ.image (properCol P)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inl (colIdx_last P)
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, colIdx_last P⟩
    · exact ⟨j.castSucc, rfl⟩

/-- The selected rows of the full square are those of the proper square and row `m`. -/
theorem image_rowIdx :
    Finset.univ.image (rowIdx P) = insert (Fin.last (span P)) (Finset.univ.image (properRow P)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl (rowIdx_zero P)
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rowIdx_zero P⟩
    · exact ⟨j.succ, rfl⟩

/-- The padded inverse of the full square. -/
noncomputable def fullPaddedInverse : Matrix (Fin (span P + 1)) (Fin (span P + 1)) LambdaField :=
  paddedInv (mulMat (span P) jtSeries) (fullPairing P)

theorem isPaddedInverse_fullPaddedInverse :
    IsPaddedInverse (mulMat (span P) jtSeries) (fullPaddedInverse P)
      (insert 0 (Finset.univ.image (properCol P)))
      (insert (Fin.last (span P)) (Finset.univ.image (properRow P))) := by
  rw [← image_colIdx, ← image_rowIdx]
  exact isPaddedInverse_paddedInv _ _ (det_fullSquare_ne_zero P)

/-- The Schur complement `χ_B` of the proper square is nonzero. -/
theorem borderChi_properPaddedInverse_ne_zero :
    borderChi (mulMat (span P) jtSeries) (properPaddedInverse P) 0 (Fin.last (span P)) ≠ 0 :=
  borderChi_ne_zero _ _ (isPaddedInverse_properPaddedInverse P) (properPadded_zero_notMem P)
    (properPadded_last_notMem P) ⟨_, isPaddedInverse_fullPaddedInverse P⟩

/-- **`eq:border`**: the padded inverse of the full square is the padded inverse of the proper
square plus `U_B ⊗ rev U_{B*} / χ_B`, where `U_{B*}` is built from the antidiagonal transpose of
`L_B` (the turned board) and `χ_B = [z^m] V_B`. -/
theorem fullPaddedInverse_eq_border (c i : Fin (span P + 1)) :
    fullPaddedInverse P c i = properPaddedInverse P c i +
      (coeff (span P) (valueV (span P) (properPaddedInverse P) jtSeries))⁻¹ *
        coeffVec (span P) (unitU (span P) (properPaddedInverse P) jtSeries) c *
        coeffVec (span P) (unitU (span P) (antiT (properPaddedInverse P)) jtSeries) i.rev := by
  have hχ := borderChi_properPaddedInverse_ne_zero P
  have hb := isPaddedInverse_borderInv (0 : Fin (span P + 1)) (Fin.last (span P))
    (isPaddedInverse_properPaddedInverse P) (properPadded_zero_notMem P)
    (properPadded_last_notMem P) hχ
  have hb' : IsPaddedInverse (mulMat (span P) jtSeries)
      (borderInv (mulMat (span P) jtSeries) (properPaddedInverse P) 0 (Fin.last (span P)))
      (Finset.univ.image (colIdx P)) (Finset.univ.image (rowIdx P)) := by
    rw [image_colIdx, image_rowIdx]; exact hb
  have heq := IsPaddedInverse.eq_paddedInv (mulMat (span P) jtSeries) (fullPairing P) hb'
    (det_fullSquare_ne_zero P)
  have h1 := congrFun (congrFun heq c) i
  change borderInv (mulMat (span P) jtSeries) (properPaddedInverse P) 0 (Fin.last (span P)) c i =
    fullPaddedInverse P c i at h1
  rw [← h1]
  simp only [borderInv, Matrix.of_apply]
  rw [borderU_eq_unitU, borderW_eq_unitU_antiT, borderChi_eq_coeff]

end Prof

end SkewRestorationClock.Operators
