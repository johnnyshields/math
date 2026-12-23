-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionRecords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionRecords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionRecords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BorderedAdjugate

/-!
# The four endpoint records of a bordered source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:four-records` (proof of
`rt:principal-star`): with `Z = η 𝖱 T 𝖲` the Schur complement of the bordered source, the
adjugate contractions against a row family `W` and a column family `V` reduce to the cofactor
records of `T`.  Here `E_L = 𝖱⁻¹ V0`, `E_R = U0 𝖲⁻¹`, `K0 = det N η^(m-1) det 𝖱 det 𝖲`; the
hypotheses `W U0 𝖲⁻¹ = G` and `𝖱⁻¹ V0 V = G'` say that the contraction meets the port block
only through the extreme coordinates `G`, `G'`.  The paper's two records are the case of a single
row `e₀ᵀ` (respectively column `e_{Mr+v}`) with `G = R_W σ₀⁻¹ e_lastᵀ` (respectively
`G' = L_W ρ_M⁻¹ e_first`), so `G adj T` is `R_W σ₀⁻¹` times the last-column cofactor record `L`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- The Schur complement of the bordered source factors as `η 𝖱 T 𝖲` with `𝖱, 𝖲` of unit
determinant: the common algebra behind both records. -/
theorem schur_factor_adjugate (η : R) (Rm T S : Matrix n n R) :
    adjugate (η • (Rm * T * S)) = η ^ (Fintype.card n - 1) • (adjugate S * adjugate T * adjugate Rm)
    := by
  rw [adjugate_smul, adjugate_mul_distrib, adjugate_mul_distrib]; simp [Matrix.mul_assoc]

/-- The left endpoint record (`rt:four-records`, first line): for every row family `W` meeting
the port block through `G = W U0 𝖲⁻¹`. -/
theorem leftRecord {p : Type*} (hn : Nonempty n) (N : Matrix m m R) (Q0 : Matrix m n R)
    (P : Matrix n m R) (H : Matrix n n R) (hN : IsUnit N.det) (η : R) (Rm T S : Matrix n n R)
    (hR : IsUnit Rm.det) (hS : IsUnit S.det) (hZ : schurZ N Q0 P H = η • (Rm * T * S))
    (W : Matrix p (m ⊕ n) R) (G : Matrix p n R) (hG : W * borderU N Q0 * S⁻¹ = G) :
    W * adjugate (fromBlocks N Q0 P H) =
      (N.det * η ^ (Fintype.card n - 1) * Rm.det * S.det) •
        (G * adjugate T * (Rm⁻¹ * borderV N P) + (η * T.det) • (W * borderE N n)) := by
  have hV : borderV N P = Rm * (Rm⁻¹ * borderV N P) := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv Rm hR, Matrix.one_mul]
  have hWU : W * borderU N Q0 = G * S := by
    rw [← hG, Matrix.mul_assoc, nonsing_inv_mul S hS, Matrix.mul_one]
  have hc : Fintype.card n = (Fintype.card n - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
  have hdet : (schurZ N Q0 P H).det = η ^ (Fintype.card n - 1) * η * (Rm.det * T.det * S.det) := by
    rw [hZ, det_smul, det_mul, det_mul, ← pow_succ, ← hc]
  have mid : W * (borderU N Q0 * adjugate (schurZ N Q0 P H) * borderV N P) =
      G * S * adjugate (schurZ N Q0 P H) * borderV N P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWU]
  have e1 : G * S * adjugate (schurZ N Q0 P H) * borderV N P =
      (η ^ (Fintype.card n - 1) * (S.det * Rm.det)) • (G * adjugate T * (Rm⁻¹ * borderV N P)) := by
    rw [hZ, schur_factor_adjugate]
    conv_lhs => rw [hV]
    generalize Rm⁻¹ * borderV N P = EL
    have sa : S * adjugate S = S.det • 1 := mul_adjugate S
    have ra : adjugate Rm * Rm = Rm.det • 1 := adjugate_mul Rm
    calc G * S * (η ^ (Fintype.card n - 1) • (adjugate S * adjugate T * adjugate Rm)) * (Rm * EL)
        = η ^ (Fintype.card n - 1) •
            (G * (S * adjugate S) * adjugate T * (adjugate Rm * Rm) * EL) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [sa, ra]; simp [smul_smul, mul_comm]
  rw [adjugate_fromBlocks_bordered N Q0 P H hN, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    mid, e1, hdet]
  simp only [smul_add, smul_smul, mul_assoc]
  rw [add_comm]
  congr 2 <;> ring

/-- The right endpoint record (`rt:four-records`, second line): for every column family `V` with
`𝖱⁻¹ V0 V = G'`. -/
theorem rightRecord {q : Type*} (hn : Nonempty n) (N : Matrix m m R) (Q0 : Matrix m n R)
    (P : Matrix n m R) (H : Matrix n n R) (hN : IsUnit N.det) (η : R) (Rm T S : Matrix n n R)
    (hR : IsUnit Rm.det) (hS : IsUnit S.det) (hZ : schurZ N Q0 P H = η • (Rm * T * S))
    (V : Matrix (m ⊕ n) q R) (G : Matrix n q R) (hG : Rm⁻¹ * borderV N P * V = G) :
    adjugate (fromBlocks N Q0 P H) * V =
      (N.det * η ^ (Fintype.card n - 1) * Rm.det * S.det) •
        (borderU N Q0 * S⁻¹ * (adjugate T * G) + (η * T.det) • (borderE N n * V)) := by
  have hU : borderU N Q0 = (borderU N Q0 * S⁻¹) * S := by
    rw [Matrix.mul_assoc, nonsing_inv_mul S hS, Matrix.mul_one]
  have hWV : borderV N P * V = Rm * G := by
    rw [← hG, ← Matrix.mul_assoc Rm, ← Matrix.mul_assoc, mul_nonsing_inv Rm hR, Matrix.one_mul]
  have hc : Fintype.card n = (Fintype.card n - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
  have hdet : (schurZ N Q0 P H).det = η ^ (Fintype.card n - 1) * η * (Rm.det * T.det * S.det) := by
    rw [hZ, det_smul, det_mul, det_mul, ← pow_succ, ← hc]
  have e1 : borderU N Q0 * adjugate (schurZ N Q0 P H) * (Rm * G) =
      (η ^ (Fintype.card n - 1) * (S.det * Rm.det)) •
        (borderU N Q0 * S⁻¹ * (adjugate T * G)) := by
    rw [hZ, schur_factor_adjugate]
    conv_lhs => rw [hU]
    generalize borderU N Q0 * S⁻¹ = ER
    have sa : S * adjugate S = S.det • 1 := mul_adjugate S
    have ra : adjugate Rm * Rm = Rm.det • 1 := adjugate_mul Rm
    calc ER * S * (η ^ (Fintype.card n - 1) • (adjugate S * adjugate T * adjugate Rm)) * (Rm * G)
        = η ^ (Fintype.card n - 1) •
            (ER * (S * adjugate S) * adjugate T * (adjugate Rm * Rm) * G) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [sa, ra]; simp [smul_smul, mul_comm, Matrix.mul_assoc]
  rw [adjugate_fromBlocks_bordered N Q0 P H hN, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc _ (borderV N P), hWV, e1,
    hdet]
  simp only [smul_add, smul_smul, mul_assoc]
  rw [add_comm]
  congr 2 <;> ring

/-- An entry of the Schur complement is the ratio of a one-row, one-column bordered determinant to
`det N` (cleared form): `Z_{xy} det N = det [[N, Q0 e_y], [e_xᵀ P, H_{xy}]]`. -/
theorem schurZ_entry_mul_det (N : Matrix m m R) (Q0 : Matrix m n R) (P : Matrix n m R)
    (H : Matrix n n R) (hN : IsUnit N.det) (x y : n) :
    schurZ N Q0 P H x y * N.det =
      (fromBlocks N (Matrix.of fun i (_ : Unit) => Q0 i y) (Matrix.of fun (_ : Unit) j => P x j)
        (Matrix.of fun (_ : Unit) (_ : Unit) => H x y)).det := by
  let _ : Invertible N := invertibleOfIsUnitDet N hN
  rw [det_fromBlocks₁₁, Matrix.det_unique (n := Unit), mul_comm]
  congr 1

/-- A Schur complement whose entries are `η ρ_x T_{xy} σ_y` is `η • (diag ρ * T * diag σ)`. -/
theorem schurZ_eq_of_entries (N : Matrix m m R) (Q0 : Matrix m n R) (P : Matrix n m R)
    (H : Matrix n n R) (η : R) (ρ σ : n → R) (T : Matrix n n R)
    (h : ∀ x y, schurZ N Q0 P H x y = η * ρ x * T x y * σ y) :
    schurZ N Q0 P H = η • (diagonal ρ * T * diagonal σ) := by
  ext x y
  simp [h, Matrix.mul_apply, diagonal_apply]
  ring

end SkewRibbonRecognition
