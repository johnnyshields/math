/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Paired.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20E
import SkewRestorationClock.Strip.WordsRowSignal
import SkewRestorationClock.Domino.StripTwist

/-!
# The paired end equality of the cell of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `lem:paired`).

The cell board `K` of the pair has selection columns `{1, 3}`, rows `{2, 3}`; it is the
`2 × 2` inverse of `[[h₁, 0], [h₂, 1]]`.  Its heads `N₀`, `N_p` and the gram matrix of its series
`W` are explicit rational functions of `h₁`, `h₂`; the rows `1`, `2` of `(D - D^*)` are
`h₁⁻¹ ρ` and `(h₁² + h₂) h₁⁻² ρ` for `D = N₀ - N_p`, so the paired end equality holds
(`pair_hpaired`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

section Core

variable {F : Type*} [Field F] (a b : F)

def Dm : Matrix (Fin 3) (Fin 3) F :=
  !![-1, 0, 0; -b / a, (a ^ 2 - b) / a ^ 2, 1 / a;
    -b ^ 2 / a ^ 2, (a ^ 2 * b - b ^ 2) / a ^ 3, b / a ^ 2]

def Gm : Matrix (Fin 3) (Fin 3) F :=
  !![-b, (a ^ 2 - b) / a, 1; (a ^ 2 - b) / a, 1, 0; 1, 0, 0]

def Gi : Matrix (Fin 3) (Fin 3) F :=
  !![0, 0, 1; 0, 1, (-a ^ 2 + b) / a; 1, (-a ^ 2 + b) / a, (a ^ 4 - a ^ 2 * b + b ^ 2) / a ^ 2]

def rhoV : Fin 3 → F := ![-b, (a ^ 2 - b) / a, 1]

theorem Gm_mul_Gi (ha : a ≠ 0) : Gm a b * Gi a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gm, Gi, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

def Zm : Matrix (Fin 3) (Fin 3) F :=
  !![-2, -1 / a, 0; -b / a, (a ^ 2 - b) / a ^ 2, 1 / a;
    (-a ^ 2 * b - b ^ 2) / a ^ 2, (a ^ 4 - b ^ 2) / a ^ 3, (a ^ 2 + b) / a ^ 2]

def DT : Matrix (Fin 3) (Fin 3) F :=
  !![-1, -b / a, -b ^ 2 / a ^ 2; 0, (a ^ 2 - b) / a ^ 2, (a ^ 2 * b - b ^ 2) / a ^ 3;
    0, 1 / a, b / a ^ 2]

theorem Dm_transpose : (Dm a b).transpose = DT a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dm, DT]

theorem Z_eq (ha : a ≠ 0) : Dm a b - Gi a b * (Dm a b).transpose * Gm a b = Zm a b := by
  rw [Dm_transpose]
  simp only [Gi, DT, Gm, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dm, Zm] <;> field_simp <;> ring

theorem core_row1 (ha : a ≠ 0) (x : Fin 3 → F) :
    ((Dm a b - Gi a b * (Dm a b).transpose * Gm a b) *ᵥ x) 1 = a⁻¹ * (rhoV a b ⬝ᵥ x) := by
  rw [Z_eq a b ha]
  simp [Zm, rhoV, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecTail]
  field_simp

theorem core_row2 (ha : a ≠ 0) (x : Fin 3 → F) :
    ((Dm a b - Gi a b * (Dm a b).transpose * Gm a b) *ᵥ x) 2 =
      (a ^ 2 + b) / a ^ 2 * (rhoV a b ⬝ᵥ x) := by
  rw [Z_eq a b ha]
  simp [Zm, rhoV, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecTail]
  field_simp
  ring

end Core


section CellBoard

/-- The columns of the cell board. -/
def pairC13 : Finset (Fin (5 + 1)) := {⟨1, by omega⟩, ⟨3, by omega⟩}

/-- The rows of the cell board. -/
def pairI23 : Finset (Fin (5 + 1)) := {⟨2, by omega⟩, ⟨3, by omega⟩}

theorem jt_zero : coeff 0 jtSeries = (1 : LambdaField) := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]

/-- **The entries of the cell board.** -/
theorem cellK_entries {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) K pairC13 pairI23) :
    K = Matrix.of fun (i j : Fin (5 + 1)) => if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then (coeff 1 jtSeries)⁻¹
      else if (i : ℕ) = 3 ∧ (j : ℕ) = 2 then -coeff 2 jtSeries / coeff 1 jtSeries
      else if (i : ℕ) = 3 ∧ (j : ℕ) = 3 then 1 else 0 := by
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  have h11 := hY.left ⟨1, by omega⟩ (by simp [pairC13]) ⟨1, by omega⟩ (by simp [pairC13])
  have h13 := hY.left ⟨1, by omega⟩ (by simp [pairC13]) ⟨3, by omega⟩ (by simp [pairC13])
  have h31 := hY.left ⟨3, by omega⟩ (by simp [pairC13]) ⟨1, by omega⟩ (by simp [pairC13])
  have h33 := hY.left ⟨3, by omega⟩ (by simp [pairC13]) ⟨3, by omega⟩ (by simp [pairC13])
  simp [pairI23, Finset.sum_pair, mulMat, jt_zero] at h11 h13 h31 h33
  have k12 : K 1 2 = (coeff 1 jtSeries)⁻¹ := by
    rw [h13] at h11
    field_simp
    linear_combination h11
  have k32 : K 3 2 = -coeff 2 jtSeries / coeff 1 jtSeries := by
    rw [h33] at h31
    field_simp
    linear_combination h31
  ext i j
  fin_cases i <;> fin_cases j <;> simp [k12, k32, h13, h33] <;>
    first
    | (refine hY.row_eq_zero _ ?_ _; simp [pairC13]; done)
    | (refine hY.col_eq_zero _ _ ?_; simp [pairI23]; done)

/-- The cell board, explicitly. -/
noncomputable def cellKexp : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField :=
  Matrix.of fun (i j : Fin (5 + 1)) => if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then (coeff 1 jtSeries)⁻¹
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 2 then -coeff 2 jtSeries / coeff 1 jtSeries
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 3 then 1 else 0

theorem cellKexp_unitU_coeff :
    coeff 0 (unitU 5 cellKexp jtSeries) = 1 ∧
    coeff 1 (unitU 5 cellKexp jtSeries) = -coeff 2 jtSeries / coeff 1 jtSeries ∧
    coeff 2 (unitU 5 cellKexp jtSeries) = 0 := by
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  refine ⟨?_, ?_, ?_⟩
  · rw [Domino.coeff_unitU_of_lt _ (by norm_num)]
    simp [cellKexp, Fin.sum_univ_succ]
  · rw [Domino.coeff_unitU_of_lt _ (by norm_num)]
    simp [cellKexp, Fin.sum_univ_succ]
    field_simp
  · rw [Domino.coeff_unitU_of_lt _ (by norm_num)]
    simp [cellKexp, Fin.sum_univ_succ]

theorem cellKexp_inv_coeff :
    coeff 0 (unitU 5 cellKexp jtSeries)⁻¹ = 1 ∧
    coeff 1 (unitU 5 cellKexp jtSeries)⁻¹ = coeff 2 jtSeries / coeff 1 jtSeries ∧
    coeff 2 (unitU 5 cellKexp jtSeries)⁻¹ = (coeff 2 jtSeries / coeff 1 jtSeries) ^ 2 := by
  obtain ⟨u0, u1, u2⟩ := cellKexp_unitU_coeff
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  have hc : constantCoeff (unitU 5 cellKexp jtSeries) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact u0
  have c0 : coeff 0 (unitU 5 cellKexp jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.coeff_inv]; simp [hc]
  refine ⟨c0, ?_, ?_⟩
  · rw [PowerSeries.coeff_inv]
    simp [hc, Finset.Nat.antidiagonal_succ, c0, u1]
    field_simp
  · have c1 : coeff 1 (unitU 5 cellKexp jtSeries)⁻¹ = coeff 2 jtSeries / coeff 1 jtSeries := by
      rw [PowerSeries.coeff_inv]
      simp [hc, Finset.Nat.antidiagonal_succ, c0, u1]
      field_simp
    rw [PowerSeries.coeff_inv]
    simp [hc, Finset.Nat.antidiagonal_succ, c0, c1, u1, u2]
    field_simp

theorem cellKexp_V_coeff :
    coeff 0 (jtSeries * unitU 5 cellKexp jtSeries) = 1 ∧
    coeff 1 (jtSeries * unitU 5 cellKexp jtSeries) =
      coeff 1 jtSeries - coeff 2 jtSeries / coeff 1 jtSeries ∧
    coeff 2 (jtSeries * unitU 5 cellKexp jtSeries) = 0 := by
  obtain ⟨u0, u1, u2⟩ := cellKexp_unitU_coeff
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]; simp [u0, jt_zero]
  · rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, u0, u1, jt_zero]
    field_simp
    ring
  · rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, u0, u1, u2, jt_zero]
    field_simp
    ring

theorem mulMat_two (g : LambdaField⟦X⟧) :
    mulMat 2 g = !![coeff 0 g, 0, 0; coeff 1 g, coeff 0 g, 0; coeff 2 g, coeff 1 g, coeff 0 g] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat]

theorem cellKexp_blk0 : Operators.blk cellKexp 0 0 (2 + 1) =
    !![0, 0, 0; 0, 0, (coeff 1 jtSeries)⁻¹; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Operators.blk, Operators.ext, cellKexp]

theorem cellKexp_blk3 : Operators.blk cellKexp 3 3 (2 + 1) =
    !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Operators.blk, Operators.ext, cellKexp]

theorem cellKexp_D (hc : IsCut cellKexp 3) :
    Operators.blk (projOp 5 cellKexp jtSeries) 0 0 (2 + 1) -
      Operators.blk (projOp 5 cellKexp jtSeries) 3 3 (2 + 1) =
    Dm (coeff 1 jtSeries) (coeff 2 jtSeries) := by
  obtain ⟨i0, i1, i2⟩ := cellKexp_inv_coeff
  obtain ⟨v0, v1, v2⟩ := cellKexp_V_coeff
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  unfold projOp
  rw [blk_projOpOf _ _ _ (by norm_num : 0 + (2 + 1) ≤ 5 + 1) (isCut_zero' _) (by simpa using hc),
    blk_projOpOf _ _ _ (by norm_num : 3 + (2 + 1) ≤ 5 + 1) (by simpa using hc)
      (Cell.isCut_top _),
    cellKexp_blk0, cellKexp_blk3, mulMat_two, mulMat_two, i0, i1, i2, v0, v1, v2]
  erw [Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dm] <;> field_simp <;> ring

theorem cellKexp_unitU_turn_coeff :
    coeff 0 (unitU 5 (antiT cellKexp) jtSeries) = 1 ∧
    coeff 1 (unitU 5 (antiT cellKexp) jtSeries) = 0 ∧
    coeff 2 (unitU 5 (antiT cellKexp) jtSeries) = -coeff 2 jtSeries := by
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  refine ⟨?_, ?_, ?_⟩
  · rw [Domino.coeff_unitU_of_lt _ (by norm_num)]
    simp [cellKexp, antiT_apply, Fin.sum_univ_succ, Fin.rev]
  · rw [Domino.coeff_unitU_of_lt _ (by norm_num)]
    simp [cellKexp, antiT_apply, Fin.sum_univ_succ, Fin.rev]
  · rw [Domino.coeff_unitU_of_lt _ (by norm_num)]
    simp [cellKexp, antiT_apply, Fin.sum_univ_succ, Fin.rev]

theorem cellKexp_W_coeff :
    coeff 0 (boardW 5 cellKexp jtSeries) = 1 ∧
    coeff 1 (boardW 5 cellKexp jtSeries) = coeff 1 jtSeries - coeff 2 jtSeries / coeff 1 jtSeries ∧
    coeff 2 (boardW 5 cellKexp jtSeries) = -coeff 2 jtSeries := by
  obtain ⟨u0, u1, u2⟩ := cellKexp_unitU_coeff
  obtain ⟨t0, t1, t2⟩ := cellKexp_unitU_turn_coeff
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  unfold boardW wOf
  refine ⟨?_, ?_, ?_⟩
  · simp [PowerSeries.coeff_mul, u0, t0, jt_zero]
  · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, u0, u1, t0, t1, jt_zero]
    field_simp
    ring
  · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, u0, u1, u2, t0, t1, t2, jt_zero]
    field_simp

/-- **The paired end equality of the cell of the pair.** -/
theorem cell_paired {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) K pairC13 pairI23) (hc : IsCut K 3)
    {W : LambdaField⟦X⟧} (hW : ∀ i, i ≤ 2 → coeff i (boardW 5 K jtSeries) = coeff i W) :
    ∀ x, rhoRow 2 W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 W) (cellN0 K - cellNp K)) *ᵥ x) := by
  have hKe : K = cellKexp := cellK_entries hY
  subst hKe
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  obtain ⟨w0, w1, w2⟩ := cellKexp_W_coeff
  have hW0 := (hW 0 (by norm_num)).symm.trans w0
  have hW1 := (hW 1 (by norm_num)).symm.trans w1
  have hW2 := (hW 2 (by norm_num)).symm.trans w2
  have hG : gram 2 W = Gm (coeff 1 jtSeries) (coeff 2 jtSeries) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Operators.gram, Gm, hW0, hW1, hW2] <;> field_simp <;> ring
  have hρ : rhoRow 2 W = rhoV (coeff 1 jtSeries) (coeff 2 jtSeries) := by
    funext j
    fin_cases j <;> simp [rhoRow, rhoV, hW0, hW1, hW2] <;> field_simp <;> ring
  have hD : cellN0 cellKexp - cellNp cellKexp = Dm (coeff 1 jtSeries) (coeff 2 jtSeries) :=
    cellKexp_D hc
  have hinv : (Gm (coeff 1 jtSeries) (coeff 2 jtSeries))⁻¹ =
      Gi (coeff 1 jtSeries) (coeff 2 jtSeries) :=
    Matrix.inv_eq_right_inv (Gm_mul_Gi _ _ ha)
  intro x hx
  rw [hρ] at hx
  rw [hD, hG]
  set a := coeff 1 jtSeries with ha'
  set b := coeff 2 jtSeries with hb'
  have hadj : adj (Gm a b) (Dm a b) = Gi a b * (Dm a b).transpose * Gm a b := by
    unfold adj; rw [hinv]
  rw [hadj]
  have r1 := core_row1 a b ha x
  have r2 := core_row2 a b ha x
  rw [hx, mul_zero] at r1 r2
  refine ⟨((Dm a b - Gi a b * (Dm a b).transpose * Gm a b) *ᵥ x) 0, ?_⟩
  funext i
  fin_cases i
  · simp [e0]
  · simpa [e0] using r1
  · simpa [e0] using r2

/-- **The paired end equality of the first child board of the mate.** -/
theorem pair_hpaired {O₂ : ProfileOcc pairMate pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x) := by
  obtain ⟨e1, e2⟩ := pairG_childSel O₂ O₂.r_pos hK
  have hY : IsPaddedInverse (mulMat 5 jtSeries) K pairC13 pairI23 := by
    have := hK.1
    rw [e1, e2] at this
    exact this
  exact cell_paired hY (pairG_childCuts O₂ O₂.r_pos hK)
    (fun i hi => (pairG_window_heads O₂ O₂.r_pos hK).2 i hi)

end CellBoard

section All

/-- **The border data of the positive read at the `N = 20` pair, `σ = 1`, with no supplied
input.**  For every `S ≥ 3` there are an occurrence `O₂` of the mate at `6`, end heads `E` (from the
first child board of the mate) and `B_1^+` such that `FreeFirstBorderDataAt` holds for the first
border of the mate: the source and the mate are `pairSrc`, `pairMate`; the prime is `pairF`;
`p = 3`, `w = 2`. -/
theorem pair_freeFirst_all {S : ℕ+} (hS : 3 ≤ (S : ℕ)) :
    ∃ (O₂ : ProfileOcc pairMate pairF 5) (E : EndHeads LambdaField 2 pairW)
      (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField),
      FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 := by
  obtain ⟨O₁, -⟩ := pairSrc_profileOcc
  obtain ⟨O₂, i, hi, hai⟩ := pairMate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := pairG_childBoard_exists O₂ O₂.r_pos
  exact ⟨O₂, pairE K (pair_hpaired hK), _,
    pair_freeFirst_E' hS O₁ O₂ ⟨i, hi, hai⟩ hK (pair_hpaired hK)⟩

end All

end SkewRestorationClock.Cell
