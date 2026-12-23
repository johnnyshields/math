/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairedW1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Paired

/-!
# The paired end equality of a cell of width one

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `lem:paired`).

For `w = 1` the paired end equality holds for every cell board `K` of span `p + 1` with the cuts at
`2` and `p`, with no condition on the selection beyond the absent column `0` and the absent last
row: the initial block `[[0, 0], [a₁₀, a₁₁]]` and the terminal block `[[b₀₀, 0], [b₁₀, 0]]` give
`D - D^* = (a₁₁ + b₀₀) (ρ ⊗ e₁)` up to the first row (`paired_w1`).  For `w = 2` the identity
depends on the selection (a census of the boards of span `5` with the cut at `3` has failing
selections).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

section Core1

variable {F : Type*} [Field F] (h a10 a11 b00 b10 : F)

/-- `W_1 = h - a10 - a11 h - b00 h - b10`. -/
def W1 : F := h - a10 - a11 * h - b00 * h - b10

def N0m : Matrix (Fin 2) (Fin 2) F :=
  !![0, 0; -a10 * a11 + a10 - a11 ^ 2 * h + a11 * h, a11]

def Npm : Matrix (Fin 2) (Fin 2) F :=
  !![b00, 0; a10 * b00 + a11 * b00 * h + b10, 0]

def G1 : Matrix (Fin 2) (Fin 2) F := !![W1 h a10 a11 b00 b10, 1; 1, 0]

def G1i : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, -W1 h a10 a11 b00 b10]

def rho1 : Fin 2 → F := ![W1 h a10 a11 b00 b10, 1]

theorem G1_mul_G1i : G1 h a10 a11 b00 b10 * G1i h a10 a11 b00 b10 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G1, G1i, Matrix.mul_apply, Fin.sum_univ_two]

theorem core1_entry (j : Fin 2) :
    (((N0m h a10 a11 - Npm h a10 a11 b00 b10) -
        G1i h a10 a11 b00 b10 * (N0m h a10 a11 - Npm h a10 a11 b00 b10).transpose *
          G1 h a10 a11 b00 b10)) 1 j = (a11 + b00) * rho1 h a10 a11 b00 b10 j := by
  fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply,
      N0m, Npm, G1, G1i, W1, rho1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> simp <;> ring

theorem core1_row (x : Fin 2 → F) :
    (((N0m h a10 a11 - Npm h a10 a11 b00 b10) -
        G1i h a10 a11 b00 b10 * (N0m h a10 a11 - Npm h a10 a11 b00 b10).transpose *
          G1 h a10 a11 b00 b10) *ᵥ x) 1 = (a11 + b00) * (rho1 h a10 a11 b00 b10 ⬝ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, core1_entry, rho1, mul_add]
  ring

end Core1

section Board1

variable {p : ℕ}

theorem sum_two_le {F : Type*} [AddCommMonoid F] {n : ℕ} (f : Fin (n + 2) → F)
    (hf : ∀ j : Fin (n + 2), 2 ≤ (j : ℕ) → f j = 0) : ∑ j, f j = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun j _ => hf j.succ.succ (by simp))]
  simp [add_assoc]

/-- The low coefficients of the gauge of a board with the absent row `0` and the cut at `2`. -/
theorem unitU_coeff_w1 (L : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) LambdaField)
    (hr0 : ∀ j, L 0 j = 0) (hc : IsCut L 2) :
    coeff 0 (unitU (p + 1) L jtSeries) = 1 ∧
    coeff 1 (unitU (p + 1) L jtSeries) = -(L 1 0 + L 1 1 * coeff 1 jtSeries) := by
  have h2 : ∀ (k : Fin (p + 1 + 1)), (k : ℕ) < 2 → ∀ j : Fin (p + 1 + 1), 2 ≤ (j : ℕ) →
      L k j = 0 := fun k hk j hj => isCut_fin hc k j hk hj
  refine ⟨?_, ?_⟩
  · rw [Domino.coeff_unitU_of_lt _ (by omega)]
    simp [hr0]
  · rw [Domino.coeff_unitU_of_lt _ (by omega)]
    have := sum_two_le (n := p) (fun j : Fin (p + 2) => L ⟨1, by omega⟩ j * coeff (j : ℕ) jtSeries)
      (fun j hj => by rw [h2 ⟨1, by omega⟩ (by simp) j hj, zero_mul])
    rw [this]
    simp [jt_zero]

theorem mulMat_one (g : LambdaField⟦X⟧) :
    mulMat 1 g = !![coeff 0 g, 0; coeff 1 g, coeff 0 g] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat]

/-- **The paired end equality of a cell of width one.**  `K` is a board of span `p + 1` with the
absent row `0`, the absent last column and the cuts at `2` and `p`; `W` agrees with the series of
`K` through degree `1`. -/
theorem paired_w1 (hp : 2 ≤ p) {K : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) LambdaField}
    (hr0 : ∀ j, K 0 j = 0) (hcl : ∀ c, K c (Fin.last (p + 1)) = 0) (c2 : IsCut K (1 + 1))
    (cp : IsCut K p) {W : LambdaField⟦X⟧}
    (hW : ∀ i, i ≤ 1 → coeff i (boardW (p + 1) K jtSeries) = coeff i W) :
    ∀ x, rhoRow 1 W ⬝ᵥ x = 0 →
      InKe 1 (((Operators.blk (projOp (p + 1) K jtSeries) 0 0 (1 + 1) -
          Operators.blk (projOp (p + 1) K jtSeries) p p (1 + 1)) -
        adj (gram 1 W) (Operators.blk (projOp (p + 1) K jtSeries) 0 0 (1 + 1) -
          Operators.blk (projOp (p + 1) K jtSeries) p p (1 + 1))) *ᵥ x) := by
  have hcl' : ∀ j, (antiT K) 0 j = 0 := fun j => by
    rw [antiT_apply]; simpa using hcl _
  have c2' : IsCut (antiT K) 2 := isCut_antiT_of K (by
    have : p + 1 + 1 - 2 = p := by omega
    rw [this]; exact cp)
  obtain ⟨u0, u1⟩ := unitU_coeff_w1 K hr0 c2
  obtain ⟨t0, t1⟩ := unitU_coeff_w1 (antiT K) hcl' c2'
  have e10 : (antiT K) 1 0 = K (Fin.last (p + 1)) ⟨p, by omega⟩ := by
    rw [antiT_apply]
    congr 1 <;> (apply Fin.ext; simp [Fin.val_rev])
  have e11 : (antiT K) 1 1 = K ⟨p, by omega⟩ ⟨p, by omega⟩ := by
    rw [antiT_apply]
    congr 1 <;> (apply Fin.ext; simp [Fin.val_rev])
  rw [e10, e11] at t1
  set h : LambdaField := coeff 1 jtSeries with hh
  set a10 : LambdaField := K 1 0 with ha10
  set a11 : LambdaField := K 1 1 with ha11
  set b00 : LambdaField := K ⟨p, by omega⟩ ⟨p, by omega⟩ with hb00
  set b10 : LambdaField := K (Fin.last (p + 1)) ⟨p, by omega⟩ with hb10
  have hc : constantCoeff (unitU (p + 1) K jtSeries) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact u0
  have i0 : coeff 0 (unitU (p + 1) K jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.coeff_inv]; simp [hc]
  have i1 : coeff 1 (unitU (p + 1) K jtSeries)⁻¹ = a10 + a11 * h := by
    rw [PowerSeries.coeff_inv]
    simp [hc, Finset.Nat.antidiagonal_succ, i0, u1]
  have v0 : coeff 0 (jtSeries * unitU (p + 1) K jtSeries) = 1 := by
    rw [PowerSeries.coeff_mul]; simp [u0, jt_zero]
  have v1 : coeff 1 (jtSeries * unitU (p + 1) K jtSeries) = h - a10 - a11 * h := by
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, u0, u1, jt_zero]
    ring
  have w0 : coeff 0 (boardW (p + 1) K jtSeries) = 1 := by
    unfold boardW wOf
    simp [PowerSeries.coeff_mul, u0, t0, jt_zero]
  have w1 : coeff 1 (boardW (p + 1) K jtSeries) = W1 h a10 a11 b00 b10 := by
    unfold boardW wOf W1
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, u0, u1, t0, t1, jt_zero]
    ring
  have blk0 : Operators.blk K 0 0 (1 + 1) = !![0, 0; a10, a11] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Operators.blk, Operators.ext, hr0, ha10, ha11]
  have hcl2 : ∀ c, K c ⟨p + 1, by omega⟩ = 0 := hcl
  have blkp : Operators.blk K p p (1 + 1) = !![b00, 0; b10, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Operators.blk, Operators.ext, hb00, hb10, hcl2, Fin.last]
  have hN0 : Operators.blk (projOp (p + 1) K jtSeries) 0 0 (1 + 1) = N0m h a10 a11 := by
    unfold projOp
    rw [blk_projOpOf _ _ _ (by omega : 0 + (1 + 1) ≤ p + 1 + 1) (isCut_zero' K)
      (by simpa using c2), blk0, mulMat_one, mulMat_one, i0, i1, v0, v1]
    erw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N0m] <;> ring
  have hNp : Operators.blk (projOp (p + 1) K jtSeries) p p (1 + 1) = Npm h a10 a11 b00 b10 := by
    unfold projOp
    rw [blk_projOpOf _ _ _ (by omega : p + (1 + 1) ≤ p + 1 + 1) cp
      (Cell.isCut_top _), blkp, mulMat_one, mulMat_one, i0, i1, v0, v1]
    erw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Npm] <;> ring
  have hW0 := (hW 0 (by norm_num)).symm.trans w0
  have hW1 := (hW 1 (by norm_num)).symm.trans w1
  have hG : gram 1 W = G1 h a10 a11 b00 b10 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Operators.gram, G1, hW0, hW1]
  have hρ : rhoRow 1 W = rho1 h a10 a11 b00 b10 := by
    funext j
    fin_cases j <;> simp [rhoRow, rho1, hW0, hW1]
  have hinv : (G1 h a10 a11 b00 b10)⁻¹ = G1i h a10 a11 b00 b10 :=
    Matrix.inv_eq_right_inv (G1_mul_G1i _ _ _ _ _)
  intro x hx
  rw [hρ] at hx
  rw [hN0, hNp, hG]
  have hadj : adj (G1 h a10 a11 b00 b10) (N0m h a10 a11 - Npm h a10 a11 b00 b10) =
      G1i h a10 a11 b00 b10 * (N0m h a10 a11 - Npm h a10 a11 b00 b10).transpose *
        G1 h a10 a11 b00 b10 := by
    unfold adj; rw [hinv]
  rw [hadj]
  have r1 := core1_row h a10 a11 b00 b10 x
  rw [hx, mul_zero] at r1
  refine ⟨(((N0m h a10 a11 - Npm h a10 a11 b00 b10) - G1i h a10 a11 b00 b10 *
    (N0m h a10 a11 - Npm h a10 a11 b00 b10).transpose * G1 h a10 a11 b00 b10) *ᵥ x) 0, ?_⟩
  funext i
  fin_cases i
  · simp [e0]
  · simpa [e0] using r1

end Board1

end SkewRestorationClock.Cell
