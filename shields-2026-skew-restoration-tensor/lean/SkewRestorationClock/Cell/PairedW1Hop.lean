/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairedW1Hop.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairedW1
import SkewRestorationClock.Cell.AdmitProfile

/-!
# The admission test at a cell of width one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:admit-test`, `prop:admission`).

For a board `K` of span `p + 1` with the absent row `0`, the absent last column, the cuts at `2` and
`p`, and `K_{1,0} = 0 = K_{p+1,p}`, the operator condition `π (A - T)|_{R_0} = 0` of
`lem:admit-test` holds (`hop_w1`): row `1` of `A - T` is `K_{1,1} ρ`.  `hop_w1_gen` states it for a
board of span `m` with `m = p + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

section Hop

variable {p : ℕ}

/-- **The heads and the series of a width-one board** (`K_{1,0}`, `K_{1,1}`, `K_{p,p}`,
`K_{p+1,p}` as parameters). -/
theorem w1_heads (hp : 2 ≤ p) {K : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) LambdaField}
    (hr0 : ∀ j, K 0 j = 0) (hcl : ∀ c, K c (Fin.last (p + 1)) = 0) (c2 : IsCut K (1 + 1))
    (cp : IsCut K p) :
    Operators.blk (projOp (p + 1) K jtSeries) 0 0 (1 + 1) =
        N0m (coeff 1 jtSeries) (K 1 0) (K 1 1) ∧
      Operators.blk (projOp (p + 1) K jtSeries) p p (1 + 1) =
        Npm (coeff 1 jtSeries) (K 1 0) (K 1 1) (K ⟨p, by omega⟩ ⟨p, by omega⟩)
          (K (Fin.last (p + 1)) ⟨p, by omega⟩) ∧
      coeff 0 (boardW (p + 1) K jtSeries) = 1 ∧
      coeff 1 (boardW (p + 1) K jtSeries) =
        W1 (coeff 1 jtSeries) (K 1 0) (K 1 1) (K ⟨p, by omega⟩ ⟨p, by omega⟩)
          (K (Fin.last (p + 1)) ⟨p, by omega⟩) := by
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
  exact ⟨hN0, hNp, w0, w1⟩

/-- **`π (A - T)|_{R_0} = 0` at a width-one board** (`lem:admit-test`, the operator condition). -/
theorem hop_w1 (hp : 2 ≤ p) {K : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) LambdaField}
    (hr0 : ∀ j, K 0 j = 0) (hcl : ∀ c, K c (Fin.last (p + 1)) = 0) (c2 : IsCut K (1 + 1))
    (cp : IsCut K p) (ha10 : K 1 0 = 0) (hb10 : K (Fin.last (p + 1)) ⟨p, by omega⟩ = 0) :
    ∀ x, rhoRow 1 (boardW (p + 1) K jtSeries) ⬝ᵥ x = 0 →
      InKe 1 ((Operators.blk (projOp (p + 1) K jtSeries) 0 0 (1 + 1) -
        Operators.blk (projOp (p + 1) K jtSeries) p p (1 + 1)) *ᵥ x) := by
  obtain ⟨hN0, hNp, w0, w1⟩ := w1_heads hp hr0 hcl c2 cp
  intro x hx
  rw [hN0, hNp]
  simp only [rhoRow, dotProduct, Fin.sum_univ_two] at hx
  simp at hx
  have w0' : PowerSeries.constantCoeff (boardW (p + 1) K jtSeries) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact w0
  rw [w1, w0'] at hx
  refine ⟨((N0m (coeff 1 jtSeries) (K 1 0) (K 1 1) -
    Npm (coeff 1 jtSeries) (K 1 0) (K 1 1) (K ⟨p, by omega⟩ ⟨p, by omega⟩)
      (K (Fin.last (p + 1)) ⟨p, by omega⟩)) *ᵥ x) 0, ?_⟩
  funext i
  fin_cases i
  · simp [e0]
  · simp [e0, N0m, Npm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha10, hb10, W1] at hx ⊢
    linear_combination (K 1 1) * hx

/-- `hop_w1` for a board of span `m = p + 1`. -/
theorem hop_w1_gen {m p : ℕ} (hm : m = p + 1) (hp : 2 ≤ p)
    {K : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hr0 : ∀ j, K 0 j = 0) (hcl : ∀ c, K c (Fin.last m) = 0) (c2 : IsCut K (1 + 1))
    (cp : IsCut K p) (ha10 : K 1 0 = 0) (hb10 : ∀ h : p < m + 1, K (Fin.last m) ⟨p, h⟩ = 0) :
    ∀ x, rhoRow 1 (boardW m K jtSeries) ⬝ᵥ x = 0 →
      InKe 1 ((Operators.blk (projOp m K jtSeries) 0 0 (1 + 1) -
        Operators.blk (projOp m K jtSeries) p p (1 + 1)) *ᵥ x) := by
  subst hm
  exact hop_w1 hp hr0 hcl c2 cp ha10 (hb10 _)

end Hop

end SkewRestorationClock.Cell
