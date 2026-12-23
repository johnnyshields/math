/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2B20X1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2B20Diff

/-!
# `X_1 = 0` at the first head of the `N = 20b` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

At the mate `b20Mate` (`p = 3`, `w = 2`) the proper padded inverse `L` has, in the windows `[3, 5]`
and `[0, 2]`, the entries `L[3, 3] = 1`, `L[4, 3]`, `L[4, 5]` and `L[1, 2]`, with
`L[4, 5] h_1 = 1`, `L[1, 2] h_1 = 1`, `L[4, 3] + L[4, 5] h_2 = 0` (left inverse identities; the cuts
at `3`, `4` and `6`).  The unit is `U = 1 - L[1, 2] h_2 z + 0 z^2 + ...`, and the two head blocks
`M_{1/U} L[s, s] M_{h U}` differ by a first row.

* `b20Mate_x1_zero`: `B_1^+ - A_+ = e ⊗ (B_1^+)_0`, i.e. `X_1 = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

local notation "L20" => Prof.properPaddedInverse b20Mate

theorem coeff_zero_jt : coeff 0 (jtSeries : PowerSeries LambdaField) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]

/-- The window block of `L` at `[3, 5]`. -/
theorem b20Mate_blkL3 (i j : Fin 3) : Operators.blk L20 3 3 (2 + 1) i j =
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then Operators.ext L20 3 3
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then Operators.ext L20 4 3
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then Operators.ext L20 4 5 else 0 := by
  have hc := b20Mate_cuts
  simp only [Operators.blk, Matrix.of_apply]
  have r5 : (5 : ℕ) ∉ profCols b20Mate := by simp [b20Mate_cols]
  have c4 : (4 : ℕ) ∉ profRows b20Mate := by simp [b20Mate_rows]
  have z35 : Operators.ext L20 3 5 = 0 := hc.2.1 3 5 (by norm_num) (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [ext_row_zero_prof b20Mate _ r5, ext_col_zero_prof b20Mate _ c4, z35]

/-- The window block of `L` at `[0, 2]`. -/
theorem b20Mate_blkL0 (i j : Fin 3) : Operators.blk L20 0 0 (2 + 1) i j =
    if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then Operators.ext L20 1 2 else 0 := by
  simp only [Operators.blk, Matrix.of_apply]
  have r0 : (0 : ℕ) ∉ profCols b20Mate := zero_notMem_cols b20Mate
  have r2 : (2 : ℕ) ∉ profCols b20Mate := by simp [b20Mate_cols]
  have c0 : (0 : ℕ) ∉ profRows b20Mate := by simp [b20Mate_rows]
  have c1 : (1 : ℕ) ∉ profRows b20Mate := by simp [b20Mate_rows]
  fin_cases i <;> fin_cases j <;>
    simp [ext_row_zero_prof b20Mate _ r0, ext_row_zero_prof b20Mate _ r2,
      ext_col_zero_prof b20Mate _ c0, ext_col_zero_prof b20Mate _ c1]

theorem b20Mate_diag_33 : Operators.ext L20 3 3 = 1 := by
  have := left_diag_prof b20Mate (c := 3) (r := 3) (cut := 4) (by simp [b20Mate_cols])
    (by simp [b20Mate_rows]) (by norm_num) b20Mate_cuts.2.1 (by norm_num) (by
      intro i hi hne
      rw [b20Mate_rows] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega)
  simpa [coeff_zero_jt] using this

theorem b20Mate_diag_12 : Operators.ext L20 1 2 * coeff 1 jtSeries = 1 := by
  have := left_diag_prof b20Mate (c := 1) (r := 2) (cut := 3) (by simp [b20Mate_cols])
    (by simp [b20Mate_rows]) (by norm_num) b20Mate_cuts.1 (by norm_num) (by
      intro i hi hne
      rw [b20Mate_rows] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega)
  simpa using this

/-- **The left inverse identity at the column `4`, input `3`**: `L[4, 3] h_0 + L[4, 5] h_2 = 0`. -/
theorem b20Mate_left_43 :
    Operators.ext L20 4 3 + Operators.ext L20 4 5 * coeff 2 jtSeries = 0 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  obtain ⟨c4, hc4⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 4 := ⟨⟨4, by omega⟩, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 3 := ⟨⟨3, by omega⟩, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 3 := ⟨⟨3, by omega⟩, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 5 := ⟨⟨5, by omega⟩, rfl⟩
  have hC4 : c4 ∈ Finset.univ.image (Prof.properCol b20Mate) :=
    (memC_prof b20Mate c4).2 (by rw [hc4]; simp [b20Mate_cols])
  have hC3 : c3 ∈ Finset.univ.image (Prof.properCol b20Mate) :=
    (memC_prof b20Mate c3).2 (by rw [hc3]; simp [b20Mate_cols])
  have hR3 : r3 ∈ Finset.univ.image (Prof.properRow b20Mate) :=
    (memR_prof b20Mate r3).2 (by rw [hr3]; simp [b20Mate_rows])
  have hR5 : r5 ∈ Finset.univ.image (Prof.properRow b20Mate) :=
    (memR_prof b20Mate r5).2 (by rw [hr5]; simp [b20Mate_rows])
  have key := hL.left c4 hC4 c3 hC3
  have hne : c4 ≠ c3 := fun h => by rw [h] at hc4; omega
  have h35 : r3 ≠ r5 := fun h => by rw [h] at hr3; omega
  rw [if_neg hne, Finset.sum_eq_add r3 r5 h35] at key
  · have e1 : Operators.ext L20 4 3 = L20 c4 r3 := by
      unfold Operators.ext
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> ext <;> simp [hc4, hr3]
    have e2 : Operators.ext L20 4 5 = L20 c4 r5 := by
      unfold Operators.ext
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> ext <;> simp [hc4, hr5]
    have m1 : mulMat (Prof.span b20Mate) jtSeries r3 c3 = 1 := by
      simp only [mulMat, Matrix.of_apply]
      rw [if_pos (by omega)]
      have : (r3 : ℕ) - (c3 : ℕ) = 0 := by omega
      rw [this, coeff_zero_jt]
    have m2 : mulMat (Prof.span b20Mate) jtSeries r5 c3 = coeff 2 jtSeries := by
      simp only [mulMat, Matrix.of_apply]
      rw [if_pos (by omega)]
      have : (r5 : ℕ) - (c3 : ℕ) = 2 := by omega
      rw [this]
    rw [m1, m2] at key
    rw [e1, e2]; linear_combination key
  · intro i hi hi'
    have hiR := (memR_prof b20Mate i).1 hi
    have hne3 : (i : ℕ) ≠ 3 := fun h => hi'.1 (Fin.ext (by rw [hr3]; exact h))
    have hne5 : (i : ℕ) ≠ 5 := fun h => hi'.2 (Fin.ext (by rw [hr5]; exact h))
    have hrows : (i : ℕ) = 2 ∨ 6 ≤ (i : ℕ) := by
      rw [b20Mate_rows] at hiR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiR
      omega
    rcases hrows with h2 | h6
    · have : ¬ ((c3 : ℕ) ≤ (i : ℕ)) := by omega
      simp only [mulMat, Matrix.of_apply, if_neg this, mul_zero]
    · have := b20Mate_cuts.2.2.1 4 i (by norm_num) h6
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      have e : L20 c4 i = 0 := by
        have h' : (⟨4, by omega⟩ : Fin (Prof.span b20Mate + 1)) = c4 := Fin.ext (by simp [hc4])
        rw [← h']; simpa using this
      rw [e, zero_mul]
  · intro h; exact absurd hR3 h
  · intro h; exact absurd hR5 h

theorem unitU_coeff_eq_prof {n : ℕ} (P : Profile n) (k : ℕ) (hk : k < Prof.span P + 1) :
    coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      (if k = 0 then 1 else 0) - ∑ j : Fin (Prof.span P + 1),
        Prof.properPaddedInverse P ⟨k, hk⟩ j * coeff (j : ℕ) jtSeries := by
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ hk]
  simp [Matrix.mulVec, dotProduct]

/-- **The unit of the mate board**: `U = 1 - L[1, 2] h_2 z + 0 z^2 + ...`. -/
theorem b20Mate_U_coeffs :
    coeff 1 (unitU (Prof.span b20Mate) L20 jtSeries) =
      -(Operators.ext L20 1 2 * coeff 2 jtSeries) ∧
    coeff 2 (unitU (Prof.span b20Mate) L20 jtSeries) = 0 := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have c3 := b20Mate_cuts.1
  constructor
  · rw [unitU_coeff_eq_prof b20Mate 1 (by omega)]
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (Prof.span b20Mate + 1))]
    · have e : L20 ⟨1, by omega⟩ ⟨2, by omega⟩ = Operators.ext L20 1 2 := by
        simp only [Operators.ext]; rw [dif_pos ⟨by omega, by omega⟩]
      simp [e]
    · intro j _ hj
      by_cases hjR : (j : ℕ) ∈ profRows b20Mate
      · have h5 : 3 ≤ (j : ℕ) := by
          have h2 : (j : ℕ) ≠ 2 := fun h => hj (Fin.ext h)
          rw [b20Mate_rows] at hjR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjR
          omega
        have := c3 1 j (by norm_num) h5
        simp only [Operators.ext] at this
        rw [dif_pos ⟨by omega, j.2⟩] at this
        rw [show L20 ⟨1, by omega⟩ j = 0 from by simpa using this, zero_mul]
      · have := ext_col_zero_prof b20Mate 1 hjR
        simp only [Operators.ext] at this
        rw [dif_pos ⟨by omega, j.2⟩] at this
        rw [show L20 ⟨1, by omega⟩ j = 0 from by simpa using this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [unitU_coeff_eq_prof b20Mate 2 (by omega)]
    have : ∀ j : Fin (Prof.span b20Mate + 1), L20 ⟨2, by omega⟩ j * coeff (j : ℕ) jtSeries = 0 := by
      intro j
      have h := ext_row_zero_prof b20Mate (k := 2) j (by simp [b20Mate_cols])
      simp only [Operators.ext] at h
      rw [dif_pos ⟨by omega, j.2⟩] at h
      rw [show L20 ⟨2, by omega⟩ j = 0 from by simpa using h, zero_mul]
    rw [Finset.sum_eq_zero fun j _ => this j]
    norm_num

/-- The inverse of a series of constant term `1` through degree `2`. -/
theorem inv_coeffs_of {U : PowerSeries LambdaField} (u0 : coeff 0 U = 1) (u2 : coeff 2 U = 0) :
    coeff 0 U⁻¹ = 1 ∧ coeff 1 U⁻¹ = -coeff 1 U ∧ coeff 2 U⁻¹ = coeff 1 U * coeff 1 U := by
  have hcc : constantCoeff U = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact u0
  have hinv : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U (by rw [hcc]; exact one_ne_zero)
  have e1 := congrArg (coeff 1) hinv
  have e2 := congrArg (coeff 2) hinv
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e1 e2
  norm_num at e1 e2
  rw [hcc] at e1 e2
  rw [u2] at e2
  simp only [inv_one, one_mul, mul_one, mul_zero, add_zero] at e1 e2
  have i0 : coeff 0 U⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hcc, inv_one]
  have h1 : coeff 1 U⁻¹ = -coeff 1 U := by linear_combination e1
  refine ⟨i0, h1, ?_⟩
  rw [h1] at e2
  linear_combination e2

/-- **`X_1 = 0` at the first internal head of the `N = 20b` mate**: the plus heads at the windows
`3` and `0` differ by a first row. -/
theorem b20Mate_x1_zero :
    Operators.blk (projOp (Prof.span b20Mate) L20 jtSeries) 3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span b20Mate) L20 jtSeries) 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
        (Operators.blk (projOp (Prof.span b20Mate) L20 jtSeries) 3 3 (2 + 1) 0) := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  obtain ⟨u1, u2⟩ := b20Mate_U_coeffs
  have u0 := unit_const_one b20Mate
  obtain ⟨i0, i1, i2⟩ := inv_coeffs_of u0 u2
  have d33 := b20Mate_diag_33
  have d45 := b20Mate_diag_45
  have d12 := b20Mate_diag_12
  have l43 := b20Mate_left_43
  set U := unitU (Prof.span b20Mate) L20 jtSeries with hU
  have c3 := b20Mate_cuts.1
  have c6 : IsCut L20 (3 + (2 + 1)) := b20Mate_cuts.2.2.1
  have c3' : IsCut L20 (0 + (2 + 1)) := b20Mate_cuts.1
  have hB := blk_projOpOf L20 jtSeries U (a := 3) (w := 2) (by omega) c3 c6
  have hA := blk_projOpOf L20 jtSeries U (a := 0) (w := 2) (by omega) (isCut_zero _) c3'
  have hB' : Operators.blk (projOp (Prof.span b20Mate) L20 jtSeries) 3 3 (2 + 1) =
      mulMat 2 U⁻¹ * Operators.blk L20 3 3 (2 + 1) * mulMat 2 (jtSeries * U) := hB
  have hA' : Operators.blk (projOp (Prof.span b20Mate) L20 jtSeries) 0 0 (2 + 1) =
      mulMat 2 U⁻¹ * Operators.blk L20 0 0 (2 + 1) * mulMat 2 (jtSeries * U) := hA
  have g0 : coeff 0 (jtSeries * U) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_jtSeries,
      ← coeff_zero_eq_constantCoeff_apply, u0, one_mul]
  have e12 : Operators.ext L20 4 5 = Operators.ext L20 1 2 := by
    have h1 : Operators.ext L20 4 5 * coeff 1 jtSeries = Operators.ext L20 1 2 * coeff 1 jtSeries :=
      d45.trans d12.symm
    have hh1 : coeff 1 (jtSeries : PowerSeries LambdaField) ≠ 0 := right_ne_zero_of_mul_eq_one d45
    exact mul_right_cancel₀ hh1 h1
  rw [hB', hA']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mulMat, b20Mate_blkL3, b20Mate_blkL0,
      Matrix.vecMulVec, coeffVec, i0, i1, i2, g0, d33, u1, Matrix.sub_apply] <;>
    first | done | grind

end SkewRestorationClock.Cell
