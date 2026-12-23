/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2B20Regular.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2B20X1
import SkewRestorationClock.Operators.HeadsRegular
import SkewRestorationClock.Operators.HeadsNeighborsBoth

/-!
# Regularity at the pole of the end heads and gauges of the `N = 20b` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "All end matrices are regular at `χ = 0`.  Their diagonal components
have span below `w`, and the exterior gauges have low denominators and unit heads."

At the mate `b20Mate` (`w = 2`; the pole is the letter `h_2`, `ι` any expansion at it) the end heads
at the windows `3` and `15` are doubly nonspanning, but both have the column `0` of the window
selected, so `head_regMat` (which needs the window selection to omit the column `0`) does not apply.
Their entries are the explicit values `L[3, 3] = 1`, `L[4, 5] = 1 / h_1`, `L[4, 3] = -L[4, 5] h_2`
(and the same at `15`), which are regular since `h_1` is a nonzero constant series at the pole of
`h_2`.  With the unit `U = 1 - L[1, 2] h_2 z + 0 z^2` regular, the gauges `Gl = M_{1/U}`,
`Gr = M_{h U}` and their inverses are regular.

* `b20Mate_end_regular`: the regularity inputs `rGl'`, `rGr'`, `rGl`, `rGr`, `rL1`, `rLk`, `rM` and
  the gauge identities `hGl`, `hGr` of `heads_eq_of_common_edge` at the plus read, `1 = 3` and
  `k = 15`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Cell Matrix PowerSeries

section Cell

open SkewRestorationClock.Windows

local notation "L20" => Prof.properPaddedInverse b20Mate

variable (ι : LambdaField →+* LaurentSeries KK) (c : KK)
  (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨2, by norm_num⟩ c p)

include hι in
theorem jt1_const : ∃ a : KK, a ≠ 0 ∧ ι (coeff 1 jtSeries) = HahnSeries.C a := by
  have e : coeff 1 jtSeries = algebraMap Lambda LambdaField (hh 1) := by
    simp [jtSeries, coeff_mk]
  have hv : (2 : ℕ+) ∉ (hh 1 : Lambda).vars := by
    have : (hh 1 : Lambda) = MvPolynomial.X (1 : ℕ+) := by
      have := hh_pnat (1 : ℕ+)
      simpa using this
    rw [this, MvPolynomial.vars_X, Finset.mem_singleton]
    decide
  have h0 : (hh 1 : Lambda) ≠ 0 := by
    have : (hh 1 : Lambda) = MvPolynomial.X (1 : ℕ+) := by
      have := hh_pnat (1 : ℕ+)
      simpa using this
    rw [this]; exact MvPolynomial.X_ne_zero _
  have hne := expand_free_ne_zero ⟨2, by norm_num⟩ c _ hv h0
  rw [expandHom_free ⟨2, by norm_num⟩ c _ hv] at hne
  refine ⟨toLexHom (letterHom (hh 1)), fun h => hne (by rw [h, map_zero]), ?_⟩
  rw [e, hι, expandHom_free ⟨2, by norm_num⟩ c _ hv]

include hι in
theorem regular_of_mul_h1 {x : LambdaField} (hx : x * coeff 1 jtSeries = 1) : Regular (ι x) := by
  obtain ⟨a, ha, h1⟩ := jt1_const ι c hι
  have : ι x * HahnSeries.C a = 1 := by rw [← h1, ← map_mul, hx, map_one]
  have e : ι x = HahnSeries.C a⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left this
  rw [e]
  exact ⟨PowerSeries.C a⁻¹, by simp⟩

end Cell

end SkewRestorationClock.Operators

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip SkewRestorationClock.Words Matrix
  PowerSeries

local notation "L20" => Prof.properPaddedInverse b20Mate

/-- The proper board of the mate has the cut at `d` when the flags have height `0` there. -/
theorem b20Mate_cut_of_hAt (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 20)
    (h : hAt (profRows b20Mate, profCols b20Mate) d = 0) : IsCut L20 d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic b20Mate hd1 (by rw [b20Mate_span]; omega) ?_
  have := hAt_eq_heightB b20Mate (fun h => by have := cols_pos _ h; omega)
    (profRows_zero_notMem _) (k := k) (by rw [b20Mate_span]; omega)
  show heightB b20Mate.cells k = 1
  omega

theorem b20Mate_cut15 : IsCut L20 15 :=
  b20Mate_cut_of_hAt 15 (by norm_num) (by norm_num) b20Mate_hAt.2.2.2.1

theorem b20Mate_cut16 : IsCut L20 16 :=
  b20Mate_cut_of_hAt 16 (by norm_num) (by norm_num) b20Mate_hAt.2.2.2.2.1

theorem b20Mate_diag_1515 : Operators.ext L20 15 15 = 1 := by
  have := left_diag_prof b20Mate (c := 15) (r := 15) (cut := 16) (by simp [b20Mate_cols])
    (by simp [b20Mate_rows]) (by norm_num) b20Mate_cut16 (by norm_num) (by
      intro i hi hne
      rw [b20Mate_rows] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega)
  simpa [coeff_zero_jt] using this

/-- **The left inverse identity at the column `16`, input `15`**:
`L[16, 15] h_0 + L[16, 17] h_2 = 0`. -/
theorem b20Mate_left_1615 :
    Operators.ext L20 16 15 + Operators.ext L20 16 17 * coeff 2 jtSeries = 0 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse b20Mate
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  obtain ⟨c4, hc4⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 16 := ⟨⟨16, by omega⟩, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 15 := ⟨⟨15, by omega⟩, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 15 := ⟨⟨15, by omega⟩, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ c : Fin (Prof.span b20Mate + 1), (c : ℕ) = 17 := ⟨⟨17, by omega⟩, rfl⟩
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
  · have e1 : Operators.ext L20 16 15 = L20 c4 r3 := by
      unfold Operators.ext
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> ext <;> simp [hc4, hr3]
    have e2 : Operators.ext L20 16 17 = L20 c4 r5 := by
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
    have hne3 : (i : ℕ) ≠ 15 := fun h => hi'.1 (Fin.ext (by rw [hr3]; exact h))
    have hne5 : (i : ℕ) ≠ 17 := fun h => hi'.2 (Fin.ext (by rw [hr5]; exact h))
    have hrows : (i : ℕ) ≤ 14 ∨ 18 ≤ (i : ℕ) := by
      rw [b20Mate_rows] at hiR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiR
      omega
    rcases hrows with h2 | h6
    · have : ¬ ((c3 : ℕ) ≤ (i : ℕ)) := by omega
      simp only [mulMat, Matrix.of_apply, if_neg this, mul_zero]
    · have := b20Mate_cuts.2.2.2.1 16 i (by norm_num) h6
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      have e : L20 c4 i = 0 := by
        have h' : (⟨16, by omega⟩ : Fin (Prof.span b20Mate + 1)) = c4 := Fin.ext (by simp [hc4])
        rw [← h']; simpa using this
      rw [e, zero_mul]
  · intro h; exact absurd hR3 h
  · intro h; exact absurd hR5 h

/-- The window block of `L` at `[15, 17]`. -/
theorem b20Mate_blkL15 (i j : Fin 3) : Operators.blk L20 15 15 (2 + 1) i j =
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then Operators.ext L20 15 15
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then Operators.ext L20 16 15
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then Operators.ext L20 16 17 else 0 := by
  simp only [Operators.blk, Matrix.of_apply]
  have r17 : (17 : ℕ) ∉ profCols b20Mate := by simp [b20Mate_cols]
  have c16 : (16 : ℕ) ∉ profRows b20Mate := by simp [b20Mate_rows]
  have z : Operators.ext L20 15 17 = 0 := b20Mate_cut16 15 17 (by norm_num) (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [ext_row_zero_prof b20Mate _ r17, ext_col_zero_prof b20Mate _ c16, z]

section Reg

open SkewRestorationClock.Operators

variable (ι : LambdaField →+* LaurentSeries KK) (c : KK)
  (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨2, by norm_num⟩ c p)

include hι

theorem b20Mate_entries_regular :
    Regular (ι (Operators.ext L20 4 5)) ∧ Regular (ι (Operators.ext L20 4 3)) ∧
    Regular (ι (Operators.ext L20 1 2)) ∧ Regular (ι (Operators.ext L20 16 17)) ∧
    Regular (ι (Operators.ext L20 16 15)) := by
  have r45 := regular_of_mul_h1 ι c hι b20Mate_diag_45
  have r12 := regular_of_mul_h1 ι c hι b20Mate_diag_12
  have r1617 := regular_of_mul_h1 ι c hι b20Mate_diag_1617
  have h2 := regular_jt_coeff ι ⟨2, by norm_num⟩ c hι 2
  refine ⟨r45, ?_, r12, r1617, ?_⟩
  · have e : Operators.ext L20 4 3 =
        -(Operators.ext L20 4 5 * coeff 2 jtSeries) := by
      linear_combination b20Mate_left_43
    rw [e, map_neg, map_mul]
    exact neg_mem (Regular.mul r45 h2)
  · have e : Operators.ext L20 16 15 =
        -(Operators.ext L20 16 17 * coeff 2 jtSeries) := by
      linear_combination b20Mate_left_1615
    rw [e, map_neg, map_mul]
    exact neg_mem (Regular.mul r1617 h2)

theorem b20Mate_blk3_regMat : RegMat ι (Operators.blk L20 3 3 (2 + 1)) := by
  obtain ⟨r45, r43, -, -, -⟩ := b20Mate_entries_regular ι c hι
  intro i j
  rw [b20Mate_blkL3]
  split_ifs
  · rw [b20Mate_diag_33]; exact isReg_of_regular (by rw [map_one]; exact one_mem _)
  · exact isReg_of_regular r43
  · exact isReg_of_regular r45
  · rw [map_zero]; exact IsReg.zero

theorem b20Mate_blk15_regMat : RegMat ι (Operators.blk L20 15 15 (2 + 1)) := by
  obtain ⟨-, -, -, r1617, r1615⟩ := b20Mate_entries_regular ι c hι
  intro i j
  rw [b20Mate_blkL15]
  split_ifs
  · rw [b20Mate_diag_1515]; exact isReg_of_regular (by rw [map_one]; exact one_mem _)
  · exact isReg_of_regular r1615
  · exact isReg_of_regular r1617
  · rw [map_zero]; exact IsReg.zero

theorem b20Mate_unit_regular :
    ∀ n ≤ 2, Regular (ι (coeff n (unitU (Prof.span b20Mate) L20 jtSeries))) := by
  obtain ⟨-, -, r12, -, -⟩ := b20Mate_entries_regular ι c hι
  have h2 := regular_jt_coeff ι ⟨2, by norm_num⟩ c hι 2
  obtain ⟨u1, u2⟩ := b20Mate_U_coeffs
  intro n hn
  interval_cases n
  · rw [unit_const_one b20Mate, map_one]; exact one_mem _
  · rw [u1, map_neg, map_mul]; exact neg_mem (Regular.mul r12 h2)
  · rw [u2, map_zero]; exact zero_mem _

/-- **The regularity inputs of `heads_eq_of_common_edge` at the plus read of the mate `b20Mate`,
end heads `1` (window `3`) and `k` (window `15`)**: the gauges `Gl = M_{1/U}`, `Gr = M_{h U}` and
their inverses, the two end blocks of `L` and the square are regular at the pole of `h_2`, and
the gauge identities hold. -/
theorem b20Mate_end_regular :
    RegMat ι (mulMat 2 (unitU (Prof.span b20Mate) L20 jtSeries)⁻¹) ∧
    RegMat ι (mulMat 2 (jtSeries * unitU (Prof.span b20Mate) L20 jtSeries)) ∧
    RegMat ι (mulMat 2 (unitU (Prof.span b20Mate) L20 jtSeries)) ∧
    RegMat ι (mulMat 2 (jtSeries * unitU (Prof.span b20Mate) L20 jtSeries)⁻¹) ∧
    mulMat 2 (unitU (Prof.span b20Mate) L20 jtSeries) *
      mulMat 2 (unitU (Prof.span b20Mate) L20 jtSeries)⁻¹ = 1 ∧
    mulMat 2 (jtSeries * unitU (Prof.span b20Mate) L20 jtSeries) *
      mulMat 2 (jtSeries * unitU (Prof.span b20Mate) L20 jtSeries)⁻¹ = 1 ∧
    RegMat ι (Operators.blk L20 3 3 (2 + 1)) ∧ RegMat ι (Operators.blk L20 15 15 (2 + 1)) ∧
    RegMat ι (mulMat 2 jtSeries) := by
  set U := unitU (Prof.span b20Mate) L20 jtSeries with hU
  have hU1 : constantCoeff U = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact unit_const_one b20Mate
  have hUr := b20Mate_unit_regular ι c hι
  obtain ⟨hUi, hHU⟩ := gauge_coeff_regular hU1 hUr c ⟨2, by norm_num⟩ hι
  have hHU1 : constantCoeff (jtSeries * U) = 1 := by
    rw [map_mul, hU1, constantCoeff_jtSeries, one_mul]
  have hHUi := regular_inv_coeff_le ι (jtSeries * U) hHU1 2 hHU
  have n1 : constantCoeff U ≠ 0 := by rw [hU1]; exact one_ne_zero
  have n2 : constantCoeff (jtSeries * U) ≠ 0 := by rw [hHU1]; exact one_ne_zero
  refine ⟨regMat_mulMat fun n hn => isReg_of_regular (hUi n hn),
    regMat_mulMat fun n hn => isReg_of_regular (hHU n hn),
    regMat_mulMat fun n hn => isReg_of_regular (hUr n hn),
    regMat_mulMat fun n hn => isReg_of_regular (hHUi n hn), ?_, ?_,
    b20Mate_blk3_regMat ι c hι, b20Mate_blk15_regMat ι c hι,
    regMat_mulMat fun n hn => isReg_of_regular (regular_jt_coeff ι ⟨2, by norm_num⟩ c hι n)⟩
  · rw [← mulMat_mul, PowerSeries.mul_inv_cancel U n1, mulMat_one]
  · rw [← mulMat_mul, PowerSeries.mul_inv_cancel _ n2, mulMat_one]

end Reg

/-- **Non-vacuity of `b20Mate_end_regular`**: an expansion `ι` at the pole of `h_2` exists
(`exists_expansion_hom`), so the regularity statement holds for an actual `ι`. -/
theorem b20Mate_end_regular_exists :
    ∃ (ι : LambdaField →+* LaurentSeries KK) (c : KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨2, by norm_num⟩ c p) ∧
      RegMat ι (Operators.blk L20 3 3 (2 + 1)) ∧ RegMat ι (Operators.blk L20 15 15 (2 + 1)) ∧
      RegMat ι (mulMat 2 (unitU (Prof.span b20Mate) L20 jtSeries)⁻¹) ∧
      RegMat ι (mulMat 2 (jtSeries * unitU (Prof.span b20Mate) L20 jtSeries)) := by
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) (⟨2, by norm_num⟩ : ℕ+) 0
  obtain ⟨h1, h2, -, -, -, -, h3, h4, -⟩ := b20Mate_end_regular ι 0 hι
  exact ⟨ι, 0, hι, h3, h4, h1, h2⟩

end SkewRestorationClock.Cell
