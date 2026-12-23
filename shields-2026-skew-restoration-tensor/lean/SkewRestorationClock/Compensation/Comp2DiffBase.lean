/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2DiffBase.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N17Unique

/-!
# Entries of a head block of a proper board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

For a profile `P` with the cuts of its proper padded inverse `L` at the window `[3, 5]`, and a unit
`U` of constant term `1`, the head block `B = M_{1/U} L[3, 3] M_{h U}` has the three upper entries

* `B[0, 1] = L[3, 4] + L[3, 5] (h U)_1`,
* `B[0, 2] = L[3, 5]`,
* `B[1, 2] = L[4, 5] + (1/U)_1 L[3, 5]`

(`projBlk_entries`), and a diagonal entry of `L` is a reciprocal coefficient of `h`
(`left_diag_prof`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

section Generic

variable {n : ℕ} (P : Profile n)

theorem memC_prof (k : Fin (Prof.span P + 1)) :
    k ∈ Finset.univ.image (Prof.properCol P) ↔ (k : ℕ) ∈ profCols P :=
  (mem_image_col P k).trans (mem_profCols_iff P k).symm

theorem memR_prof (k : Fin (Prof.span P + 1)) :
    k ∈ Finset.univ.image (Prof.properRow P) ↔ (k : ℕ) ∈ profRows P :=
  (mem_image_row P k).trans (mem_profRows_iff P k).symm

theorem ext_col_zero_prof (k : ℕ) {l : ℕ} (hl : l ∉ profRows P) :
    Operators.ext (Prof.properPaddedInverse P) k l = 0 := by
  unfold Operators.ext
  split_ifs with h
  · exact (Prof.isPaddedInverse_properPaddedInverse P).col_eq_zero _ _
      (fun hm => hl ((memR_prof P _).1 hm))
  · rfl

theorem ext_row_zero_prof {k : ℕ} (l : ℕ) (hk : k ∉ profCols P) :
    Operators.ext (Prof.properPaddedInverse P) k l = 0 := by
  unfold Operators.ext
  split_ifs with h
  · exact (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero _
      (fun hm => hk ((memC_prof P _).1 hm)) _
  · rfl

/-- **A diagonal entry of the padded inverse**: `L[c, r] h_{r - c} = 1` when the column `c` meets
only the row `r` below the cut. -/
theorem left_diag_prof {c r cut : ℕ} (hc : c ∈ profCols P) (hr : r ∈ profRows P)
    (hcr : c ≤ r) (hcut : IsCut (Prof.properPaddedInverse P) cut) (hck : c < cut)
    (hlow : ∀ i ∈ profRows P, i ≠ r → i < c ∨ cut ≤ i) :
    Operators.ext (Prof.properPaddedInverse P) c r * coeff (r - c) jtSeries = 1 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hcl := cols_lt_span P hc
  have hrl := rows_lt_span P hr
  set cF : Fin (Prof.span P + 1) := ⟨c, by omega⟩ with hcF
  set rF : Fin (Prof.span P + 1) := ⟨r, by omega⟩ with hrF
  have hcC : cF ∈ Finset.univ.image (Prof.properCol P) := (memC_prof P cF).2 hc
  have hrI : rF ∈ Finset.univ.image (Prof.properRow P) := (memR_prof P rF).2 hr
  have key := hL.left cF hcC cF hcC
  rw [if_pos rfl, Finset.sum_eq_single rF] at key
  · have e1 : Operators.ext (Prof.properPaddedInverse P) c r =
        Prof.properPaddedInverse P cF rF := by
      unfold Operators.ext
      rw [dif_pos ⟨by omega, by omega⟩]
    have e2 : mulMat (Prof.span P) jtSeries rF cF = coeff (r - c) jtSeries := by
      simp only [mulMat, Matrix.of_apply, hrF, hcF]
      rw [if_pos hcr]
    rw [e1, ← e2]; exact key
  · intro i hiI hir
    have hiR := (memR_prof P i).1 hiI
    have hne : (i : ℕ) ≠ r := fun h => hir (Fin.ext (by simpa [hrF] using h))
    rcases hlow i hiR hne with h | h
    · have : ¬ (cF : ℕ) ≤ (i : ℕ) := by simp [hcF]; omega
      simp only [mulMat, Matrix.of_apply, if_neg this, mul_zero]
    · have := hcut c i hck h
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      simp only [mul_eq_zero]
      left; simpa using this
  · intro h; exact absurd hrI h

end Generic

/-- **The three upper entries of a head block** `M_{1/U} L[3, 3] M_{h U}` when `U` has constant
term `1`. -/
theorem projBlk_entries {m : ℕ} (Lx : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hw : 3 + (2 + 1) ≤ m + 1) (c1 : IsCut Lx 3) (c2 : IsCut Lx (3 + (2 + 1)))
    (u0 : coeff 0 (unitU m Lx jtSeries) = 1) :
    Operators.blk (projOp m Lx jtSeries) 3 3 (2 + 1) 0 1 =
      Operators.blk Lx 3 3 (2 + 1) 0 1 + Operators.blk Lx 3 3 (2 + 1) 0 2 *
        coeff 1 (jtSeries * unitU m Lx jtSeries) ∧
    Operators.blk (projOp m Lx jtSeries) 3 3 (2 + 1) 0 2 = Operators.blk Lx 3 3 (2 + 1) 0 2 ∧
    Operators.blk (projOp m Lx jtSeries) 3 3 (2 + 1) 1 2 =
      Operators.blk Lx 3 3 (2 + 1) 1 2 +
        coeff 1 (unitU m Lx jtSeries)⁻¹ * Operators.blk Lx 3 3 (2 + 1) 0 2 := by
  set U := unitU m Lx jtSeries with hU
  have hB := blk_projOpOf Lx jtSeries U (a := 3) (w := 2) hw c1 c2
  have hB' : Operators.blk (projOp m Lx jtSeries) 3 3 (2 + 1) =
      mulMat 2 U⁻¹ * Operators.blk Lx 3 3 (2 + 1) * mulMat 2 (jtSeries * U) := hB
  have hcc : constantCoeff U = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact u0
  have i0 : coeff 0 U⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hcc, inv_one]
  have g0 : coeff 0 (jtSeries * U) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hcc, constantCoeff_jtSeries, one_mul]
  rw [hB']
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [Matrix.mul_apply, Fin.sum_univ_three, mulMat, i0, g0] <;> ring


end SkewRestorationClock.Cell
