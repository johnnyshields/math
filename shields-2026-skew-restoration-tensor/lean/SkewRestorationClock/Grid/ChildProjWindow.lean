/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChildProjWindow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CompInvBoard
import SkewRestorationClock.Cell.CompUnitLink

/-!
# The projection of a component in the frame of the mate is its own proper projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`) and «Whole components and the two end windows» (`lem:windows`).

For a component `[g, y]`, `y = g + S`, of a board `L`, `childProj L g y` is supported on `[g, y]²`
(`childProj_left_zero`, `childProj_right_zero`), and its window `[g, y]` is the projection
`projOp S (blk (compInv L g y) g g (S + 1))` of the local board (`blk_childProj_eq`): the cuts of
`compInv` at `g` and `y + 1` isolate the window, and `compU` is the unit of the local board through
degree `S` (`compU_eq_unitU_block`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Cell Matrix PowerSeries Finset

section Child

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

theorem childProj_apply (x z : Fin (m + 1)) :
    childProj L g y x z =
      ∑ b, (∑ a, mulMat m (compU jtSeries L g y)⁻¹ x a * compInv L g y a b) *
        mulMat m (jtSeries * compU jtSeries L g y) b z := by
  unfold childProj projOpOf
  simp only [Matrix.mul_apply]

theorem childProj_left_zero {x z : ℕ} (hx : x < g) :
    Operators.ext (childProj L g y) x z = 0 := by
  by_cases hxm : x < m + 1
  · by_cases hzm : z < m + 1
    · rw [Operators.ext_fin (childProj L g y) ⟨x, hxm⟩ ⟨z, hzm⟩, childProj_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ∑ a, mulMat m (compU jtSeries L g y)⁻¹ ⟨x, hxm⟩ a * compInv L g y a b = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : (a : ℕ) ≤ x
        · rw [compInv_apply_of_not_mem_left (c := a) (by
            intro hm
            have := Finset.mem_Icc.mp hm
            rw [Fin.le_def] at this
            omega), mul_zero]
        · simp [mulMat_apply, ha]
      rw [this, zero_mul]
    · simp [Operators.ext, hzm]
  · simp [Operators.ext, hxm]

theorem childProj_right_zero {x z : ℕ} (hz : (y : ℕ) < z) :
    Operators.ext (childProj L g y) x z = 0 := by
  by_cases hxm : x < m + 1
  · by_cases hzm : z < m + 1
    · rw [Operators.ext_fin (childProj L g y) ⟨x, hxm⟩ ⟨z, hzm⟩, childProj_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : z ≤ (b : ℕ)
      · have : ∑ a, mulMat m (compU jtSeries L g y)⁻¹ ⟨x, hxm⟩ a * compInv L g y a b = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [compInv_apply_of_not_mem_right (i := b) (by
            intro hm
            have := Finset.mem_Icc.mp hm
            rw [Fin.le_def] at this
            omega), mul_zero]
        rw [this, zero_mul]
      · simp [mulMat_apply, hb]
    · simp [Operators.ext, hzm]
  · simp [Operators.ext, hxm]

/-- **The window of `childProj` is the projection of the local board.** -/
theorem blk_childProj_eq {S : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (hyS : (y : ℕ) = g + S) :
    Operators.blk (childProj L g y) g g (S + 1) =
      projOp S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries := by
  have hym := y.2
  have hw : (g : ℕ) + (S + 1) ≤ m + 1 := by omega
  have hcR : IsCut (compInv L g y) (g + (S + 1)) := by
    have := compInv_isCut_right L g y
    rwa [show (g : ℕ) + (S + 1) = (y : ℕ) + 1 by omega]
  have hb := blk_projOpOf (compInv L g y) jtSeries (compU jtSeries L g y) hw
    (compInv_isCut_left L g y) hcR
  unfold childProj
  rw [hb]
  unfold projOp projOpOf
  have hcU : ∀ k, k ≤ S → coeff k (compU jtSeries L g y) =
      coeff k (unitU S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries) :=
    fun k hk => compU_eq_unitU_block comp hyS k hk
  have hc1 : constantCoeff (compU jtSeries L g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero comp]; exact one_ne_zero
  have hunit : constantCoeff (unitU S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hcU 0 (Nat.zero_le _), coeff_zero_eq_constantCoeff_apply]
    exact hc1
  have e1 : mulMat S (compU jtSeries L g y)⁻¹ =
      mulMat S (unitU S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries)⁻¹ :=
    mulMat_congr (fun n hn => Domino.coeff_inv_congr hc1 hunit hcU hn)
  have e2 : mulMat S (jtSeries * compU jtSeries L g y) =
      mulMat S (jtSeries * unitU S (Operators.blk (compInv L g y) g g (S + 1)) jtSeries) := by
    refine mulMat_congr (fun n hn => ?_)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [hcU q.2 (by omega)]
  rw [e1, e2]

end Child

end SkewRestorationClock.Grid
