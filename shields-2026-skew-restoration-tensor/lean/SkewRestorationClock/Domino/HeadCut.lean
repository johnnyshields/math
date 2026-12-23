/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeadCut.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyReach

/-!
# The head cut for the least active row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`): "By the head cut either \(\ell\le w\) or \(w<x\)."

* `indOp_cut_zero`: the `t = 0` matrix of an individual operator vanishes at a row `≤ w` and a
  column `> w`, since it is the `t = 0` inverse between lower triangular Toeplitz gauges.
* `lemHeadCut_of`: for the least positive active row `x`, `x ≤ w` forces `h + x ≤ w`: otherwise
  the row `x`, column `x + h` entry of `Z` (that is, `θ_x`) is cut.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem indOp_cut_zero {w : ℕ} {S : AnyStrip LambdaField p jtSeries}
    (S₁ S₂ : AnyStrip LambdaField p jtSeries)
    (hS : HeadData w S) {x y : Fin p} (hx : (x : ℕ) ≤ w) (hy : w < (y : ℕ)) :
    constM (indOp S S₁ S₂) x y = 0 := by
  have hA := isLower_toep (p := p) (S.û)⁻¹
  have hB := isLower_mul (isLower_toep (p := p) (jtSeries * S.û))
    (isLower_toep (p := p) (normW S₁ S₂)⁻¹)
  rw [constM_indOp, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < (y : ℕ)
  · rw [hB k y (Fin.lt_def.mpr hk), mul_zero]
  · have : (toep p (S.û)⁻¹ * constM S.L) x k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : x < j
      · rw [hA x j hj, zero_mul]
      · rw [L0_cut_zero hS (x := j) (y := k) (by have := Fin.not_lt.mp hj; have := Fin.le_def.mp this; omega)
          (by omega), mul_zero]
    rw [this, zero_mul]

/-- **The head cut for the least positive active row.** -/
theorem lemHeadCut_of : LemHeadCut := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hs := ctx.setting
  have hsh := hs.shift
  obtain ⟨hxact, -⟩ := hs.least
  obtain ⟨hqx, hxh⟩ := hsh.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  by_contra hcon
  push Not at hcon
  obtain ⟨hl, hxw⟩ := hcon
  have hHD := strip_headDataS ctx.toShift
  have hθ := hxact.2.2
  unfold theta at hθ
  rw [if_pos hqx] at hθ
  rw [sLevel_neg _ (by omega : h ≤ h + x) (by omega)] at hθ
  have e : (⟨h + x - h, by omega⟩ : Fin p) = ⟨x, by omega⟩ := Fin.ext (by simp only; omega)
  rw [e] at hθ
  apply hθ
  have h0 : constM (redMat S₁ S₂ S₃) ⟨x, by omega⟩ ⟨h + x, by omega⟩ = 0 := by
    rw [redMat_eq]
    have : constM (indOp S₁ S₁ S₂ - indOp S₃ S₁ S₂) ⟨x, by omega⟩ ⟨h + x, by omega⟩ =
        constM (indOp S₁ S₁ S₂) ⟨x, by omega⟩ ⟨h + x, by omega⟩ -
          constM (indOp S₃ S₁ S₂) ⟨x, by omega⟩ ⟨h + x, by omega⟩ := rfl
    rw [this, indOp_cut_zero (S := S₁) S₁ S₂ hHD.1 (by simp only; omega) (by simp only; omega),
      indOp_cut_zero (S := S₃) S₁ S₂ hHD.2.2.1 (by simp only; omega) (by simp only; omega),
      sub_zero]
  exact h0

end SkewRestorationClock.Domino
