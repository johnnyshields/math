-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ProfileMem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ProfileMem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ProfileMem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BlockInvMem
import SkewRibbonRecognition.Cofaces.CoherentLeft
import SkewRibbonRecognition.Cofaces.NeutralInterfaces

/-!
# The coface coefficients lie in the letter field below the top

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`) over the coherent letters: for a profile `P`
with top row `N`, the numerator coefficient `P_a`, `a < N`, and the correction coefficient `Z_d`,
`d ≥ 0`, are rational functions of the letters `h_1, …, h_{N-1}`, so they lie in
`letterField N`.

* `cofacePcoh_mem`, `cofaceQcoh_mem`, `cofaceZ_mem`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section

variable {n : ℕ} (P : Profile n) {N : ℕ} (hN : P.xi 0 = (N : ℤ))
include hN

theorem properRows_lt_top (i : Fin n) : properRows P i < N := by
  have := P.xi_strictAnti (Fin.succ_pos i)
  simp only [properRows]; omega

theorem properMatrix_mem (i j : Fin n) :
    jtG cohH (properRows P) (properCols P) i j ∈ letterField N := by
  simp only [jtG, of_apply]
  refine cohH_mem_letterField ?_
  have := properRows_lt_top P hN i
  have := properCols_pos P j
  omega

theorem properMatrix_inv_mem (i j : Fin n) :
    (jtG cohH (properRows P) (properCols P))⁻¹ i j ∈ letterField N :=
  matrix_inv_mem _ _ (properMatrix_mem P hN)
    (det_jtG_cohH_ne_zero (properRows_strictAnti P) (properCols_strictAnti P)
      (properCols_le_rows P)) i j

/-- **`P_a ∈ letterField N` for `a < N`.** -/
theorem cofacePcoh_mem (a : ℤ) (ha : a < N) : cofacePcoh P a ∈ letterField N := by
  unfold cofacePcoh
  refine Subfield.sub_mem _ (cohH_mem_letterField ha) ?_
  simp only [dotProduct, mulVec, rowVecG, zeroColG]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ ?_
  · exact cohH_mem_letterField (by have := properCols_pos P i; omega)
  · refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (properMatrix_inv_mem P hN i j) ?_
    exact cohH_mem_letterField (properRows_lt_top P hN j)

/-- **`Z_d ∈ letterField N` for `d ≥ 0`.** -/
theorem cofaceZ_mem (t d : ℤ) (hd : 0 ≤ d) : cofaceZ P t d ∈ letterField N := by
  classical
  unfold cofaceZ
  split_ifs with h
  · refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (properMatrix_inv_mem P hN _ i) ?_
    exact cohH_mem_letterField (by have := properRows_lt_top P hN i; omega)
  · exact Subfield.zero_mem _

end

/-- **`Q_A ∈ letterField N` for `A < N`.** -/
theorem cofaceQcoh_mem {n : ℕ} (P : Profile n) {N : ℕ} (hN : P.xi 0 = (N : ℤ)) (a : ℤ)
    (ha : a < N) : cofaceQcoh P a ∈ letterField N := by
  refine cofacePcoh_mem P.rotate ?_ a ha
  rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega

end SkewRibbonRecognition
