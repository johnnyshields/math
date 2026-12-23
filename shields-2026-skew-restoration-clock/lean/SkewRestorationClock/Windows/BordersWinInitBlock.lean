/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinEndSelOrientation
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Operators.TiedCuts

/-!
# The initial blocks of two boards with equal first windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "The source has its own references"; the comparison of the two
boards at the initial window.

For one board `L`, `Ribbon.blk_projOpOf_congr_flags` says equal window selections give equal
principal blocks at two windows: the multipliers `U` are the board's own.  For two boards the block
`blk (projOp m L H) 0 0 (w + 1)` is `M^{(w)}_{1/U} L[J, J] M^{(w)}_{HU}` (`blk_projOpOf`): the local
block of `L` is determined by the window selections (`IsPaddedInverse.unique` of the local
Toeplitz matrix) and the two truncated multipliers by the coefficients of `U` through degree `w`.

`initBlock_eq_of_agree`: two padded inverses `LH`, `LF` of `mulMat m H` with `0` not selected as a
column, the cut at `w + 1`, equal selections of the window `0` and equal `U` through degree `w` have
equal initial blocks of the projection.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewRestorationClock.Operators PowerSeries Matrix

/-- **Equal first windows (selections and `U` through degree `w`) give equal initial blocks.** -/
theorem initBlock_eq_of_agree {K : Type*} [Field K] {m w : ℕ} {H : K⟦X⟧}
    {LH LF : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CH IH CF IF : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m H) LH CH IH) (hF : IsPaddedInverse (mulMat m H) LF CF IF)
    (hw : 0 + (w + 1) ≤ m + 1) (h0H : (0 : Fin (m + 1)) ∉ CH) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hcH : IsCut LH (0 + (w + 1))) (hcF : IsCut LF (0 + (w + 1)))
    (hC : winSel 0 w hw CH = winSel 0 w hw CF) (hI : winSel 0 w hw IH = winSel 0 w hw IF)
    (hU : ∀ k ≤ w, coeff k (unitU m LH H) = coeff k (unitU m LF H)) :
    blk (projOp m LH H) 0 0 (w + 1) = blk (projOp m LF H) 0 0 (w + 1) := by
  have hUH : constantCoeff (unitU m LH H) = 1 :=
    constantCoeff_unitU LH H (fun i => hH.row_eq_zero 0 h0H i)
  have hUF : constantCoeff (unitU m LF H) = 1 :=
    constantCoeff_unitU LF H (fun i => hF.row_eq_zero 0 h0F i)
  unfold projOp
  rw [blk_projOpOf LH H _ hw (isCut_zero LH) hcH, blk_projOpOf LF H _ hw (isCut_zero LF) hcF]
  have hloc : blk LH 0 0 (w + 1) = blk LF 0 0 (w + 1) := by
    have a := isPaddedInverse_blk hH hw (isCut_zero LH) hcH
    have b := isPaddedInverse_blk hF hw (isCut_zero LF) hcF
    unfold winSel at hC hI
    rw [hC, hI] at a
    exact a.unique b
  have hUmat : mulMat w (unitU m LH H) = mulMat w (unitU m LF H) :=
    mulMat_congr fun n hn => hU n hn
  have hgam : mulMat w (H * unitU m LH H) = mulMat w (H * unitU m LF H) := by
    rw [mulMat_mul, mulMat_mul, hUmat]
  have h1 : constantCoeff (unitU m LH H) ≠ 0 := by rw [hUH]; exact one_ne_zero
  have h2 : constantCoeff (unitU m LF H) ≠ 0 := by rw [hUF]; exact one_ne_zero
  have hinv : mulMat w (unitU m LH H)⁻¹ = mulMat w (unitU m LF H)⁻¹ := by
    have e1 := mulMat_inv_mul (m := w) h1
    have e2 := mulMat_mul_inv (m := w) h2
    rw [hUmat] at e1
    calc mulMat w (unitU m LH H)⁻¹
        = mulMat w (unitU m LH H)⁻¹ * (mulMat w (unitU m LF H) * mulMat w (unitU m LF H)⁻¹) := by
          rw [e2, Matrix.mul_one]
      _ = (mulMat w (unitU m LH H)⁻¹ * mulMat w (unitU m LF H)) * mulMat w (unitU m LF H)⁻¹ := by
          rw [Matrix.mul_assoc]
      _ = mulMat w (unitU m LF H)⁻¹ := by
          rw [e1, Matrix.one_mul]
  rw [hloc, hgam, hinv]

end SkewRestorationClock.Windows
