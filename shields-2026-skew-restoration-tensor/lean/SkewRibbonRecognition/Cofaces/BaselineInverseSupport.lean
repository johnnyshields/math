-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BaselineInverseSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BaselineInverseSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BaselineInverseSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineDet
import SkewRibbonRecognition.Cofaces.FixedBoardAgree
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Inverse support of a threshold-cut Jacobi-Trudi matrix

Formalizes the support statement of `shields-2026-skew-ribbon-recognition.tex`,
`ph:two-copy-equation`: the inverse of the baseline `B_s` has its entries from a column at or below
a copy to a row above it equal to zero.

* `jt_inv_zero_of_threshold`: a Jacobi-Trudi matrix of decreasing enumerations with equal counts
  `c` of entries at or above a threshold, and nonzero determinant, has an inverse whose entry
  `(i, j)` vanishes for `c ≤ i`, `j < c`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix

variable {K : Type*} [Field K]

theorem jt_inv_zero_of_threshold (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (A B : Finset ℤ) {k : ℕ}
    (hA : A.card = k) (hB : B.card = k) (θ : ℤ) (c : ℕ)
    (hc : (A.filter (θ ≤ ·)).card = c) (hc' : (B.filter (θ ≤ ·)).card = c)
    (hdet : (jtG h (decEnum A hA) (decEnum B hB)).det ≠ 0) (i j : Fin k)
    (hi : c ≤ i.val) (hj : j.val < c) :
    (jtG h (decEnum A hA) (decEnum B hB))⁻¹ i j = 0 := by
  classical
  set M := jtG h (decEnum A hA) (decEnum B hB) with hM
  letI : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hdet)
  have htri : Matrix.BlockTriangular M (fun i : Fin k => if i.val < c then 0 else 1) := by
    intro i' j' hlt
    simp only at hlt
    have hj' : j'.val < c := by
      by_contra hh; rw [if_neg hh] at hlt; split_ifs at hlt <;> omega
    have hi' : ¬ i'.val < c := by
      intro hh; rw [if_pos hh] at hlt; omega
    have h1 : θ ≤ decEnum B hB j' := (decEnum_lt_card_iff B hB θ j').mpr (by rw [hc']; exact hj')
    have h2 : ¬ θ ≤ decEnum A hA i' := fun h3 =>
      hi' (by have := (decEnum_lt_card_iff A hA θ i').mp h3; rwa [hc] at this)
    have : decEnum A hA i' - decEnum B hB j' < 0 := by omega
    simp [hM, jtG, hneg _ this]
  have := Matrix.blockTriangular_inv_of_blockTriangular htri
  have hlt : (fun i : Fin k => if i.val < c then 0 else 1) j <
      (fun i : Fin k => if i.val < c then 0 else 1) i := by
    simp [hj, show ¬ i.val < c by omega]
  exact this hlt

end SkewRibbonRecognition
