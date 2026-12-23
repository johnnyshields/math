-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ThetaZeroColumn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ThetaZeroColumn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ThetaZeroColumn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueG
import SkewRibbonRecognition.Cofaces.FinePointCoframe
import SkewRibbonRecognition.Cofaces.RowRecordGenH

/-!
# The theta point vanishes at a proper column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: for every alphabet `hk`
over a field for which the rotated proper matrix of `P` is invertible, the sum
`∑_{x ∈ X_J} cf_x h_{x - d}` vanishes when `d` is a proper column `ζ_j` of `P`: it is the row
equation of the half-turn at the row `N - d`.

* `ordThetaPoint_eq_zero_of_column`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

theorem ordThetaPoint_eq_zero_of_column {K : Type*} [Field K] {n : ℕ} (hk : ℤ → K) (P : Profile n)
    (hdet : (jtK hk (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (j : Fin n) :
    ordThetaPoint hk P (P.zeta j.castSucc) = 0 := by
  classical
  set Q := P.rotate with hQ
  have hrow := gfullK_row hk Q hdet j.rev
  rw [Finset.sum_image (fun a _ b _ h => Q.zeta_strictAnti.injective h)] at hrow
  unfold ordThetaPoint
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h)]
  have hcf : ∀ i : Fin (n + 1), cfK hk P (P.xi i) = gfullK hk Q (Q.zeta i.rev) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [cfK_xi_zero, Fin.rev_zero, Profile.zeta_last, gfullK_zero]
    · rw [cfK_xi_succ, Fin.rev_succ, gfullK_castSucc]
  rw [← Equiv.sum_comp Fin.revPerm]
  rw [← hrow]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [hcf, Fin.rev_rev]
  have h1 : Q.xi j.rev.succ = P.xi 0 - P.zeta j.castSucc := by
    rw [Profile.xi_rotate]
    simp [Fin.rev_succ]
  have h2 : Q.zeta m = P.xi 0 - P.xi m.rev := Profile.zeta_rotate P m
  rw [h1, h2]
  congr 2
  ring

end SkewRibbonRecognition
