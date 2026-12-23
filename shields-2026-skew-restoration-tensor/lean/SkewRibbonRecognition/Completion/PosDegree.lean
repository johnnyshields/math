-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosDegree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosDegree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.CurrentDegree
import SkewRibbonRecognition.Cofaces.ChildEquality

/-!
# A nonzero cofactor is not divisible by the connected prime

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the signed cofactors `C_{sc}` of the actual mark matrix, and the cap minor
`C_{vt}`, have ordinary degree at most the row count minus one, while the connected Schur function
`A` of the marked part has degree the row count.  So `A` does not divide any nonzero keyed
cofactor (`not_dvd_diagramAdj`), and `A` is prime (`irreducible_cellSchur`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison MvPolynomial Matrix

theorem totalDegree_keyedAdj_le {n : ℕ} (P : Profile n) (x y : ℤ) :
    (keyedAdj P x y).totalDegree ≤ n := by
  classical
  unfold keyedAdj
  split_ifs with hx hy
  · rw [adjugate_apply]
    have := totalDegree_det_le (updateRow (jtMatrix P 0) hx.choose (Pi.single hy.choose 1))
      (fun k => if k = hx.choose then 0 else 1) fun k l => by
        by_cases hk : k = hx.choose
        · subst hk
          rw [updateRow_self, if_pos rfl]
          by_cases hl : l = hy.choose
          · subst hl; simp
          · simp [Pi.single_eq_of_ne hl]
        · rw [updateRow_ne hk, if_neg hk]; exact totalDegree_hh_le _
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    rfl
  · simp
  · simp

/-- **A connected function does not divide a nonzero keyed cofactor of its own matrix.** -/
theorem not_dvd_keyedAdj {n : ℕ} (P : Profile n) (x y : ℤ) (h : keyedAdj P x y ≠ 0) :
    ¬ P.schur ∣ keyedAdj P x y := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact h hq
  have he0 : P.schur ≠ 0 := (barekatIrreducibility n P).ne_zero
  have h1 := congrArg MvPolynomial.totalDegree hq
  rw [totalDegree_mul_of_isDomain he0 hq0, totalDegree_schur] at h1
  have := totalDegree_keyedAdj_le P x y
  omega

/-- **`A ∤ C`** for a connected diagram `W` and any nonzero keyed cofactor `C = 𝒜_W(x, y)`. -/
theorem not_dvd_diagramAdj {W : Diagram} (hW : IsConnectedSkew W) (x y : ℤ)
    (h : diagramAdj W x y ≠ 0) : ¬ cellSchur W ∣ diagramAdj W x y := by
  rw [cellSchur_of_isConnectedSkew hW]
  exact not_dvd_keyedAdj _ x y h

end SkewRibbonRecognition
