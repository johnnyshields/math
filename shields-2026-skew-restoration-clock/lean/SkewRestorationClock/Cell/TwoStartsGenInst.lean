/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsGen
import SkewRestorationClock.Cell.TwoStartFinal

/-!
# `startVariation_of_cells` at the pair `tsA`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`).

`tsA_startVariation_gen` is `tsA_startVariation` obtained from `startVariation_of_cells`: the
inputs that module discharges (the fixedness of the end heads, of `ρ` and of the Gram matrix, the
monic `D χ = 0`, the cross identities of the two cells) are not supplied; the cuts of the two cells
at `g + w + 1` and `g + p` (`isCut_compInv`), `hopp`, and the paired edge sum `hcommon`, `hS` are.
It shows that the hypotheses of `startVariation_of_cells` hold at a pair where both reads start a
cell.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

theorem tsA_startVariation_gen (u : Fin (1 + 1) → LambdaField)
    (hF : LowVec (lowFree 3 (Prof.span tsA)) u) (hu : rhoRow 1 tsW ⬝ᵥ u = 0) :
    Nonempty (StartVariation tsE u) := by
  have hs1 : (tsG1 : ℕ) + 1 < Prof.span tsA + 1 := by
    change 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    change 3 + 3 + 1 < Prof.span tsA + 1; rw [tsA_span]; norm_num
  have hs1' : (Fin.rev tsY2 : ℕ) + 1 < Prof.span tsA + 1 := by
    rw [tsY2_rev, tsA_span]; norm_num
  have hs2' : (Fin.rev tsY2 : ℕ) + 3 + 1 < Prof.span tsA + 1 := by
    rw [tsY2_rev, tsA_span]; norm_num
  obtain ⟨f1A, f1T, f1r, f1rT, -⟩ := tsA_facts1 hs1 hs2
  obtain ⟨f2A, f2T, f2r, f2rT⟩ := tsA_facts2 hs1' hs2'
  have hy1 : (tsY1 : ℕ) = tsG1 + 4 := rfl
  have hy2 : ((Fin.rev tsG2 : Fin (Prof.span tsA + 1)) : ℕ) = (Fin.rev tsY2 : ℕ) + 4 := by
    simp only [Fin.val_rev, tsG2, tsY2]; rw [tsA_span]
  have hb1 := blockOf_K0 tsA_cellRead1.comp hy1 tsA_h0
    (tsA_win_plain 3 (Or.inl rfl) (tsA_cuts.1 3 (by simp)) (tsA_cuts.1 8 (by simp)))
  have hb2 := blockOf_K0 tsA_cellRead2.turn.comp hy2 tsA_h0 tsA_win_turn3
  have hs : Prof.span tsA = 22 := tsA_span
  refine startVariation_of_cells tsA_cellRead1 tsA_cellRead2 tsE hs1 hs2 hs1' hs2'
    f1A.symm f1T.symm f2A.symm f2T.symm
    (fun x => tsA_hCY x (by have := x.2; omega) (by have := x.2; omega))
    (fun x => tsA_hIY x (by have := x.2; omega) (by have := x.2; omega))
    (fun x => tsA_hCYt x (by have := x.2; simp only [Fin.val_rev]; omega)
      (by have := x.2; simp only [Fin.val_rev]; omega))
    (fun x => tsA_hIYt x (by have := x.2; simp only [Fin.val_rev]; omega)
      (by have := x.2; simp only [Fin.val_rev]; omega))
    rfl tsY2_rev (tsA_cuts.1 3 (by simp)) (tsA_cuts.2 3 (by simp))
    (isCut_compInv hy1 hb1 (Or.inr (Or.inl rfl)))
    (isCut_compInv hy1 hb1 (Or.inr (Or.inr (Or.inl rfl))))
    (isCut_compInv hy2 hb2 (Or.inr (Or.inl rfl)))
    (isCut_compInv hy2 hb2 (Or.inr (Or.inr (Or.inl rfl))))
    hF hu ?_ _ (fun x => rfl) ?_
  · intro i hi j
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    have a := congrFun f1rT j
    have b := congrFun f2rT j
    simp only [Matrix.sub_apply]
    rw [a, b]
    fin_cases j <;> simp [tsE, tsN0]
  · intro D _ x _
    refine inKe_dv_of_row_zero D _ ?_
    simp only [Pi.add_apply, edV_row_one f1rT f1r f1r u x, edV_row_one f2rT f2r f2r u x, add_zero]

end SkewRestorationClock.Strip
