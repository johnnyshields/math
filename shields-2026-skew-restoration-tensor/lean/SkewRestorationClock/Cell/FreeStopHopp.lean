/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopHopp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopAdmit
import SkewRestorationClock.Operators.EnterHyps
import SkewRestorationClock.Cell.FreeFirstGenOne

/-!
# The opposite nonfirst differences of the two first heads, from the rows of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, one start): "If precisely one first head starts a cell, its positive rows are
initial by `eq:cell-blocks`.  The paired sum has the initial positive rows by the source, so the
free member has them too."

`hopp_of_source_head_rows`: for Schur-equal boards `LF` (source) and `LH` (mate) with equal terminal
values `χ`, if the positive rows of the source heads at the window `s` are those of the initial
heads in both reads, the nonfirst differences of the two mate heads are opposite.  The common sum
`P^+ + P^-` (`common_P_sum`) carries no cut of the mate: the cuts after the first head of the mate
(absent at a cell start) are not used.  `Operators.enter_hopp` is the case in which the source
rows come from the cuts of the source at `s`, `s + w + 1`, `w + 1` and the inclusions of
`lem:include`; here the source rows are the hypothesis, so a source head that itself starts a cell
(`eq:cell-blocks` for the source) is covered as well.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **`hopp` from the positive rows of the source heads.** -/
theorem hopp_of_source_head_rows {m w s : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hsrcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hsrcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (Operators.blk (projOp m LH jtSeries) s s (w + 1) -
          Operators.blk (projOp m LH jtSeries) 0 0 (w + 1)) i j +
        (Operators.blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) i j = 0 := by
  have hH0 : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hblk : ∀ c : ℕ, Operators.blk (projOp m LH jtSeries) c c (w + 1) +
      Operators.blk (projOp m (antiT LH) jtSeries) c c (w + 1) =
      Operators.blk (projOp m LF jtSeries) c c (w + 1) +
        Operators.blk (projOp m (antiT LF) jtSeries) c c (w + 1) := by
    intro c
    rw [← blk_add, ← blk_add, hsum]
  intro i hi j
  have ha := congrFun (congrFun (hblk s) i) j
  have h0 := congrFun (congrFun (hblk 0) i) j
  have r1 := hsrcP i hi j
  have r2 := hsrcM i hi j
  simp only [Matrix.add_apply, Matrix.sub_apply] at ha h0 ⊢
  linear_combination ha - h0 + r1 + r2

/-- **`hopp` in the form of the one-start assembly** (`oneStartCase_plus_of_board`,
`oneStartCase_minus_of_board`): the first heads of the two reads at the window `s` against the
initial heads `E.A 1`, `E.A (-1)` of the end heads, which are the initial blocks of the two
projections. -/
theorem hopp_E_form {m w s : ℕ} [NeZero (m + 1)]
    {LF L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ C) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ I)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hEA : E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    (hs : s + w < m + 1)
    (hsrcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hsrcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) s hs - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) s hs - E.A (-1)) i j = 0 := by
  intro i hi j
  have := hopp_of_source_head_rows hF hH h0F h0H hlastF hlastH hχ hsrcP hsrcM i hi j
  rw [hEA, hEAm]
  simpa only [cblk_eq_blk, bigP_eq_projOp] using this

end SkewRestorationClock.Cell
