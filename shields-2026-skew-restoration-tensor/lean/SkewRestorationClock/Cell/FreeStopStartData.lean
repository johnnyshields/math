/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopStartData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.NoLaterRowsMate

/-!
# The head data at a window from the rows of the source and the common sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "At `a` both mate reads have initial positive output rows: one by the whole start
formula, the other by the paired sum and the source."

`hsrc_hm_at_window`: for a source `LF` and a mate `LH` over the same `H` with the same terminal Schur
complement, if the positive rows of the source head block at the window `a` are those of the initial
block in both reads (`chart_source_rows_initial`), the initial blocks of source and mate agree, and the
first rows of the initial mate blocks vanish (the cut at `w + 1`), then

* the source head at `a` is the initial mate head plus `e g` in each read, the sum of the first rows of
  the mate heads at `a` being that of the source heads (`hsrcK`);
* the minus read decomposes as `B^- - A^- = e f - X` with `X` the deviation of the plus read
  (`hmK`).

Both follow from the paired sum `P^+ + P^-` of mate and source (`common_P_sum`) on the block at `a`; no
cut at `a` and no stop is used.  Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

theorem hsrc_hm_at_window {m w a : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hz : ∀ j, Operators.blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0)
    (hzT : ∀ j, Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) 0 j = 0)
    (hiniP : Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (srcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m LF jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (srcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j) :
    (∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m LF jtSeries) a a (w + 1) =
        Operators.blk (projOp m LH jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) =
        Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m LH jtSeries) a a (w + 1) 0 +
        Operators.blk (projOp m (antiT LH) jtSeries) a a (w + 1) 0 = gp + gm) ∧
    (Operators.blk (projOp m (antiT LH) jtSeries) a a (w + 1) -
        Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) (Operators.blk (projOp m (antiT LH) jtSeries) a a (w + 1) 0) -
        devOf (Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp m LH jtSeries) a a (w + 1))) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hb : ∀ i j : Fin (w + 1),
      Operators.blk (projOp m LH jtSeries) a a (w + 1) i j +
        Operators.blk (projOp m (antiT LH) jtSeries) a a (w + 1) i j =
      Operators.blk (projOp m LF jtSeries) a a (w + 1) i j +
        Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) i j := fun i j => by
    have := congrArg (fun M => Operators.blk M a a (w + 1) i j) hsum
    simp only [blk_add, Matrix.add_apply] at this
    exact this.symm
  refine ⟨⟨fun j => Operators.blk (projOp m LF jtSeries) a a (w + 1) 0 j,
    fun j => Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) 0 j, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [hz]
    · simp [hi, ← hiniP, srcP i hi j]
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [hzT]
    · simp [hi, ← hiniM, srcM i hi j]
  · funext j
    simp only [Pi.add_apply]
    exact (hb 0 j).symm.symm
  · ext i j
    simp only [devOf, Matrix.sub_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    rw [coeffVec_one_eq_e0_data]
    simp only [e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [hz, hzT]
    · have h1 := hb i j
      rw [srcP i hi j, srcM i hi j, hiniP, hiniM] at h1
      simp [hi]
      linear_combination h1
end SkewRestorationClock.Cell
