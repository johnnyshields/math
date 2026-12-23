/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/StopStartNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopStartCell
import SkewRestorationClock.Cell.AdmCellStop

/-!
# The stop at a start and the head data at a window, from the paired sums only

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`:
"At `a` both mate reads have initial positive output rows: one by the whole start formula, the other by the
paired sum and the source").

`plain_rows_of_turned_rows_nw`, `stop_of_start_turned_nw`, `stopAt_of_starts_nw`: as the originals, without
the equalities `hiniP`, `hiniM` of the initial blocks of the source and of the mate; the sum of the two
reads at the windows `0` and `a` (`common_P_sum`) is all that the argument uses.  `hsrc_hm_at_window_nw`: the
source heads at `a` are the *source's* initial block plus a first row (`hzF`, `hzFT`: its first rows
vanish), with the first rows of the mate heads summing to theirs; the decomposition `hmK` of the turned
read is unchanged.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows Matrix PowerSeries Finset

theorem plain_rows_of_turned_rows_nw {m w a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (srcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m LF jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (srcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j)
    (hturn : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT LH) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) i j) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m LH jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m LH jtSeries) 0 0 (w + 1) i j := by
  intro i hi j
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hb := congrArg (fun M => Operators.blk M a a (w + 1) i j) hsum
  simp only [blk_add, Matrix.add_apply] at hb
  have hb0 := congrArg (fun M => Operators.blk M 0 0 (w + 1) i j) hsum
  simp only [blk_add, Matrix.add_apply] at hb0
  rw [srcP i hi j, srcM i hi j, hturn i hi j] at hb
  linear_combination -hb + hb0

theorem stop_of_start_turned_nw {m p w a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (srcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m LF jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (srcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j)
    {C' I' : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} {g y : Fin (m + 1)}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) (antiT LH) C' I' g y p w W) (hg : (g : ℕ) = a)
    (hcA : IsCut (compInv (antiT LH) g y) (g + (w + 1))) (hcut : IsCut (antiT LH) (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C' ↔ (g : ℕ) + c ∈ posSet C'))
    (hI : ∀ c, c < p → (c ∈ posSet I' ↔ (g : ℕ) + c ∈ posSet I'))
    (hs1 : (g : ℕ) + w < m + 1)
    (hz : ∀ j, Operators.blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0)
    (hzT : ∀ j, Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) 0 j = 0) :
    devOf (Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m LH jtSeries) a a (w + 1)) = 0 := by
  obtain ⟨v, hv⟩ := start_block_initial R hcA hcut hC hI hs1
  rw [hg] at hv
  have hturn : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT LH) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) i j := fun i hi j => by
    rw [hv]; simp [Matrix.vecMulVec_apply, e0, Pi.single_apply, hi]
  exact devOf_eq_zero_of_rows hz
    (plain_rows_of_turned_rows_nw hF hH h0F h0H hlastF hlastH hχ srcP srcM hturn)

theorem stopAt_of_starts_nw {m w s k : ℕ} (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (sP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m D.LF jtSeries) (k * s) (k * s) (w + 1) i j =
        Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) i j)
    (sM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT D.LF) jtSeries) (k * s) (k * s) (w + 1) i j =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j)
    (hstart : CellStartY s w (k * s) D.LH ∨ CellStartY s w (k * s) (antiT D.LH)) :
    StopAt D k := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hz : ∀ j, Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) 0 j = 0 := fun j =>
    proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0 j
  have hzT : ∀ j, Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) 0 j = 0 := fun j =>
    proj_blk_first_row_zero hH' h0H' hw0 D.cK0 j
  unfold StopAt
  rcases hstart with hP | hT
  · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1, -⟩ := hP
    exact stop_of_start_plain R hg hcA D.cH0 hC hI hs1 hz
  · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1, -⟩ := hT
    exact stop_of_start_turned_nw D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ sP sM R hg
      hcA D.cK0 hC hI hs1 hz hzT

theorem hsrc_hm_at_window_nw {m w a : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hz : ∀ j, Operators.blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0)
    (hzT : ∀ j, Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) 0 j = 0)
    (hzF : ∀ j, Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) 0 j = 0)
    (hzFT : ∀ j, Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) 0 j = 0)
    (srcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m LF jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (srcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j) :
    (∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m LF jtSeries) a a (w + 1) =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gm ∧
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
  have hb0 : ∀ i j : Fin (w + 1),
      Operators.blk (projOp m LH jtSeries) 0 0 (w + 1) i j +
        Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) i j =
      Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j +
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j := fun i j => by
    have := congrArg (fun M => Operators.blk M 0 0 (w + 1) i j) hsum
    simp only [blk_add, Matrix.add_apply] at this
    exact this.symm
  refine ⟨⟨fun j => Operators.blk (projOp m LF jtSeries) a a (w + 1) 0 j,
    fun j => Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) 0 j, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [hzF]
    · simp [hi, srcP i hi j]
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [hzFT]
    · simp [hi, srcM i hi j]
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
      have h0 := hb0 i j
      rw [srcP i hi j, srcM i hi j] at h1
      simp [hi]
      linear_combination h1 - h0

end SkewRestorationClock.Cell
