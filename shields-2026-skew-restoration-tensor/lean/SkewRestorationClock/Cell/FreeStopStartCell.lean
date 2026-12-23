/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopStartCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopStartData
import SkewRestorationClock.Cell.TwoStartsWindow
import SkewRestorationClock.Cell.CopyBlocks

/-!
# The stop `X_k = 0` at a start, from `eq:cell-blocks`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:cell-blocks`): "For a cell starting at `a p`, `B_a^σ = A_σ + e r_σ`", and
«Admitting a mark on a single copy» (`lem:free-stop`): "At `a` both mate reads have initial positive
output rows: one by the whole start formula, the other by the paired sum and the source."

* `start_block_initial`: for a cell read `R` at `[g, y]` of a board `L` with the cut at `w + 1` and the
  first-window flags, the head block of `projOp L` at `g` is the head block at `0` plus `e v`.
* `devOf_eq_zero_of_rows`: a head block that agrees with the initial one off the first row, the
  initial one having first row zero, has zero deviation.
* `plain_rows_of_turned_rows`: if the turned read of the mate has initial positive rows at `a`, so
  does the plain read, by the paired sum `P^+ + P^-` and the source (`common_P_sum`).
* `stop_of_start_plain`, `stop_of_start_turned`: `devOf (blk 0) (blk a) = 0` of the plain read from
  a cell read starting at `a` in the plain read, respectively in the turned read.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows Matrix PowerSeries Finset

/-- **`eq:cell-blocks`, first head, in the intrinsic form.** -/
theorem start_block_initial {m p w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} {g y : Fin (m + 1)}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcut : IsCut L (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I))
    (hs1 : (g : ℕ) + w < m + 1) :
    ∃ v : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m L jtSeries) g g (w + 1) =
        Operators.blk (projOp m L jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) v := by
  refine ⟨lVec L g y W p w + Operators.gram w W *ᵥ bVec jtSeries (antiT L) y.rev g.rev p w, ?_⟩
  have h1 := R.first_head_block hs1
  have h2 := cell_first_head_eq_window R hcA hcut hC hI hs1
  rw [cellBlk_eq_blk_gen, bigP_eq_projOp, h2] at h1
  exact h1

/-- **A head block with initial positive rows has zero deviation.** -/
theorem devOf_eq_zero_of_rows {w : ℕ} {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hz : ∀ j, A 0 j = 0) (h : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, B i j = A i j) :
    devOf A B = 0 := by
  ext i j
  simp only [devOf, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  rw [coeffVec_one_eq_e0_data]
  simp only [e0, Pi.single_apply]
  by_cases hi : i = 0
  · subst hi; simp [hz]
  · simp [hi, h i hi j]

/-- **A head block `A + e v` with `A` of first row zero has zero deviation.** -/
theorem devOf_eq_zero_of_add {w : ℕ} {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hz : ∀ j, A 0 j = 0) (v : Fin (w + 1) → LambdaField)
    (h : B = A + Matrix.vecMulVec (e0 w) v) : devOf A B = 0 :=
  devOf_eq_zero_of_rows hz (fun i hi j => by
    rw [h]; simp [Matrix.vecMulVec_apply, e0, Pi.single_apply, hi])

/-- **The plain read has initial positive rows at `a` if the turned read has**, from the paired sum
and the source. -/
theorem plain_rows_of_turned_rows {m w a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hiniP : Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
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
  rw [srcP i hi j, srcM i hi j, hiniP, hiniM, hturn i hi j] at hb
  linear_combination -hb

/-- **The stop at a start of the plain read.**  A cell read starting at `a` in the plain read gives
`X_a = 0`. -/
theorem stop_of_start_plain {m p w a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} {g y : Fin (m + 1)}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) (hg : (g : ℕ) = a)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcut : IsCut L (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I))
    (hs1 : (g : ℕ) + w < m + 1)
    (hz : ∀ j, Operators.blk (projOp m L jtSeries) 0 0 (w + 1) 0 j = 0) :
    devOf (Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m L jtSeries) a a (w + 1)) = 0 := by
  obtain ⟨v, hv⟩ := start_block_initial R hcA hcut hC hI hs1
  rw [hg] at hv
  exact devOf_eq_zero_of_add hz v hv

/-- **The stop at a start of the turned read.**  A cell read of the turned board starting at `a`
gives the initial positive rows of the turned read, hence by the paired sum and the source those of
the plain read: `X_a = 0`. -/
theorem stop_of_start_turned {m p w a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hiniP : Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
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
    (plain_rows_of_turned_rows hF hH h0F h0H hlastF hlastH hχ hiniP hiniM srcP srcM hturn)

end SkewRestorationClock.Cell
