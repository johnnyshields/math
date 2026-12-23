/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsOccupiedDispatch
import SkewRestorationBash.PureCellH8EndingShape
import SkewRestorationBash.Exit.CellsWindowRecognition
import SkewRestorationBash.Exit.CellsBoardTurn

/-!
# The first grid's vector of a direction whose first grid is free

`first_grid_vector_of_free` gives `FirstGridVector` for a read whose first grid is free, with the
vector the last column of the first head's window.  The shape and the membership are
`ending_shape_of_first_free`; the identification of the window with a native model is the board of
`free_window_board`, whose flags are the closed words of the read at the grid, compared with the
rows and columns of the native zero or one table.

Inputs the setting must carry: the first grid is free (`FreeAt D p w 1`), an occupied-grid receipt
of
the read (used only for the pole `χ = cohLetters + γ` of the mark, `receipt_pole_form`), the gauge
agreement of the whole with the native gauge through `w`, and the equality of the words of the read
at
the first head with the flags of the native table `bit`.

Sorry-free.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- **The first head of a free first grid is a native model, when its words are the native flags.**
-/
theorem first_free_window_eq_model {D : Diagram} {n p w : ℕ} (hp : 0 < p)
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : 1 * p + 0 + (w + 1) ≤ n + 1) (N : H8NativeRead w) (bit : Bool)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hf : FreeAt D p w 1)
    (hwords : ∀ i : Fin (w + 1),
      ((i ∈ (if bit then N.one else N.zero).rows) ↔ Xw D ((p + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ (if bit then N.one else N.zero).cols) ↔ Yw D ((p + i.val : ℕ) : ℤ) = 1)) :
    (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
        (strideWindow hw) (strideWindow hw) =
      (if bit then N.oneModel else N.zeroModel) := by
  obtain ⟨W, hW, hQ⟩ := free_window_board (j := 1) le_rfl hp hD hT hw N.gauge hGauge hf
  have hrows : W.rows = (if bit then N.one else N.zero).rows := by
    ext i
    rw [(hW i).1, (hwords i).1, show 1 * p + 0 + i.val = p + i.val by omega]
  have hcols : W.cols = (if bit then N.one else N.zero).cols := by
    ext i
    rw [(hW i).2, (hwords i).2, show 1 * p + 0 + i.val = p + i.val by omega]
  have hinv := board_physicalInverse_eq_of_flags W (if bit then N.one else N.zero) hrows hcols
  have h1 : headWin hT p w 1 = (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
      (strideWindow hw) (strideWindow hw) := by
    unfold headWin
    rw [cellsWin_pos hT hw]
  rw [← h1, hQ, hinv]
  cases bit <;> simp [H8NativeRead.zeroModel, H8NativeRead.oneModel]

/-- **`FirstGridVector` for a read whose first grid is free, from the first head's column.**  With
`b₁ = Q e_w`, the last column of the first free head's normalized window, the shape and the
membership are `ending_shape_of_first_free`; the form of `b₁` against the native column is the
hypothesis `hb`. -/
theorem first_grid_vector_of_free_column {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {hwc : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) ht hwc)
    (hw' : η.period.toNat + (η.width + 1) ≤ n + 1)
    (hf : FreeAt D η.period.toNat η.width 1) (N : H8NativeRead η.width)
    (hb : ∃ κ : CohField, κ ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
          (strideWindow hw') (strideWindow hw') *ᵥ
        (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) =
      N.zeroModel *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) +
        κ • (Pi.single 0 1 : Fin (η.width + 1) → CohField)) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  refine ⟨_, hb, ?_⟩
  have hshape := ending_shape_of_first_free hp hwp A hw' hf _ rfl
  exact ⟨hshape.2, hshape.1⟩

/-- **`FirstGridVector` for a free first grid whose words are the native zero table.** -/
theorem first_grid_vector_of_free_zero {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {hwc : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) ht hwc)
    (hw' : η.period.toNat + (η.width + 1) ≤ n + 1)
    (hf : FreeAt D η.period.toNat η.width 1) (N : H8NativeRead η.width)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hwords : ∀ i : Fin (η.width + 1),
      ((i ∈ N.zero.rows) ↔ Xw D ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ N.zero.cols) ↔ Yw D ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  have hw1 : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by omega
  have hmodel := first_free_window_eq_model hp hD ht hw1 N false hGauge hf (by simpa using hwords)
  have e : (strideWindow hw1 : Fin (η.width + 1) → Fin (n + 1)) = strideWindow hw' := by
    funext i; apply Fin.ext; simp [strideWindow]
  rw [e] at hmodel
  refine first_grid_vector_of_free_column hp hwp ht A hw' hf N ⟨0, Subfield.zero_mem _, ?_⟩
  rw [hmodel]
  simp

/-- **`FirstGridVector` for a free first grid whose words are the native one table.**  The one model
is the zero model plus `cN` times the common gap, whose last column is a multiple of `e₀` with a
coefficient omitting `h_S`. -/
theorem first_grid_vector_of_free_one {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {hwc : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) ht hwc)
    (hw' : η.period.toNat + (η.width + 1) ≤ n + 1)
    (hf : FreeAt D η.period.toNat η.width 1) (N O : H8NativeRead η.width) (cN cO : CohField)
    (hpair : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hwords : ∀ i : Fin (η.width + 1),
      ((i ∈ N.one.rows) ↔ Xw D ((η.period.toNat + i.val : ℕ) : ℤ) = 1) ∧
      ((i ∈ N.one.cols) ↔ Yw D ((η.period.toNat + i.val : ℕ) : ℤ) = 1)) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  have hw1 : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by omega
  have hmodel := first_free_window_eq_model hp hD ht hw1 N true hGauge hf (by simpa using hwords)
  have e : (strideWindow hw1 : Fin (η.width + 1) → Fin (n + 1)) = strideWindow hw' := by
    funext i; apply Fin.ext; simp [strideWindow]
  rw [e] at hmodel
  simp only [if_true] at hmodel
  refine first_grid_vector_of_free_column hp hwp ht A hw' hf N
    ⟨cN * h8CommonGap η.width (centralNativeCellProduct η) 0 (Fin.last η.width),
      (centralOtherRaws (η.period.toNat + η.width)).mul_mem hpair.left_scalar_omits
        (hpair.gap_omits _ _), ?_⟩
  rw [hmodel]
  have hgap : N.oneModel = N.zeroModel + cN • h8CommonGap η.width (centralNativeCellProduct η) := by
    rw [← hpair.left_gap]; abel
  rw [hgap, Matrix.add_mulVec, Matrix.smul_mulVec]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec_single_one]
  by_cases hi : i = 0
  · subst hi
    simp [h8CommonGap, Matrix.vecMulVec_apply]
  · simp [h8CommonGap, Matrix.vecMulVec_apply, hi]
    right; left
    show (Pi.single (0 : Fin (η.width + 1)) (1 : CohField) : Fin (η.width + 1) → CohField) i = 0
    simp [Pi.single_apply, hi]

end
end SkewRestorationBash
