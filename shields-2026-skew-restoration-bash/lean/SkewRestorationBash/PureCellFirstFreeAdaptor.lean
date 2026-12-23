/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstFreeShift

/-!
# The shape of a start from a first grid that is free

`first_free_grid_coframe_shift` states the shape of the whole coframe at a free first grid in the
window of the gauge.  Here it is put in the form `FirstH8StartAt.ShapeAt` consumed by
`original_start_h8_calibration_at_first`, with the first grid's vector `b₁ = Q e_w`.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

local notation "PS" => PowerSeries CohField

/-- **The first grid's vector and its shape.**  For a start at `q` in a whole whose first grid is
free, `b₁ = Q e_w` (the last column of the first free head's normalized window) gives the shape of the
whole coframe in the column `G b₁`, and that column omits `h_S`. -/
theorem FirstH8StartAt.shapeAt_of_first_free {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8StartAt D (q := q) (p := p) ht N T) (hp : 0 < p) (hwp : w < p)
    (hw : p + (w + 1) ≤ n + 1) (hf : FreeAt D p w 1) :
    B.ShapeAt ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)) ∧
      B.ColumnOmits ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)) := by
  have hshift := first_free_grid_coframe_shift ht hp hwp hw hf B.chi B.gamma B.chi_eq B.gamma_omits
  have hG := h8_whole_gauge_window hw (wholePhysicalCoframeCap (cellProfile D).2 ht)
  constructor
  · intro k hk
    obtain ⟨x, e, hx, he, h⟩ := hshift k hk
    refine ⟨x, e, hx, he, ?_⟩
    rw [hG]
    exact h
  · intro i
    have hcuts := freeAt_cuts (g := 1) le_rfl hf
    rw [one_mul] at hcuts
    have hl := whole_central_initial_coefficients_low ht hcuts.1
    have hlowK (j : ℕ) (hj : j < p) : (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients j ∈
        centralOtherRaws (p + w) := by
      apply Subfield.closure_mono _ (hl j hj)
      rintro _ ⟨l, hl', rfl⟩
      exact ⟨l, ne_of_lt ((show l < p from hl').trans_le (Nat.le_add_right p w)), rfl⟩
    have hw' : (1 - 1) * p + p + (w + 1) ≤ n + 1 := by simpa using hw
    have hQ : ∀ a b, (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw) a b ∈ centralOtherRaws (p + w) := by
      intro a b
      have h := free_head_window_omits_at ht hw' hwp hf hl a b
      have e2 : strideWindow hw' = strideWindow hw := by
        funext i; apply Fin.ext; simp [strideWindow]
      rw [e2] at h
      exact h
    have hGent : ∀ a b, ((wholePhysicalCoframeCap (cellProfile D).2 ht).gauge :
        Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix (strideWindow hw) (strideWindow hw)
          a b ∈ centralOtherRaws (p + w) := by
      intro a b
      change Shields.toeplitzLower (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients (n + 1)
        (strideWindow hw a) (strideWindow hw b) ∈ _
      rw [Shields.toeplitzLower_apply]
      change (if p + b.val ≤ p + a.val then
        (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients (p + a.val - (p + b.val))
        else 0) ∈ _
      by_cases hab : b.val ≤ a.val
      · rw [ite_eq_left (Nat.add_le_add_left hab p),
          show p + a.val - (p + b.val) = a.val - b.val by omega]
        exact hlowK _ (by have := a.isLt; omega)
      · rw [ite_eq_right (show ¬ p + b.val ≤ p + a.val by omega)]
        exact Subfield.zero_mem _
    have hcol : ∀ a, ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)) a ∈
        centralOtherRaws (p + w) := by
      intro a
      rw [Matrix.mulVec_single_one]
      exact hQ a (Fin.last w)
    unfold FirstH8StartAt.ColumnOmits at *
    rw [hG, Matrix.mulVec, dotProduct]
    exact (centralOtherRaws (p + w)).sum_mem fun j _ =>
      (centralOtherRaws (p + w)).mul_mem (hGent i j) (hcol j)


/-- **The singly-free head return from the native pair laws.**  `single_free_head_words_at` with the
boards `A = L.zero`, `B = L.one`, the gap `V = h8CommonGap w T` with scalar `c_L`, and the native
stencil `h8CommonStart L R T`, assembled from `H8NativePairLaws` (`left_gap`, `left_scalar_omits`,
`zero_omits`, `gap_omits`).  The three calibrations are those of the opposite mate read and of the two
source reads, against the native zero models `R.zeroModel` and `L.zeroModel`. -/
theorem single_free_head_words_of_laws {F H : Diagram} {n g p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hg1 : 1 ≤ g) (hp : 0 < p) (hwp : w < p) (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfH : FreeAt H p w g)
    (hcount : cellStart (chartBeta H) (p + w) (g * p) + cellStart (chartBeta (rotate H)) (p + w) (g * p) =
      cellStart (chartBeta F) (p + w) (g * p) + cellStart (chartBeta (rotate F)) (p + w) (g * p))
    (L R : H8NativeRead w) (T : PS) (cL cR : CohField) (hcL : cL ≠ 0)
    (hN : H8NativePairLaws (p + w) L R T cL cR)
    (hgs : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (L.gauge : PS))
    (hlow : ∀ k < p, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k ∈
      SkewCoframeRigidity.FixedCap.letterField p)
    (hModelOpp : FirstGridHeadCalibration (p + w) (cellStart (chartBeta (rotate H)) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))) R.zeroModel
      (h8CommonStart L R T) (h8CommonGap w T))
    (hModelF : FirstGridHeadCalibration (p + w) (cellStart (chartBeta F) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))) L.zeroModel
      (h8CommonStart L R T) (h8CommonGap w T))
    (hModelFr : FirstGridHeadCalibration (p + w) (cellStart (chartBeta (rotate F)) (p + w) (g * p))
      ((wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized.submatrix
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * p + (w + 1) ≤ n + 1))) R.zeroModel
      (h8CommonStart L R T) (h8CommonGap w T)) :
    (∀ i : Fin (w + 1), (i ∈ L.zero.rows ↔ Xw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ L.zero.cols ↔ Yw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1)) ∨
    (∀ i : Fin (w + 1), (i ∈ L.one.rows ↔ Xw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ L.one.cols ↔ Yw H ((g * p + 0 + i.val : ℕ) : ℤ) = 1)) :=
  single_free_head_words_at hF hH hwhole hg1 hp hwp hfit hFT hFrT hHT hHrT hfH hcount
    L.zero L.one L.gauge hgs hlow R.zeroModel (h8CommonStart L R T) (h8CommonGap w T) cL hcL
    hN.left_gap hN.zero_omits hN.gap_omits hModelOpp hModelF hModelFr

end

end SkewRestorationBash
