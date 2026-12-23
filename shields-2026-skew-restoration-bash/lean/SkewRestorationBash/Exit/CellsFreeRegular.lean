/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowRecognition
import SkewRestorationBash.Exit.CellsGaugeRegular
import SkewRestorationBash.PureCellFirstHeadReturn

/-!
# A head window at a free grid omits the selected raw

At a grid free in a read, the head window is the normalized inverse of a weak board of the physical
raw matrix on `Fin (w + 1)` in the gauge of the first `w + 1` whole coefficients.  Every entry lies in
the subfield omitting the selected raw `h_S` for `S ≥ w + 1`, provided the low coefficients do.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The inverse of a weak board of the raw matrix on `Fin (w + 1)` omits `h_S`, `w < S`. -/
theorem gapBoard_inverse_entries_omit {w S : ℕ} (hwS : w < S)
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (c : W.cols) (r : W.rows) :
    W.inverse c r ∈ centralOtherRaws S := by
  classical
  let A : Matrix W.rows W.cols CohField := (physicalRawMatrix (w + 1)).submatrix
    (Function.Embedding.subtype (· ∈ W.rows)) (Function.Embedding.subtype (· ∈ W.cols))
  have hcard : Fintype.card W.rows = Fintype.card W.cols := by
    have h1 := congrArg Matrix.trace W.raw_mul_inverse
    have h2 := congrArg Matrix.trace W.inverse_mul_raw
    rw [Matrix.trace_mul_comm] at h1
    have h3 := h1.symm.trans h2
    simp only [Matrix.trace_one] at h3
    exact_mod_cast h3
  let e : W.rows ≃ W.cols := Fintype.equivOfCardEq hcard
  let A' : Matrix W.rows W.rows CohField := A.submatrix id e
  let B' : Matrix W.rows W.rows CohField := W.inverse.submatrix e id
  have hmul : A * W.inverse = 1 := W.raw_mul_inverse
  have hAB : A' * B' = 1 := by
    have := Matrix.submatrix_mul_equiv A W.inverse (Equiv.refl W.rows) e (Equiv.refl W.rows)
    simp only [A', B']
    rw [show A.submatrix id e = A.submatrix (Equiv.refl W.rows) e from rfl,
      show W.inverse.submatrix e id = W.inverse.submatrix e (Equiv.refl W.rows) from rfl, this,
      hmul]
    rfl
  have hB : A'⁻¹ = B' := Matrix.inv_eq_right_inv hAB
  have hA : ∀ i j, A' i j ∈ centralOtherRaws S := fun i j =>
    head_raw_entry_omits hwS _ _
  have := subfield_inverse_entries (centralOtherRaws S) A' hA (e.symm c) r
  rw [hB] at this
  simpa [B'] using this

/-- The physical inverse of a weak board of the raw matrix on `Fin (w + 1)` omits `h_S`, `w < S`. -/
theorem gapBoard_inverse_omits {w S : ℕ} (hwS : w < S)
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (i j : Fin (w + 1)) :
    W.physicalInverse i j ∈ centralOtherRaws S := by
  classical
  change embeddedNegativeInverse (Function.Embedding.subtype (· ∈ W.rows))
    (Function.Embedding.subtype (· ∈ W.cols)) W.inverse i j ∈ _
  by_cases hi : i ∈ Set.range (Function.Embedding.subtype (· ∈ W.cols))
  · by_cases hj : j ∈ Set.range (Function.Embedding.subtype (· ∈ W.rows))
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [embedded_entry_at_flags]
      exact (centralOtherRaws S).neg_mem (gapBoard_inverse_entries_omit hwS W a b)
    · rw [embedded_entry_zero _ _ _ _ _ (Or.inr hj)]
      exact (centralOtherRaws S).zero_mem
  · rw [embedded_entry_zero _ _ _ _ _ (Or.inl hi)]
    exact (centralOtherRaws S).zero_mem

/-- The normalized inverse of a board in a gauge with coefficients in a subfield stays in it. -/
theorem normalized_gap_omits {w S : ℕ} (hwS : w < S)
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) ∈ centralOtherRaws S)
    (i j : Fin (w + 1)) :
    normalizedInverse (capSeriesGauge w g) W.physicalInverse i j ∈ centralOtherRaws S := by
  have hGent : ∀ a b : Fin (w + 1),
      ((capSeriesGauge w g : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b ∈ centralOtherRaws S := by
    intro a b
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries CohField))
      (w + 1) a b ∈ _
    rw [Shields.toeplitzLower_apply]
    split_ifs with h
    · exact hg _ (by have := a.isLt; omega)
    · exact (centralOtherRaws S).zero_mem
  have hGinv : ∀ a b : Fin (w + 1),
      ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) a b ∈
        centralOtherRaws S := by
    intro a b
    rw [Matrix.coe_units_inv]
    exact subfield_inverse_entries (centralOtherRaws S) _ hGent a b
  unfold normalizedInverse
  rw [Matrix.mul_apply]
  refine (centralOtherRaws S).sum_mem fun a _ => ?_
  refine (centralOtherRaws S).mul_mem ?_ (hGent a j)
  rw [Matrix.mul_apply]
  exact (centralOtherRaws S).sum_mem fun b _ =>
    (centralOtherRaws S).mul_mem (hGinv i b) (gapBoard_inverse_omits hwS W b a)

/-- At a free grid every entry of the head window omits the selected raw. -/
theorem free_head_window_omits {D : Diagram} {n p w j S : ℕ} (hj : 1 ≤ j) (hp : 0 < p)
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : j * p + 0 + (w + 1) ≤ n + 1) (hwS : w < S) (g : (PowerSeries CohField)ˣ)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hglow : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) ∈ centralOtherRaws S)
    (hf : FreeAt D p w j) (i i' : Fin (w + 1)) :
    headWin hT p w j i i' ∈ centralOtherRaws S := by
  obtain ⟨W, -, hQ⟩ := free_window_board hj hp hD hT hw g hGauge hf
  rw [hQ]
  exact normalized_gap_omits hwS W g hglow i i'

end SkewRestorationBash
