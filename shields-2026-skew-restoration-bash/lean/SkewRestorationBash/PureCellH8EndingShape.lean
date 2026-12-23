import SkewRestorationBash.PureCellH8EndingAt
import SkewRestorationBash.PureCellFirstFreeAdaptor
import SkewRestorationBash.CentralBandLaurent

/-
# The shape of an ending read from a first grid that is free

`receipt_pole_form` writes the pole of a receipt's whole as `h_S` plus a constant omitting `h_S`.
`ending_shape_of_first_free` puts `first_free_grid_coframe_shift` in the form of the inputs `hshape`
and `hbK` of `ending_read_calibration_at`, with `b₁ = Q e_w` the last column of the first free
head's normalized window.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)

noncomputable section

/-- The pole of a receipt's whole is `h_S` plus a constant omitting `h_S`. -/
theorem receipt_pole_form {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (hp : 0 < η.period.toNat)
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) ht hw) :
    ∃ γ : CohField, γ ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      topQuotientOf physicalLetters (chartBeta η.E) =
        cohLetters (η.period.toNat + η.width) + γ := by
  have hps : η.period.toNat ≤ η.period.toNat + η.width := Nat.le_add_right _ _
  have hr := A.readout
  dsimp only at hr
  have hlau := (actual_anchor_laurent_data (η.period.toNat + η.width)
    (hp.trans_le hps) A.border.rows A.border.cols A.border.terminalRow
    A.border.leastCol A.border.inverse A.border.raw_mul).1
  rw [← hr.1]
  obtain ⟨γ, hγ, he⟩ := hlau
  exact ⟨γ, hγ, he⟩


/-- **The shape of an ending read from a first grid that is free.**  With `b₁ = Q e_w`, the last
column of the first free head's normalized window, the whole coframe has the affine shape in the
column `G b₁` (`first_free_grid_coframe_shift`) with the pole of the receipt, and that column omits
`h_S`: the inputs `hshape` and `hbK` of `ending_read_calibration_at`. -/
theorem ending_shape_of_first_free {η : MarkedInner} {D : Diagram} {n c l : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (A : CentralOccupiedGridReceipt η (c := c) (l := l) ht hw)
    (hw' : η.period.toNat + (η.width + 1) ≤ n + 1)
    (hf : FreeAt D η.period.toNat η.width 1)
    (b₁ : Fin (η.width + 1) → CohField)
    (hb₁ : b₁ = (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw') (strideWindow hw') *ᵥ
        (Pi.single (Fin.last η.width) (1 : CohField) : Fin (η.width + 1) → CohField)) :
    (∀ k ≤ η.period.toNat + η.width, ∃ x e : CohField,
      x ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      e ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x +
        topQuotientOf physicalLetters (chartBeta η.E) *
          (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
            ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
              Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁)
                ⟨k - η.period.toNat, by omega⟩ else 0) +
        (topQuotientOf physicalLetters (chartBeta η.E))⁻¹ * e) ∧
    (∀ i, ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁) i ∈
          centralOtherRaws (η.period.toNat + η.width)) := by
  classical
  obtain ⟨γ, hγ, hχ⟩ := receipt_pole_form hp A
  have hshift := first_free_grid_coframe_shift ht hp hwp hw' hf _ γ hχ hγ
  have hG : (capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).gauge :
        Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
        (strideWindow hw') (strideWindow hw') :=
    h8_original_head_gauge hw' _ _ (fun k _ => (endWholeGauge_coeff _ k).symm)
  refine ⟨fun k hk => ?_, fun i => ?_⟩
  · obtain ⟨x, e, hx, he, h⟩ := hshift k hk
    refine ⟨x, e, hx, he, ?_⟩
    rw [hG, hb₁]
    exact h
  · have hcuts := freeAt_cuts (g := 1) le_rfl hf
    rw [one_mul] at hcuts
    have hl := whole_central_initial_coefficients_low ht hcuts.1
    have hlowK (j : ℕ) (hj : j < η.period.toNat) :
        (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients j ∈
          centralOtherRaws (η.period.toNat + η.width) := by
      apply Subfield.closure_mono _ (hl j hj)
      rintro _ ⟨l, hl', rfl⟩
      exact ⟨l, ne_of_lt ((show l < η.period.toNat from hl').trans_le
        (Nat.le_add_right _ _)), rfl⟩
    have hw'' : (1 - 1) * η.period.toNat + η.period.toNat + (η.width + 1) ≤ n + 1 := by
      simpa using hw'
    have hQ : ∀ a b, (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw') (strideWindow hw') a b ∈ centralOtherRaws (η.period.toNat + η.width) := by
      intro a b
      have h := free_head_window_omits_at ht hw'' hwp hf hl a b
      have e2 : strideWindow hw'' = strideWindow hw' := by
        funext i; apply Fin.ext; simp [strideWindow]
      rw [e2] at h
      exact h
    have hGent : ∀ a b, ((wholePhysicalCoframeCap (cellProfile D).2 ht).gauge :
        Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix (strideWindow hw') (strideWindow hw')
          a b ∈ centralOtherRaws (η.period.toNat + η.width) := by
      intro a b
      change Shields.toeplitzLower (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients (n + 1)
        (strideWindow hw' a) (strideWindow hw' b) ∈ _
      rw [Shields.toeplitzLower_apply]
      change (if η.period.toNat + b.val ≤ η.period.toNat + a.val then
        (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients
          (η.period.toNat + a.val - (η.period.toNat + b.val)) else 0) ∈ _
      by_cases hab : b.val ≤ a.val
      · rw [ite_eq_left (Nat.add_le_add_left hab _),
          show η.period.toNat + a.val - (η.period.toNat + b.val) = a.val - b.val by omega]
        exact hlowK _ (by have := a.isLt; omega)
      · rw [ite_eq_right (show ¬ η.period.toNat + b.val ≤ η.period.toNat + a.val by omega)]
        exact Subfield.zero_mem _
    have hcol : ∀ a, b₁ a ∈ centralOtherRaws (η.period.toNat + η.width) := by
      intro a
      rw [hb₁, Matrix.mulVec_single_one]
      exact hQ a (Fin.last η.width)
    rw [hG, Matrix.mulVec, dotProduct]
    exact (centralOtherRaws (η.period.toNat + η.width)).sum_mem fun j _ =>
      (centralOtherRaws (η.period.toNat + η.width)).mul_mem (hGent i j) (hcol j)

end
end SkewRestorationBash
