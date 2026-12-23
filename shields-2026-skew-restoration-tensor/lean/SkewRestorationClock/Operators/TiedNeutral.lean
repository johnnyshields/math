/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedNeutral.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsSrcCorner
import SkewRestorationClock.Operators.HeadsSourceEq
import SkewRestorationClock.Operators.HeadsSrcIncl
import SkewRestorationClock.Operators.ChartVaries

/-!
# The source internal heads are one neutral choice when no mate head spans

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "Suppose no internal head spans.  On the source all these heads are
then one neutral choice and its turn in the other direction."

If no internal head of the mate spans, both mate corners vanish at every internal index, so by
`source_mate_corner_data` both source corners vanish.  Two source windows with equal corners have equal
principal `𝒦`-blocks (`kblock_eq_of_corner`), hence equal window blocks, hence equal window selections
(`padded_sel_unique`), which are the head lists of the words (`winSel_rows_map`, `winSel_cols_map`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- Two blocks with the same exterior multiplier image are equal. -/
theorem blk_eq_of_kOp_eq {w : ℕ} {B B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {U U' : PowerSeries LambdaField} (hU : PowerSeries.constantCoeff U ≠ 0)
    (hU' : PowerSeries.constantCoeff U' ≠ 0) (h : kOp B U U' = kOp B' U U') : B = B' := by
  have e : ∀ B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      mulMat w U * kOp B U U' * mulMat w U' = B := by
    intro B
    unfold kOp
    have e1 : mulMat w U * mulMat w U⁻¹ = 1 := by
      rw [← mulMat_mul, PowerSeries.mul_inv_cancel U hU, mulMat_one]
    have e2 : mulMat w U'⁻¹ * mulMat w U' = 1 := by
      rw [← mulMat_mul, PowerSeries.inv_mul_cancel U' hU', mulMat_one]
    calc mulMat w U * (mulMat w U⁻¹ * B * mulMat w U'⁻¹) * mulMat w U'
        = (mulMat w U * mulMat w U⁻¹) * B * (mulMat w U'⁻¹ * mulMat w U') := by
          simp only [Matrix.mul_assoc]
      _ = B := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
  rw [← e B, ← e B', h]

/-- **The source internal heads are one neutral choice when no mate head spans.**  If both corners of
the two mate heads vanish at every internal index (`hnosp`), all internal heads of the source words have
the same row and column lists. -/
theorem source_heads_eq_of_nospan {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0) :
    ∀ j, 1 ≤ j → j < span χ.D →
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j =
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1 := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hB := PF.isConnectedSkew_cells
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM hwp hN'
    (varies_le_two_of_chartOf hchart hF' hB v hFeq)
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hCF, hIF⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  set w := χ.ω.width with hww
  set M := span χ.D with hMM
  -- the cuts of the source board
  have hcuts : ∀ i, i < M →
      IsCut (Prof.properPaddedInverse PF) (i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (i * p + (w + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (w + 1)) := by
    intro i hi
    obtain ⟨-, ⟨c1, c2, c3, c4⟩, -⟩ := chart_head_cuts hchart hF' hD PF PH v hFeq hS hi
    have e : i * p + w + 1 = i * p + (w + 1) := by omega
    rw [e] at c2 c4
    exact ⟨c1, c2, c3, c4⟩
  have hc0 : IsCut (Prof.properPaddedInverse PF) (w + 1) := by
    obtain ⟨-, c2, -, -⟩ := hcuts 0 (by omega)
    simpa using c2
  have hc0' : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) := by
    obtain ⟨-, -, -, c4⟩ := hcuts 0 (by omega)
    simpa using c4
  have hwin : ∀ t, t < M → t * p + (w + 1) ≤ Prof.span PF + 1 := by
    intro t ht
    have : t * p ≤ M * p := Nat.mul_le_mul_right p ht.le
    omega
  -- the source corner vanishes at every internal index
  have hcorner : ∀ t, 1 ≤ t → t < M →
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 := by
    intro t ht1 htM
    obtain ⟨hpair, -⟩ := source_mate_corner_data hchart hF' hD PF PH v hFeq hS htM hm rfl hw0
      (hwin t htM)
    obtain ⟨h1, h2⟩ := hnosp t ht1 htM
    rcases hpair with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact e1.trans h1
    · exact e1.trans h2
  have hUc : PowerSeries.constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)]; exact one_ne_zero
  have hUc' : PowerSeries.constantCoeff (unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)]; exact one_ne_zero
  intro j hj1 hjM
  have hl1 : 1 < M := by omega
  -- equal principal `𝒦`-blocks, then equal window blocks
  have hI := hsrcIncl_of_slotWords PF hSW (by omega) hspanP hj1 hjM (hwin j hjM) CF IF hF
  have hI1 := hsrcIncl_of_slotWords PF hSW (by omega) hspanP (le_refl 1) hl1 (hwin 1 hl1) CF IF hF
  have hmj : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hm1 : (M - 1) * p + 1 * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hKeq := kblock_eq_of_corner (w := w) (a := j * p) (b := 1 * p)
    (a' := Prof.span PF + 1 - (j * p + (w + 1))) (b' := Prof.span PF + 1 - (1 * p + (w + 1)))
    hF hF2 h0F h0F2 (by have := hwin j hjM; omega) (by have := hwin 1 hl1; omega)
    (hcuts j hjM).1 (hcuts j hjM).2.1 (hcuts 1 hl1).1 (hcuts 1 hl1).2.1 hc0 hc0'
    hI.1.1 hI.1.2 hI1.1.1 hI1.1.2 hI.2.2.2.1 hI.2.2.2.2 hI1.2.2.2.1 hI1.2.2.2.2
    ((hcorner j hj1 hjM).trans (hcorner 1 le_rfl hl1).symm)
  have hBeq := blk_eq_of_kOp_eq hUc hUc' hKeq
  -- equal window selections
  have hPj := isPaddedInverse_blk hF (hwin j hjM) (hcuts j hjM).1 (hcuts j hjM).2.1
  have hP1 := isPaddedInverse_blk hF (hwin 1 hl1) (hcuts 1 hl1).1 (hcuts 1 hl1).2.1
  rw [hBeq] at hPj
  obtain ⟨hCe, hIe⟩ := padded_sel_unique hPj hP1
  have hjp : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have h1p : 0 < 1 * p := Nat.mul_pos (by omega) (by omega)
  have hltj : j * p + w < Prof.span PF := by
    have : j * p < M * p := Nat.mul_lt_mul_of_pos_right hjM (by omega)
    omega
  have hlt1 : 1 * p + w < Prof.span PF := by
    have : 1 * p < M * p := Nat.mul_lt_mul_of_pos_right hl1 (by omega)
    omega
  refine Prod.ext ?_ ?_
  · rw [← winSel_rows_map PF (hwin j hjM) hltj, ← winSel_rows_map PF (hwin 1 hl1) hlt1, ← hIF]
    exact congrArg _ hIe
  · rw [← winSel_cols_map PF (hwin j hjM) hjp, ← winSel_cols_map PF (hwin 1 hl1) h1p, ← hCF]
    exact congrArg _ hCe

end SkewRestorationClock.Operators
