-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryEBoardH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryEBoardH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryEBoardH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryHiCountH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.JtSplitMem
import SkewRibbonRecognition.Cofaces.CohChartPoint
import SkewRibbonRecognition.Cofaces.OrdinarySplitH

/-!
# The coherent fixed-system board of an ordinary finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`: the
square board `E = det JT(X', Y')` of the ordinary fixed-word system, `X'` the fixed rows without
`r + s` and `Y'` the unknown columns, over the coherent letters is nonzero and lies in
`ℚ(h_0, …, h_{r-1})`: it is block triangular at `r` (`fixedA_hi_countH`) and weakly feasible.

* `ordinary_E_ne_zeroH`, `ordinary_E_memH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity.FixedCap

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

theorem ordinary_t_memH : t ∈ betaY μ.E := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, hYt0, -⟩ := ordWordsH hl hca hph
  exact (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, hYt0⟩

theorem fixedRowsA_boundH : ∀ x ∈ fixedRowsA μ s, 0 ≤ x ∧ x < 2 * μ.period := by
  intro x hx
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hx' := Finset.mem_of_mem_erase hx
  rcases Finset.mem_union.mp hx' with h | h
  · have := (mem_betaX_iff_Xw hJ x).mp h
    obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWordsH hl hca hph
    omega
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hy).2
    omega

theorem fixedColsA_nonnegH : ∀ y ∈ fixedColsA μ t, 0 ≤ y := by
  intro y hy
  have hJ : IsConnectedSkew μ.E := hl.1.1
  rcases Finset.mem_union.mp hy with h | h
  · have := (mem_betaY_iff_Yw hJ y).mp (Finset.mem_of_mem_erase h); omega
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hz).2
    obtain ⟨hr1, hspan⟩ := period_span hl
    omega

/-- **The ordinary fixed-system board is nonzero over the coherent letters.** -/
theorem ordinary_E_ne_zeroH (hcard : (fixedColsA μ t).card = (fixedRowsA μ s).card) :
    (jtG cohH (decEnum (fixedRowsA μ s) rfl) (decEnum (fixedColsA μ t) hcard)).det ≠ 0 := by
  obtain ⟨-, hcount⟩ := fixed_countsAH hl hca hph (ordinary_t_memH hl hca hph)
  exact coh_jtK_det_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl hcard hcount)

/-- **The ordinary fixed-system board lies in the field of the letters below `r`.** -/
theorem ordinary_E_memH (hcard : (fixedColsA μ t).card = (fixedRowsA μ s).card) {L : ℕ}
    (hL : μ.period ≤ (L : ℤ)) :
    (jtG cohH (decEnum (fixedRowsA μ s) rfl) (decEnum (fixedColsA μ t) hcard)).det ∈
      letterField L := by
  classical
  set R := fixedRowsA μ s with hR
  set C := fixedColsA μ t with hC
  have hhi := fixedA_hi_countH hl hca hph
  obtain ⟨q1, hq1, hq1c⟩ := exists_count_splitH (decEnum R rfl) (decEnum_strictAnti R rfl)
    (μ.period - 1)
  obtain ⟨q2, hq2, hq2c⟩ := exists_count_splitH (decEnum C hcard) (decEnum_strictAnti C hcard)
    (μ.period - 1)
  have hq1' : q1 = (R.filter (μ.period ≤ ·)).card := by
    rw [hq1c]
    have : (Finset.univ.filter fun i : Fin R.card => μ.period - 1 < decEnum R rfl i).image
        (decEnum R rfl) = R.filter (μ.period ≤ ·) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨decEnum_mem R rfl i, by omega⟩
      · rintro ⟨hx, hx2⟩
        obtain ⟨i, rfl⟩ := exists_decEnum R rfl hx
        exact ⟨i, by omega, rfl⟩
    rw [← this, Finset.card_image_of_injective _ (decEnum_strictAnti R rfl).injective]
  have hq2' : q2 = (C.filter (μ.period ≤ ·)).card := by
    rw [hq2c]
    have : (Finset.univ.filter fun i : Fin R.card => μ.period - 1 < decEnum C hcard i).image
        (decEnum C hcard) = C.filter (μ.period ≤ ·) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨decEnum_mem C hcard i, by omega⟩
      · rintro ⟨hx, hx2⟩
        obtain ⟨i, rfl⟩ := exists_decEnum C hcard hx
        exact ⟨i, by omega, rfl⟩
    rw [← this, Finset.card_image_of_injective _ (decEnum_strictAnti C hcard).injective]
  have hqq : q1 = q2 := by rw [hq1', hq2', hhi]
  subst hqq
  refine det_jtG_mem_of_split _ _ μ.period q1 ?_ ?_ ?_ ?_ hL
  · intro i
    show i.val < q1 ↔ μ.period ≤ decEnum R rfl i
    rw [hq1 i]; omega
  · intro i
    show i.val < q1 ↔ μ.period ≤ decEnum C hcard i
    rw [hq2 i]; omega
  · intro i
    exact (fixedRowsA_boundH hl hca hph _ (decEnum_mem R rfl i)).2
  · intro j
    exact fixedColsA_nonnegH hl hca hph _ (decEnum_mem C hcard j)

end Actual

end SkewRibbonRecognition
