/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsPaperAux.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsKEnd
import SkewRestorationClock.Cell.TwoStartsChart

/-!
# Auxiliary flag and series facts for `lem:two-starts` on a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Admitting a mark on a single copy» (`sec:cell`).

* `window_flags_of_words`: the first and last `p` positions of the proper flags of the mate are
  those of `K`, from the word identifications of the first and last `p`-diagonal windows.
* `comp_window_flags`: a component `[g, g + p + w]` whose flags are those of `K` has, against the
  first
  and last windows of the mate, the four flag equalities that produce a `CellRead`
  (`cellRead_of_posComp`).
* `boardW_common_coeff`: two boards of the same square with the same terminal value have the same
  series `W` through degree `m` (`common_G`).
* `chart_source_cuts_wp`: the proper board of a chart source and its turn have the cuts at `w + 1`
  and
  at `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries Finset

/-- **The first and last `p` positions of the flags of the mate are those of `K`.** -/
theorem window_flags_of_words {n k : ℕ} (PH : Profile n) (K : Profile k) {p w : ℕ}
    (hsK : Prof.span K = p + w) (hsp : 2 * p + w ≤ Prof.span PH)
    (hini : ∀ j, j < p → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX PH.cells (Prof.span PH - c) = wordX K.cells (p + w - c) ∧
      wordY PH.cells (Prof.span PH - c) = wordY K.cells (p + w - c)) :
    (∀ c, 1 ≤ c → c < p → (c ∈ profCols PH ↔ c ∈ profCols K)) ∧
    (∀ c, c < p → (c ∈ profRows PH ↔ c ∈ profRows K)) ∧
    (∀ c, 1 ≤ c → c < p → (Prof.span PH - c ∈ profRows PH ↔ p + w - c ∈ profRows K)) ∧
    (∀ c, c < p → (Prof.span PH - c ∈ profCols PH ↔ p + w - c ∈ profCols K)) := by
  refine ⟨fun c h1 h2 => ?_, fun c h2 => ?_, fun c h1 h2 => ?_, fun c h2 => ?_⟩
  · exact col_flag_of_word PH K c c (by omega) (by omega) (hini c h2).2 Iff.rfl
  · exact row_flag_of_word PH K c c (by omega) (by omega) (hini c h2).1
      ⟨fun h => by omega, fun h => by omega⟩
  · exact row_flag_of_word PH K _ _ (by omega) (by omega) (hterm c h2).1
      ⟨fun h => by omega, fun h => by omega⟩
  · exact col_flag_of_word PH K _ _ (by omega) (by omega) (hterm c h2).2
      ⟨fun h => by omega, fun h => by omega⟩

/-- **The flag equalities of a component against the windows of the mate**, from the flags of `K`.
-/
theorem comp_window_flags {n k : ℕ} (PH : Profile n) (K : Profile k) {p w g : ℕ}
    (hwinC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols PH ↔ c ∈ profCols K))
    (hwinR : ∀ c, c < p → (c ∈ profRows PH ↔ c ∈ profRows K))
    (hendR : ∀ c, 1 ≤ c → c < p → (Prof.span PH - c ∈ profRows PH ↔ p + w - c ∈ profRows K))
    (hendC : ∀ c, c < p → (Prof.span PH - c ∈ profCols PH ↔ p + w - c ∈ profCols K))
    (hwp : w < p)
    (hKc : ∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols PH ↔ x ∈ profCols K))
    (hKr : ∀ x, x < p + w → (g + x ∈ profRows PH ↔ x ∈ profRows K)) :
    (∀ c, 1 ≤ c → c < p → (c ∈ profCols PH ↔ g + c ∈ profCols PH)) ∧
    (∀ c, c < p → (c ∈ profRows PH ↔ g + c ∈ profRows PH)) ∧
    (∀ c, 1 ≤ c → c < p → (Prof.span PH - c ∈ profRows PH ↔ g + (p + w) - c ∈ profRows PH)) ∧
    (∀ c, c < p → (Prof.span PH - c ∈ profCols PH ↔ g + (p + w) - c ∈ profCols PH)) := by
  refine ⟨fun c h1 h2 => ?_, fun c h2 => ?_, fun c h1 h2 => ?_, fun c h2 => ?_⟩
  · exact (hwinC c h1 h2).trans (hKc c h1 (by omega)).symm
  · exact (hwinR c h2).trans (hKr c (by omega)).symm
  · rw [show g + (p + w) - c = g + (p + w - c) by omega]
    exact (hendR c h1 h2).trans (hKr _ (by omega)).symm
  · rw [show g + (p + w) - c = g + (p + w - c) by omega]
    exact (hendC c h2).trans (hKc _ (by omega) (by omega)).symm

/-- **Common series `W` of two boards with the same terminal value.** -/
theorem boardW_common_coeff {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LH CH IH)
    (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) :
    ∀ j, j ≤ m → coeff j (boardW m LF jtSeries) = coeff j (boardW m LH jtSeries) := by
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hG := common_G hF hH hlastF hlastH hH0 hχ (exists_letter_derivation m)
  intro j hj
  unfold boardW wOf
  rw [mul_comm (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries),
    mul_comm (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)]
  exact Strip.coeff_mul_congr_right jtSeries (fun i hi => hG i (by omega)) |>.trans rfl

/-- **The cuts of a chart source at `w + 1` and at `p`, in both reads.** -/
theorem chart_source_cuts_wp {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) :
    (IsCut (Prof.properPaddedInverse PF) (χ.ω.width + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (χ.ω.width + 1)) ∧
      (IsCut (Prof.properPaddedInverse PF) p ∧ IsCut (antiT (Prof.properPaddedInverse PF)) p) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  have hN : SkewGluing.span PF.cells = (span χ.D - 1 + 1) * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
    congr 2; omega
  obtain ⟨a, b, -, -⟩ := chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1
    (isChartOf_cells hF PF v hFeq) hχ.2 rfl hp (by omega) hwp hN
  exact ⟨a, b⟩

end SkewRestorationClock.Cell
