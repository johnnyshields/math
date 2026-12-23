/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceNeutralIncl
import SkewRestorationClock.Operators.ChartFamilies
import SkewRestorationClock.Cell.PairN17Incl
import SkewRestorationClock.Operators.Tied2N17Head9
import SkewRestorationClock.Cell.PairN17

/-!
# The neutral head of a ribbon chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`sec:heads`, l. 222-229): the inclusions of
`lem:include` for the internal heads of a source ("Either neutral choice lies between the two full end
pairs"), used at l. 587.

For a proper legal chart `χ` of pitch `p` and width `w` of a diagram `F` with a ribbon outer `D` of length
`M`, `chart_source_incl` gives the four inclusions at every internal window `j p`, `1 ≤ j < M`, and
`chart_cut_families` the cuts there.  `sourceNeutral_of_chart` is `sourceNeutral_of_incl` at the window
`j p` and its mirror `(M - j) p`: no hypothesis beyond the chart.

For an outer that is not a ribbon the internal windows are not cut heads (the heights of `D` exceed one),
and the neutral head is that of the modified outer of `capIdentification_compose_pair`; that case is not
covered here.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  Matrix PowerSeries

/-- **The intermediate neutral head of a ribbon chart source** (tex l. 222-229, 587): at the internal
window `j p` the head of the proper board of the source agrees with the initial head off the first row
and with the terminal head `B_M` on `R_0`, in both reads. -/
theorem sourceNeutral_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) :
    NeutralRows (rhoRow χ.ω.width
        (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0
        (χ.ω.width + 1))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        (span χ.D * p) (span χ.D * p) (χ.ω.width + 1)) ∧
    NeutralRows (rhoRow χ.ω.width
        (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0
        (χ.ω.width + 1))
      (Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (span χ.D * p) (span χ.D * p) (χ.ω.width + 1)) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm, cF, cT, -, -⟩ := chart_cut_families hχ hF hD PF PH v hFeq hS
  have hjj : span χ.D - j < span χ.D := by omega
  have hjj1 : 1 ≤ span χ.D - j := by omega
  have hmwa : j * p + (χ.ω.width + 1) + (span χ.D - j) * p = Prof.span PF + 1 := by
    have : j * p + (span χ.D - j) * p = span χ.D * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  obtain ⟨c0, c0'⟩ := cF 0 ⟨0, by omega, by simp⟩
  obtain ⟨k0, k0'⟩ := cT 0 ⟨0, by omega, by simp⟩
  obtain ⟨c1, c2⟩ := cF (j * p) ⟨j, by omega, rfl⟩
  obtain ⟨k1, k2⟩ := cT ((span χ.D - j) * p) ⟨span χ.D - j, by omega, rfl⟩
  simp only [zero_add] at c0' k0'
  have hsel := Prof.isPaddedInverse_properPaddedInverse PF
  have ia := chart_source_incl hχ hF PF v hFeq _ _ hsel (j * p) ⟨j, hj1, hjM, rfl⟩ (by omega)
  have ib := chart_source_incl hχ hF PF v hFeq _ _ hsel ((span χ.D - j) * p)
    ⟨span χ.D - j, hjj1, hjj, rfl⟩ (by omega)
  have e : j * p + (span χ.D - j) * p = span χ.D * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have := sourceNeutral_of_incl (w := χ.ω.width) (a := j * p) (a' := (span χ.D - j) * p) hmwa hsel
    (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF) c0' c1 c2 k0' k1 k2
    ⟨ia.1, ia.2.1⟩ ⟨ib.2.2.1, ib.2.2.2⟩
  rw [e] at this
  exact this
/-- The outer of the `N = 17` mate is a ribbon of five cells. -/
theorem n17OuterM_ribbon : IsRibbon n17OuterM :=
  ⟨n17OuterM_connected, fun k hk => by
    rw [n17OuterM_span] at hk
    interval_cases k <;> decide +kernel⟩

/-- **Instance: the mate of the `N = 17` pair** (pitch `3`, width `2`, ribbon outer of span `5`) has
the neutral head at the window `3`, in both reads. -/
theorem n17Mate_sourceNeutral :
    NeutralRows (rhoRow n17ChartM.ω.width
        (boardW (Prof.span n17Mate) (Prof.properPaddedInverse n17Mate) jtSeries))
      (Operators.blk (projOp (Prof.span n17Mate) (Prof.properPaddedInverse n17Mate) jtSeries) 0 0
        (n17ChartM.ω.width + 1))
      (Operators.blk (projOp (Prof.span n17Mate) (Prof.properPaddedInverse n17Mate) jtSeries)
        (span n17OuterM * 3) (span n17OuterM * 3) (n17ChartM.ω.width + 1)) :=
  (sourceNeutral_of_chart n17ChartM_proper n17Mate_chartOf n17OuterM_ribbon n17Mate n17Partner 0
    (by rw [SkewGluing.translate_zero]) n17Schur (j := 1) le_rfl (by show 1 < span n17OuterM; rw [n17OuterM_span]; norm_num)).1

end SkewRestorationClock.Cell
