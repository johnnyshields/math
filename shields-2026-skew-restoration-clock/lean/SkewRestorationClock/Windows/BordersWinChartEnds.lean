/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinHeadLayoutBody
import SkewRestorationClock.Windows.BordersWinInnerSym

/-!
# The first and last windows of the mate of a chart, in either reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the first and last `p`-diagonal windows of the mate agree with those of the source.

`mateEnds_of_chart_orientation`: for a proper legal chart `χ` of pitch `p` of a diagram `F`,
`F` a translate of the cell diagram of `PF`, a profile `PH` of the same span, and
`OrientationAgree p PF PH`, the proper board of `PH` has `LowEnds` over `(χ.D, χ.ω)` or over the
half-turned strip `(rotate χ.D, χ.ω.rotate)`, together with the heights one at `w` and at `span - p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n₁ n₂ : ℕ}

/-- **`LowEnds` of the mate of a chart, from `OrientationAgree`.** -/
theorem mateEnds_of_chart_orientation {PF : Profile n₁} {PH : Profile n₂} {F : Diagram}
    {χ : Chart} {p : ℕ} {v : ℤ × ℤ} (hχ : IsProperLegalOfPitch χ p) (hp2 : 2 ≤ p)
    (hF : χ.IsChartOf F) (hFv : F = translate v PF.cells) (hm : Prof.span PH = Prof.span PF)
    (h : OrientationAgree p PF PH) :
    (LowEnds (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH))
        χ.ω p χ.D ∧ heightB PH.cells χ.ω.width = 1 ∧
        heightB PH.cells (span χ.D * p - 1) = 1) ∨
      (LowEnds (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH))
        χ.ω.rotate p (SkewGluing.rotate χ.D) ∧ heightB PH.cells χ.ω.rotate.width = 1 ∧
        heightB PH.cells (span χ.D * p - 1) = 1) := by
  obtain ⟨⟨hD, hcD, hcE, hω⟩, hper⟩ := hχ
  have hp : χ.ω.period = p := hper
  have hN : 2 ≤ span χ.D := Words.two_le_span_of_two_le_card hD hcD
  have hwp : χ.ω.width < p := width_lt_of_legal hω hp
  obtain ⟨t0, ht0⟩ := hF
  have hcells : PF.cells = translate (-v + t0) (χ.ω.compose χ.D) := by
    rw [eq_translate_symm hFv, ht0, translate_translate_eq]
    rfl
  have hsPF := prof_span_of_composite hω hp hD hcells
  have hpP : p ≤ Prof.span PF := by
    have : p ≤ span χ.D * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  exact mateEnds_of_orientation (R := χ.D) (M := span χ.D) hω hp hp2 hD
    ⟨hD, hcD, hcE, hω⟩ (Chart.IsProperLegal.rotate ⟨hD, hcD, hcE, hω⟩) hN hwp rfl
    (by omega) (by rw [hm, hsPF]) _ hcells hpP h

end SkewRestorationClock.Windows
