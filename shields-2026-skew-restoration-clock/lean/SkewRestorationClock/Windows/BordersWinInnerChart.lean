/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinInnerHeights
import SkewRestorationClock.Words.Chart

/-!
# A producer of the inner of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "the inners of all the noncell charts and the cell components themselves are a
single literal diagram `K` up to translation."

`innerWords_of_chart`: if the mate has a proper legal chart `χ` of pitch `p` and width `w`
(`χ.IsChartOf PH.cells`), of span `M p + w` with `M ≥ 2`, then `InnerWords p M w PH.cells χ.ω.E`
(`chart_inner_words`).  `innerWords_of_composite`: the special case in which the mate is a
translate of a composite `ω ∘ D`.  `mateEnds_of_chart`: with the legality of the inner, both heights
of the mate and the end selections follow.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

variable {n : ℕ}

/-- **`InnerWords` of a mate with a chart.** -/
theorem innerWords_of_chart {PH : Profile n} {χ : Chart} {p M w : ℕ}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf PH.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hsP : Prof.span PH = M * p + w) : InnerWords p M w PH.cells χ.ω.E := by
  have hN : span PH.cells = M * p + w := by rw [Prof.span_cells]; exact hsP
  exact chart_inner_words (Profile.isConnectedSkew_cells PH) hχ hch hper hwid hp hM hw hN

/-- **`InnerWords` of a mate that is a translate of a composite `ω ∘ D`.** -/
theorem innerWords_of_composite {PH : Profile n} {ω : MarkedInner} {D : Diagram} {p M w : ℕ}
    (hχ : (Chart.mk D ω).IsProperLegal) (t : ℤ × ℤ)
    (hcells : PH.cells = SkewGluing.translate t (ω.compose D)) (hper : ω.period = p)
    (hwid : ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hsP : Prof.span PH = M * p + w) : InnerWords p M w PH.cells ω.E :=
  innerWords_of_chart (χ := Chart.mk D ω) hχ ⟨t, hcells⟩ (by simpa [Chart.period] using hper)
    hwid hp hM hw hsP

/-- **The heights of the mate from a chart**: `H_PH(w) = 1` and `H_PH(M p - 1) = 1`. -/
theorem heightB_ends_of_chart {PH : Profile n} {ω : MarkedInner} {D : Diagram} {p M w : ℕ}
    (hχ : (Chart.mk D ω).IsProperLegal) (t : ℤ × ℤ)
    (hcells : PH.cells = SkewGluing.translate t (ω.compose D)) (hper : ω.period = p)
    (hwid : ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hsP : Prof.span PH = M * p + w) :
    heightB PH.cells w = 1 ∧ heightB PH.cells (M * p - 1) = 1 := by
  have hin := innerWords_of_composite hχ t hcells hper hwid hp hM hw hsP
  subst hwid
  exact heightB_ends_of_inner hχ.2.2.2 hper hw (by omega) hsP hin

end SkewRestorationClock.Windows
