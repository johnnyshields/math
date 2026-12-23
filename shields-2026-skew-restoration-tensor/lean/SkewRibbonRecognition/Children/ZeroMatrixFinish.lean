-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/ZeroMatrixFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/ZeroMatrixFinish.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/ZeroMatrixFinish.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.AlignedWhole

/-!
# The whole-parent zero-matrix finish

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The whole-parent zero-matrix finish"
(`sec:boundary`, `ge:zero-matrix-finish`), the assembly after the mixed residue fold.

The fold of `ph:zero-matrix` supplies a proper legal chart `χ` of `J` (a period-`g` factorization
`J = A_J ∘_κ K`, `g ∣ r`, `g < r`).  Given sources `E = V ∘_μ J` and `U = V' ∘_μ' J` whose marks
have periods divisible by `g` and strictly above `g`, neither displayed chart is source-minimal
(the held minima improve), both whole parents have proper legal charts through the same full
`(K, κ)` with strictly smaller outers, and equal whole Schur functions give equal genuine outer
Schur functions, so the mate lies in the fiber of any source-minimal chart of `E`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`ge:zero-matrix-finish`**, the assembly from the fold chart of `J`. -/
theorem zero_matrix_finish {χ : Chart} (hχ : χ.IsProperLegal) {μ μ' : MarkedInner}
    (hμ : μ.IsLegal) (hμ' : μ'.IsLegal) (hE : μ.E = χ.parent) (hE' : μ'.E = χ.parent)
    (hd : χ.period ∣ μ.period) (hd' : χ.period ∣ μ'.period)
    (hlt : χ.period < μ.period) (hlt' : χ.period < μ'.period) {V V' : Diagram}
    (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V') (hV2 : 2 ≤ V.card) (hV2' : 2 ≤ V'.card)
    (hs : cellSchur (μ.compose V) = cellSchur (μ'.compose V')) :
    ¬ (Chart.mk V μ).IsSourceMinimal (μ.compose V) ∧
    ¬ (Chart.mk V' μ').IsSourceMinimal (μ'.compose V') ∧
    ∃ B B' : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧ (Chart.mk B' χ.ω).IsProperLegal ∧
      (Chart.mk B χ.ω).IsChartOf (μ.compose V) ∧ (Chart.mk B' χ.ω).IsChartOf (μ'.compose V') ∧
      B.card < (μ.compose V).card ∧ B'.card < (μ'.compose V').card ∧
      cellSchur B = cellSchur B' :=
  ⟨aligned_finish_not_minimal hχ hμ hE hd hlt hV, aligned_finish_not_minimal hχ hμ' hE' hd' hlt' hV',
    aligned_finish_whole hχ hμ hμ' hE hE' hd hd' hV hV' hV2 hV2' hs⟩

end SkewRibbonRecognition
