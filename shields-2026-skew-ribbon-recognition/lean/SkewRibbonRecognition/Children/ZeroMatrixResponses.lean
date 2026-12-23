/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.ZeroMatrixFold
import SkewRibbonRecognition.Cofaces.NativeFold

/-!
# The zero-matrix finish from the zero responses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`, `ph:zero-matrix` and
`ge:zero-matrix-finish` (`sec:comparison`, `sec:boundary`), composed: at a type-(d) finer with
`0 ≤ w < r`, `w ≠ v`, the mate implications on the source, the zero row responses and the
zero-matrix column equations give the native closures (`native_closures_of_zero_matrix`), and
these give the fold chart of `J` of period `gcd(r, v - w)` and the conclusions of
`zero_matrix_finish_of_closures`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:zero-matrix` → `ge:zero-matrix-finish`.**  The zero responses at a type-(d) finer give
the fold chart of `J` and the zero-matrix finish, with `δ = v - w`. -/
theorem zero_matrix_finish_of_responses {μ : MarkedInner} {s t : ℤ} {D : Diagram} {w : ℕ}
    (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowResp : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      ZeroRowResponse (cellProfile μ.E).2 ((μ.width : ℤ) - w) i)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i)
    (hδ : ¬ (μ.period.toNat : ℤ) ∣ ((μ.width : ℤ) - w))
    (hv : μ.width ∈ mixRowSet μ.E μ.period.toNat) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.parent = μ.E ∧
      χ.period = Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧ χ.ω.case = .d ∧
      χ.ω.width = μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      χ.ω.E.card < μ.E.card ∧ χ.D.card < μ.E.card ∧
      (∀ V : Diagram, IsConnectedSkew V → 2 ≤ V.card →
        (∃ B : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧
          (Chart.mk B χ.ω).IsChartOf (μ.compose V) ∧ B.card < (μ.compose V).card) ∧
        ¬ (Chart.mk V μ).IsSourceMinimal (μ.compose V)) ∧
      ∀ {η η' : MarkedInner}, η.IsLegal → η'.IsLegal → η.E = μ.E → η'.E = μ.E →
        χ.period ∣ η.period → χ.period ∣ η'.period → χ.period < η.period →
        χ.period < η'.period → ∀ {V V' : Diagram}, IsConnectedSkew V → IsConnectedSkew V' →
        2 ≤ V.card → 2 ≤ V'.card → cellSchur (η.compose V) = cellSchur (η'.compose V') →
        ¬ (Chart.mk V η).IsSourceMinimal (η.compose V) ∧
        ¬ (Chart.mk V' η').IsSourceMinimal (η'.compose V') ∧
        ∃ B B' : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧ (Chart.mk B' χ.ω).IsProperLegal ∧
          (Chart.mk B χ.ω).IsChartOf (η.compose V) ∧
          (Chart.mk B' χ.ω).IsChartOf (η'.compose V') ∧
          B.card < (η.compose V).card ∧ B'.card < (η'.compose V').card ∧
          cellSchur B = cellSchur B' := by
  obtain ⟨hrows, hcols⟩ := native_closures_of_zero_matrix hμ hW hcd hph hD hM hw hwv hmates
    hrowResp hcolEq
  exact zero_matrix_finish_of_closures hμ hW hcd hph hδ hv hrows hcols

end SkewRibbonRecognition
