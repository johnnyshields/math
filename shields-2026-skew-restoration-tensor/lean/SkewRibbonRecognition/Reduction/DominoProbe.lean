-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/DominoProbe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/DominoProbe.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/DominoProbe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.Readout
import SkewRibbonRecognition.Comparison.Defs

/-!
# The domino probe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`).

`MainFiber` is the conclusion `H ∈ 𝓕(ω, s_D)` of `thm:recognition`.  The two clauses of
`rt:domino-probe` are stated as propositions about original charts of equal period:
`DominoProbeLarge` for an outer with at least three cells, `DominoProbeSmall` for a two-cell outer
whose opposite domino probe has area below the original parent.

The nonvanishing `γ = p χ(m) + (θ/2) χ(m-2,2) ≠ 0` that makes the probe readable is proved from
`|θ| < p`, `χ(m) = ±1` and `|χ(m-2,2)| ≤ 2`.  The two propositions are not proved here: their
proofs need the ribbon character values `χ(m)` and `χ(m-2,2)` and the weight-two expansion of
the covariance operators.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan

/-- The conclusion of `thm:recognition`: the second diagram lies in the fiber of the prescribed
marked inner of the first chart at its outer function. -/
def MainFiber (H : Diagram) (χ : Chart) : Prop :=
  H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- The column of two cells. -/
def col2 : Diagram := {(0, 0), (1, 0)}

/-- The opposite domino of a two-cell ribbon outer: the column domino of a row, the row domino of a
column. -/
noncomputable def oppositeDomino (D : Diagram) : Diagram :=
  open Classical in if IsRowDiagram D then col2 else Comparison.row2

/-- **`rt:domino-probe`, the clause for outers with at least three cells.** -/
def DominoProbeLarge : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    3 ≤ χ.D.card → MainFiber H χ

/-- **`rt:domino-probe`, the clause for a two-cell outer**: it holds when the opposite domino
probe is strictly smaller than the original parent. -/
def DominoProbeSmall : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    χ.D.card = 2 → (χ.ω.compose (oppositeDomino χ.D)).card < F.card → MainFiber H χ

/-- Nonvanishing of the domino coefficient `γ = p χ(m) + (θ/2) χ(m-2,2)`. -/
theorem domino_gamma_ne_zero {p θ c₁ c₂ : ℚ} (hp : 0 < p) (hθ : |θ| < p)
    (h1 : c₁ = 1 ∨ c₁ = -1) (h2 : |c₂| ≤ 2) : p * c₁ + θ / 2 * c₂ ≠ 0 := by
  intro h
  have h3 : |θ / 2 * c₂| ≤ |θ| := by
    rw [abs_mul, abs_div, abs_two]
    have := abs_nonneg θ
    have : |θ| / 2 * |c₂| ≤ |θ| / 2 * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have h4 : |p * c₁| = p := by
    rcases h1 with rfl | rfl <;> simp [abs_of_pos hp]
  have : p * c₁ = -(θ / 2 * c₂) := by linarith
  have h5 : p = |θ / 2 * c₂| := by rw [← h4, this, abs_neg]
  linarith

end SkewRibbonRecognition
