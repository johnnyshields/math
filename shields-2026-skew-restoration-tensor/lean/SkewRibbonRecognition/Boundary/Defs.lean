-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/Defs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/Defs.lean (dependency closure of the cell admission)
import SkewGluing.Coding.Words
import SkewGluing.Aligned

/-!
# Closed words and the rectangle statement

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Actual children and recovery from the two
boundary words" and "A finite closed-word rectangle construction" (`sec:children`,
`ge:rectangle`).

For a connected diagram `P` of span `N`, the closed membership words are
`X_P(k) = B_k` and `Y_P(k) = A_k` for `0 < k < N`, with `X_P(0) = Y_P(N) = 0` and
`Y_P(0) = X_P(N) = 1` (`closedX`, `closedY`), and `h_P(k) = ∑_{i ≤ k} (Y_P(i) - X_P(i))`
(`closedHeight`).  `RectangleStatement` is `ge:rectangle` as a proposition, so that a consumer can
take it as an argument and the proof can be supplied against exactly this statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- The closed row word `X_P`: `X_P(k) = B_k` in the interior, `0` at `0` and `1` at `N`. -/
def closedX (P : Diagram) (k : ℕ) : ℤ :=
  if k = 0 then 0 else if k = span P then 1 else wordB P k

/-- The closed column word `Y_P`: `Y_P(k) = A_k` in the interior, `1` at `0` and `0` at `N`. -/
def closedY (P : Diagram) (k : ℕ) : ℤ :=
  if k = 0 then 1 else if k = span P then 0 else wordA P k

/-- The height `h_P(k) = ∑_{i ≤ k} (Y_P(i) - X_P(i))`. -/
def closedHeight (P : Diagram) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), (closedY P i - closedX P i)

/-- `P` is a rectangle: a full block of rows and columns. -/
def IsRectangleDiagram (P : Diagram) : Prop :=
  ∃ a b c d : ℤ, a ≤ b ∧ c ≤ d ∧ P = Finset.product (Finset.Icc a b) (Finset.Icc c d)

/-- **`ge:rectangle`.**  A connected diagram of span `N = m g + a` whose two closed words differ
under the shift `g` by single unit errors at `s` and `t`, and whose height at `g - 1` is one, is an
actual composition of a rectangle through a legal ordinary or EMPTY inner of period `g` and width
`a`; for `g ≥ 2` both factors are proper and strictly smaller in area, and for `g = 1` the diagram
is itself a rectangle. -/
def RectangleStatement : Prop :=
  ∀ (P : Diagram) (g m a s t : ℕ), IsConnectedSkew P → 1 ≤ g → g < span P →
    span P = m * g + a → 2 ≤ m → a < g → closedHeight P (g - 1) = 1 →
    (∀ x, x + g ≤ span P → closedX P (x + g) - closedX P x = if x = s then 1 else 0) →
    (∀ x, x + g ≤ span P → closedY P (x + g) - closedY P x = if x = t then -1 else 0) →
    (2 ≤ g → ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf P ∧ χ.period = g ∧
        ¬ χ.ω.case.IsMixed ∧ χ.ω.width = a ∧ IsRectangleDiagram χ.D ∧
        χ.ω.E.card < P.card ∧ χ.D.card < P.card) ∧
      (g = 1 → IsRectangleDiagram P)

end SkewRibbonRecognition
