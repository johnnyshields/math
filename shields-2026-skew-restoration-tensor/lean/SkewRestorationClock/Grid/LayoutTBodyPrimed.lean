/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LayoutTBodyPrimed.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.LayoutTSource

/-!
# The per-chart body of `NonribbonLayoutT'`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) and «Whole components and the two end windows» (`lem:windows`).

`NonribbonLayoutTBody' F χ p H` is the statement `NonribbonLayoutT'` makes at one chart `χ` of the
parent `F`, pitch `p`, and one connected Schur mate `H`; `nonribbonLayoutT'_iff_body` says
that `NonribbonLayoutT'` is the universal statement of this body.  As in `NonribbonLayoutTBody`
(`Grid/LayoutTNarrow`), the body is separate from the induction hypothesis and the chart premises,
and the stationary blocks of conjunct 3 are required for the profiles `PF` with
`F = translate u PF.cells`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

/-- **The body of `NonribbonLayoutT'` at one chart and one mate.** -/
def NonribbonLayoutTBody' (F : Diagram) (χ : Chart) (p : ℕ) (H : Diagram) : Prop :=
  ∃ (K : Diagram) (large : ℕ → ℕ → Prop),
    (∀ a l, large a l → ∀ i, a ≤ i → i < a + l →
      Grid.PrivateWindowWords H K p χ.ω.width i) ∧
    (∀ i < span χ.D, (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
      (i = 0 ∨ ¬ ∀ a l, large a l → ¬ (a ≤ i - 1 ∧ i - 1 < a + l)) →
      Grid.PrivateWindowWords H K p χ.ω.width i) ∧
    ∀ {m : ℕ} (PH : Profile (m + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ i, i + 1 < span χ.D → (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
        (∀ a l, large a l → ¬ (a ≤ i + 1 ∧ i + 1 < a + l)) →
        χ.ω.width + 2 ≤ p →
        ∃ j₀ M : ℕ, j₀ ≤ i ∧ i < j₀ + M ∧ j₀ + M + 1 ≤ span χ.D ∧
          (∀ k, j₀ ≤ k → k ≤ j₀ + M →
            heightB χ.D k = 1 ∧ heightB χ.D (span χ.D - k - 1) = 1) ∧
          (∀ (PF : Profile (m + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
            F = translate u PF.cells → PF.schur = PH.schur → ∀ i ≤ M,
            blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
              ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
              (p - χ.ω.width - 2 + 1) =
            blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
              ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p)
              (p - χ.ω.width - 2 + 1)) ∧
          (∀ (PF : Profile (m + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
            F = translate u PF.cells → PF.schur = PH.schur → ∀ i ≤ M,
            blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
              ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
              (p - χ.ω.width - 2 + 1) =
            blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
              ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p)
              (p - χ.ω.width - 2 + 1)) ∧
          (∀ v', v' < p - χ.ω.width - 2 + 1 →
            Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
                blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                  ((χ.ω.width + 1) + j₀ * p + M * p) ((χ.ω.width + 1) + j₀ * p + M * p)
                  (p - χ.ω.width - 2 + 1)) =
              Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
                blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                  ((χ.ω.width + 1) + j₀ * p + 0 * p) ((χ.ω.width + 1) + j₀ * p + 0 * p)
                  (p - χ.ω.width - 2 + 1)))

theorem nonribbonLayoutT'_iff_body : NonribbonLayoutT' ↔
    ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
      ∀ (F : Diagram) (χ : Chart) (p : ℕ) (_ : IsProperLegalOfPitch χ p) (_ : χ.IsChartOf F),
        F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
          cellSchur H = cellSchur F → NonribbonLayoutTBody' F χ p H :=
  Iff.rfl

end SkewRestorationClock.Ribbon
