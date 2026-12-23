-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MixedHalfTurn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MixedHalfTurn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MixedHalfTurn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActiveInterface
import SkewRibbonRecognition.Comparison.LandingStageC5Half

/-!
# The mixed private children at a half-turn coarse pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` and `ph:matrix-powers`:
at a positive mixed finer, a nonzero `GG` entry of the first matrix earns `V' = V*`.  The stationary
packet (`ph:stationary-packet`, `ph:vanishing`) is stated "on the nonzero mixed branch, let
`V' = V*`", so the private-children input splits into two statements:

* `MixedMatrixPowers`: an active `GG` pair forces a half-turn coarse pair (`ph:matrix-powers`).
  The finite algebra of its proof is `Completion/MatrixPowersAlgebra.lean`; the chart-side input,
  the two cutoff equations of the mixed finite block, is not yet formalized.
* `MixedPrivateChildrenHT`: `MixedPrivateChildrenA` with the extra premise `HalfTurnPair L`.

`mixedPrivateChildrenA_of_halfTurn` assembles them.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:matrix-powers`**: an active mixed `GG` pair forces `V' = V*`. -/
def MixedMatrixPowers : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → HalfTurnPair L

/-- **`ph:vanishing`, `ph:two-copy-equation` at a half-turn coarse pair.** -/
def MixedPrivateChildrenHT : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k →
    HalfTurnPair L →
    ∃ (h k' b : ℕ) (S T : Diagram),
      L.μ.width < h ∧ h < L.μ.period.toNat ∧ L.μ.period.toNat + L.μ.width - h ≤ b ∧
      b < L.μ.period.toNat ∧ L.μ.width < k' ∧ k' ≤ h ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧
      span S = L.μ.period.toNat + h ∧ span T = L.μ.period.toNat + h ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX S x = closedX (L.μ.compose row2) x) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY S x =
        closedY (L.μ.compose row2) x - if x = L.μ.period.toNat + k' then 1 else 0) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX T x =
        closedX (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h))) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY T x =
        closedY (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h)) +
          if x + (L.μ.period.toNat + L.μ.width - h) = b then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < n

theorem mixedPrivateChildrenA_of_halfTurn (hHT : MixedPrivateChildrenHT)
    (hMP : MixedMatrixPowers) : MixedPrivateChildrenA := by
  intro n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv
  exact hHT n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv
    (hMP n F H χ ψ L s t j k hb hc hw hact hph hjk hAct)

end SkewRibbonRecognition
