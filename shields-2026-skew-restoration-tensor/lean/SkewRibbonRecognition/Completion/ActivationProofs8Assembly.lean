-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs8Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs8Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs8Assembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5Assembly
import SkewRibbonRecognition.Completion.ActivationProofs7Degree

/-!
# The mixed current from the two compound identities, on a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` (`sec:comparison`), the mixed
upper.  `currentEq_of_compound` states the closing step on the sources `E` and `U` of a landing:
the two compound identities `k T_Q(E) - e A = c` and `k T_Q(U) - e A' = c`, with a common nonzero
`k` of ordinary degree at most the row count, give `CurrentEq L`.  The remaining input of
`MixedUpperInput` is therefore the production of `k`, `A`, `A'` and `c` from the actual mixed
marks, which `mixedUpperInput_of_compound` isolates as its hypothesis.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing MvPolynomial Matrix

/-- The common data the compound identities of a mixed upper must supply on a landing. -/
def CompoundData (L : LandingData) : Prop :=
  ∃ k A A' c : Lambda, k ≠ 0 ∧ k.totalDegree ≤ (cellProfile L.E).1 ∧
    k * diagramRaisedTrace L.E L.Q - (cellProfile L.E).2.schur * A = c ∧
    k * diagramRaisedTrace L.U L.Q - (cellProfile L.U).2.schur * A' = c

/-- **`ph:current` at a mixed upper, from the compound identities.** -/
theorem currentEq_of_compound (L : LandingData) (hQ : L.Q ≠ 0) (h : CompoundData L) :
    CurrentEq L := by
  obtain ⟨k, A, A', c, hk, hkdeg, h1, h2⟩ := h
  have hE : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose L.connV
  have hU : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose L.connV'
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  rw [cellSchur_of_isConnectedSkew hE, cellSchur_of_isConnectedSkew hU] at hs
  unfold CurrentEq diagramRaisedTrace
  unfold diagramRaisedTrace at h1 h2
  exact raisedTrace_eq_of_compound _ _ hs L.Q hQ k A A' c hk hkdeg h1 h2

/-- The raised width `Q = S - w` of a landing is positive. -/
theorem landing_Q_pos (L : LandingData) : 0 < L.Q := by
  have h1 := L.w_lt
  obtain ⟨hr, hsp⟩ := period_span L.legal
  have : (span L.μ.E : ℤ) ≤ span L.E := by
    unfold LandingData.E
    rw [MarkedInner.span_compose L.connV L.legal]
    have := L.span_ge
    nlinarith [L.legal.period_pos]
  unfold LandingData.Q LandingData.S
  omega

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`MixedUpperInput` from the compound data.**  What remains of the mixed upper is the
production of the common `k`, `A`, `A'`, `c` of `CompoundData` at every matched mixed pair. -/
theorem mixedUpperInput_of_compound
    (hC : ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp' L ω ω' → ω.W.Nonempty →
      ω.case.IsMixed → CompoundData L) : MixedUpperInput :=
  fun L ω ω' h hW hm => currentEq_of_compound L (landing_Q_pos L).ne' (hC L ω ω' h hW hm)

/-- `PhActivation'` from the compound data. -/
theorem phActivation_of_compound
    (hC : ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp' L ω ω' → ω.W.Nonempty →
      ω.case.IsMixed → CompoundData L) : PhActivation' :=
  phActivation_of_mixed (mixedUpperInput_of_compound hC)

end SkewRibbonRecognition
