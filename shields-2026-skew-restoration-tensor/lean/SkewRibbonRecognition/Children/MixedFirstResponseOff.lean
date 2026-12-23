-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedFirstResponseOff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedFirstResponseOff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedFirstResponseOff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.RecognitionFinal
import SkewRibbonRecognition.Children.SplLinePrivateCtx
import SkewRibbonRecognition.Children.MixedResidualsOff
import SkewRibbonRecognition.Cofaces.ToepMixedFirstResponse

/-!
# The mixed first response off the main fiber, from named residuals

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`, `ph:CF0`.

* `MixedCF0InputOff`: the `δ > 0` half, an active pair on the weight line with the two equations
  `ph:CF0`, off the main fiber.
* `PrivateAtActiveNegOff`: the `δ < 0` private gate.
* `mixedFirstResponseAOff_of_residuals`: `MixedFirstResponseAOff` from those two.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The `δ > 0` half of the mixed first response off the main fiber. -/
def MixedCF0InputOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ MainFiber H χ → L.μ.case = .d → 0 < L.w → landingAct L → 0 < L.δ →
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ActiveGGAt L s t j k ∧ MixedCF0 L.μ s t j k

/-- **The `δ < 0` half of `MixedFirstResponseAOff`** from the private gate: the activation statement
is `matchedUpper_of_branch` off the main fiber. -/
theorem mixedFirstResponse_neg_of_gate_off (hGate : PrivateAtActiveNegOff)
    (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (hb : BranchCtx n F H χ ψ L)
    (hmf : ¬ MainFiber H χ) (hcd : L.μ.case = .d) (hw : 0 < L.w) (hact : landingAct L)
    (hδ : L.δ < 0) :
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ActiveGGAt L s t j k ∧ PrivateMixed L.μ L.δ j k := by
  have hA := activationStatement_of_matched_normalized (matchedUpper_of_branch hb hmf)
  obtain ⟨s, t, hph, hact⟩ := hact
  have hmix : L.μ.case.IsMixed := by rw [hcd]; exact Or.inr rfl
  rw [if_pos hmix] at hact
  obtain ⟨σ, hσ, a, b, hne⟩ := hact
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hcd)
  have hph' : L.μ.IsPhases s t := by
    rcases hph with ⟨h0, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hW)
    · exact h
  have hAct : ActiveGGAt L s t a.val b.val := ⟨σ, hσ, a, b, rfl, rfl, hne⟩
  have hpriv := hGate n F H χ ψ L s t a.val b.val hb hmf hcd hw hδ hph' hAct
  exact ⟨s, t, a.val, b.val, hph',
    activeOnLine_private_one hA.2.1 hA.1 n F H χ ψ s t a.val b.val hb hcd hw hph' hAct hpriv,
    hAct, hpriv⟩

theorem mixedFirstResponseAOff_of_residuals (hGate : PrivateAtActiveNegOff)
    (hCF0 : MixedCF0InputOff) : MixedFirstResponseAOff := by
  intro n F H χ ψ L hb hmf hcd hw hact
  have hne : L.δ ≠ 0 := by
    have : L.w ≠ L.μ.width := L.w_ne
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    omega
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨s, t, j, k, hph, hjk, hA, hpr⟩ :=
      mixedFirstResponse_neg_of_gate_off hGate n F H χ ψ L hb hmf hcd hw hact hneg
    exact ⟨s, t, j, k, hph, hjk, hA, Or.inr ⟨hneg, hpr⟩⟩
  · obtain ⟨s, t, j, k, hph, hjk, hA, hcf⟩ := hCF0 n F H χ ψ L hb hmf hcd hw hact hpos
    exact ⟨s, t, j, k, hph, hjk, hA, Or.inl ⟨hpos, hcf⟩⟩

end SkewRibbonRecognition
