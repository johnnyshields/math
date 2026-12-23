-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedFirstResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedFirstResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedFirstResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActiveInterface
import SkewRibbonRecognition.Children.MixedSkewProof

/-!
# `MixedFirstResponseA` from its named premises

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:CF0`,
`ph:mixed-native`: the mixed first response produces an active pair `(j, k)` on the weight line
`j + k = r + s + t + δ`, with the two equations `ph:CF0` at `δ > 0` and the private gate at
`δ < 0`.  The `δ < 0` half is proved (`mixedFirstResponse_neg'`) from the weight line
(`MixedActiveOnLine`) and the gate for `s + t > v` (`MixedGateBig`).  The `δ > 0` half is the
statement `MixedCF0Input`.

* `MixedCF0Input`: the `δ > 0` half, as a Prop quantified over landings.
* `mixedFirstResponseA_of_premises`: `MixedFirstResponseA` from the current equality, the weight
  line, the gate, the landing shapes and `MixedCF0Input`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The `δ > 0` half of the mixed first response**: an active pair on the weight line satisfying
the two equations `ph:CF0`. -/
def MixedCF0Input : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → landingAct L → 0 < L.δ →
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ActiveGGAt L s t j k ∧ MixedCF0 L.μ s t j k

/-- **`MixedFirstResponseA` from its named premises.**  The premises are `CurrentEq` on the branch
context, the weight line `MixedActiveOnLine`, the gate `MixedGateBig`, the landing shapes
`LandingShapesCur`, and the `δ > 0` half `MixedCF0Input`. -/
theorem mixedFirstResponseA_of_premises
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L)
    (hLine : MixedActiveOnLine) (hBig : MixedGateBig) (hSh : LandingShapesCur)
    (hCF0 : MixedCF0Input) : MixedFirstResponseA := by
  intro n F H χ ψ L hb hcd hw hact
  have hne : L.δ ≠ 0 := by
    have : L.w ≠ L.μ.width := L.w_ne
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    omega
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨s, t, j, k, hph, hjk, hA, hpr⟩ :=
      mixedFirstResponse_neg' hLine hBig hSh n F H χ ψ L hb (hCur n F H χ ψ L hb) hcd hw hact hneg
    exact ⟨s, t, j, k, hph, hjk, hA, Or.inr ⟨hneg, hpr⟩⟩
  · obtain ⟨s, t, j, k, hph, hjk, hA, hcf⟩ := hCF0 n F H χ ψ L hb hcd hw hact hpos
    exact ⟨s, t, j, k, hph, hjk, hA, Or.inl ⟨hpos, hcf⟩⟩

end SkewRibbonRecognition
