/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedBridge4.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SignedBridge3
import SkewRestorationClock.Domino.LevelSkewHorizon

/-!
# `SignedRegular` from `HorizonTriple`, the level skew and the leading lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`).

`signedInput_of_ctx`: `SignedInput` for the red and blue matrices of a `LiftContext`, from
`thm:pitch` (through `HorizonTriple` and the level skew).  `LeadingListsOfCtx` is the output of
`lem:leading` for every lift context (`LeadLists`); `signedRegular_of_lead` proves `SignedRegular`
from it.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- **`lem:leading` for the lists of every lift context**: the leading lists `Z_{-h}`, `(B₀)_{-b}`
have the form of `eq:split-leading` and the active shift `x` of the context generates the lift
cycle with `p`. -/
def LeadingListsOfCtx : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      LeadLists p q w h b x (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄)

theorem signedInput_of_ctx (hThm : ThmPitch) {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    SignedInput p q w h b (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) := by
  have hSk := levelSkewHorizon_of hThm lastHeadGeometry p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hHT := horizonTriple_of_pitch hThm p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hp : 0 < p := by have := ctx.setting.hp; omega
  exact
    { hp := hp
      hq := by have := ctx.setting.hq; omega
      hqp := ctx.setting.hqd
      hhw := ctx.setting.hhw
      skewZ := hSk.1
      skewB := hSk.2
      triple := hHT }

/-- **`SignedRegular` from `thm:pitch` and the leading lists.** -/
theorem signedRegular_of_lead (hThm : ThmPitch) (hLead : LeadingListsOfCtx) : SignedRegular := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have I := signedInput_of_ctx hThm ctx
  have Ld := hLead p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have key := signed_induction I Ld (L := depthL1 p w q h b x) le_rfl
  refine ⟨fun v hv hvL => ?_, fun u hu huL => ?_⟩
  · have := (key (v - b) (by omega) (by omega)).1
    rw [show v - (b : ℤ) + b = v by ring] at this
    exact this
  · have := (key (u - h) (by omega) (by omega)).2
    rw [show u - (h : ℤ) + h = u by ring] at this
    exact this

end SkewRestorationClock.Domino
