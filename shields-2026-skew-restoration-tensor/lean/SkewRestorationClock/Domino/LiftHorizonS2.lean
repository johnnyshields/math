/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LiftHorizonS2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.HorizonShift
import SkewRestorationClock.Domino.LiftHorizonS

/-!
# The unconditional part of `lem:lift-horizon` over `ShiftContext`

`liftHorizonS_basic`: from `thm:pitch`, in every `ShiftContext` the two strip products agree through
physical degree `2p + w`, the paired projection identity and its mixed derivative hold through that
degree, and the compensated sum vanishes through signed degree `p + w + 1`.  The reflections of
`Z`, `B₀`, `C + C'` and `eq:triple` through signed degree `p + w + 1` are in `LiftHorizonS3` and
`LiftHorizonS4` (`levelSkewHorizon_ofS`, `horizonTriple_of_pitchS` stop at `p`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem liftHorizonS_basic (hThm : ThmPitch) :
    ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
        (∀ n, n ≤ 2 * p + w →
          coeff n (jtSeries * (S₁.U * S₂.U)) = coeff n (jtSeries * (S₃.U * S₄.U))) ∧
        (∀ k n, n ≤ 2 * p + w →
          coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
            cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0) ∧
        (∀ (f y : LambdaField⟦X⟧) n, n ≤ 2 * p + w →
          coeff n (cycApply (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
            (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) y) = 0) ∧
        (∀ (v : ℤ) (c : ℕ), v ≤ (p : ℤ) + w + 1 → sLevel (compSum S₁ S₂ S₃ S₄) v c = 0) := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hPS := horizonPeriodSum_of_pitchS hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hp : 0 < p := by have := ctx.setting.hp; omega
  exact ⟨horizonProductsS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx, hPS,
    horizonMotion_ofS (horizonPeriodSum_of_pitchS hThm) p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx,
    fun v c hv => compSum_level_zero hp S₁ S₂ S₃ S₄ hPS v c hv⟩

end SkewRestorationClock.Domino
