/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2LemPrivatePeriod.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2FixedTemplate

/-!
# `prop:private-period` as `LemPrivatePeriod`

`lemPrivatePeriod`: the least-period assertion of `prop:private-period` for the four strips of every
`SubgroupContext`, from `stripFixedTemplate` (`Comp2FixedTemplate`) through
`lemPrivatePeriod_of_fixedTemplate` (`Domino/PrivateLeast`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators

/-- **`StripLeast` for every strip** of positive size, with no `SubgroupContext`: the proof of
`lemPrivatePeriod` uses the context only for `2 ≤ p`. -/
theorem stripLeast_all {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) : StripLeast S :=
  stripLeast_of_fixedTemplate hp S (stripFixedTemplate hp S)

theorem lemPrivatePeriod : LemPrivatePeriod :=
  lemPrivatePeriod_of_fixedTemplate
    fun p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS =>
      stripFixedTemplate (by have := ctx.setting.shift.hp; omega) S

end SkewRestorationClock.Compensation
