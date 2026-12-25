/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal2.Poles

/-!
# The alternating signal statement

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: the common change of variable has no
odd offset through `N - m`, hence for one of the two orders no odd proper date is bad.
-/

namespace SkewExistenceAyb.Signal2

open SkewExistenceAyb.Signal SkewExistenceAyb.Induction
open PowerSeries (coeff)

/-- **`subsec:alternating`**: the common change of variable has no odd offset through `N - m`. -/
theorem noOddOffset : NoOddOffsetStatement := by
  intro N _ _ F B _ h m n Q t q₀ mN nm _ data X' Y' ch ε ε0 me co Qe q2 low slice φ hφ rep s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro sc os
    have d : Offsets h m n Q t q₀ X' Y' ε φ s :=
      { mN := mN
        nm := nm
        data := data
        changed := ch
        even_m := me
        odd_deficit := co
        even_Q := Qe
        two_dvd := q2
        low := low
        slice := slice
        tangent := hφ
        rep := rep
        odd := os
        le := sc
        below := fun r rs or => ih r rs (by omega) or }
    exact offset_eq_zero d ε0

/-- **The alternating signal statement** of `subsec:alternating`: at period two, for one of the two
orders of the pair no odd proper date is bad. -/
theorem alternatingSignal : AlternatingSignalStatement :=
  alternatingSignal_iff_noOddOffset.mpr noOddOffset

/-- The layer at period two: one label of one of the two words alternates. -/
theorem alternating : AlternatingStatement :=
  alternating_of_signal alternatingSignal

end SkewExistenceAyb.Signal2
