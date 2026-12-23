/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2LemPrivatePeriod
import SkewRestorationClock.Domino.PrivateProp

/-!
# `prop:private-period`: the proposition for every strip, and `LemPrivatePeriod`

With `Compensation.stripFixedTemplate` (the union at the fixed point `e(d - 2) = d` is a template),
`StripLeast` holds for every strip, so the equivalence and the least clause of `prop:private-period`
hold for every strip, and the consumer `LemPrivatePeriod` of the replacement step holds.

* `privatePeriod_tfae_all`, `privatePeriod_least_all`: the proposition, from
  `Compensation.stripLeast_all` (`Comp2LemPrivatePeriod`, which also proves `LemPrivatePeriod`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

theorem privatePeriod_tfae_all (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g D : ℕ}
    (hg : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p) :
    List.TFAE
      [PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2),
       ∀ N : ℤ, PrivJoint g D (cycProj S.L jtSeries S.û) N,
       ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d] :=
  privatePeriod_tfae hp S (Compensation.stripLeast_all hp S) hg hgD hDp

theorem privatePeriod_least_all (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g D : ℕ}
    (hg : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p)
    (h : PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2)) :
    ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d ∧
      (∀ N : ℤ, OffGridPeriodic N d (cycProj S.L jtSeries S.û)) ∧
      (∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) → d ≤ c) ∧
      (∀ c : ℕ, 0 < c → g ∣ c → (∀ N : ℤ, PrivJoint g c (cycProj S.L jtSeries S.û) N) → d ≤ c) ∧
      (∀ d' : ℕ, g ∣ d' → d' ∣ D → StripTmpl S d' → d ≤ d') :=
  privatePeriod_least hp S (Compensation.stripLeast_all hp S) hg hgD hDp h

end SkewRestorationClock.Domino
