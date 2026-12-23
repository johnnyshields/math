/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyFSmall.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersDeriv

/-!
# Negation of a small element

`FSmall f x` (Windows) says `x ∈ f Λ_{(f)}`; it is stable under negation.  The other closure
properties (sums, products with regular elements, derivatives along tangent directions) are in
`Compensation.Comp2FSmall` and the series-level versions in `Grid.SmallSeries` and
`Compensation.Comp2LogDeriv`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {f : Lambda}

theorem FSmall.neg (hf : Prime f) {x : LambdaField} (hx : FSmall f x) : FSmall f (-x) := by
  have := FSmall.sub hf (FSmall.zero hf) hx
  simpa using this

end SkewRestorationClock.Windows
