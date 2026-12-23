/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedPitch.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.MixedAssembly
import SkewRestorationClock.Domino.SeatLower
import SkewRestorationClock.Domino.TildeAtExp
import SkewRestorationClock.Domino.OddBridge

/-!
# `lem:order-two` from `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "In a domino comparison with a source minimum and both colors
present one cannot have \(q=2\)."

The three steps of the mixed case are theorems: `signalInversion` (`ũ(𝓗) = v(𝓗⁻¹)`), `expParity`
(`eq:parity` at `exp z`) and `oddColumnExclusion` (`u₁ = 0` and no odd selected column).
`lemOrderTwoMixed_of_pitch` assembles them with `lemOrderTwoMixed_of_steps`, and
`lemOrderTwo_of_pitch` adds the ordinary case.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

/-- **`lem:order-two` for mixed charts from `thm:pitch`.** -/
theorem lemOrderTwoMixed_of_pitch (hThm : ThmPitch) : LemOrderTwoMixed :=
  lemOrderTwoMixed_of_steps hThm signalInversion expParity oddColumnExclusion

/-- **`lem:order-two` from `thm:pitch`.** -/
theorem lemOrderTwo_of_pitch (hThm : ThmPitch) : LemOrderTwo :=
  lemOrderTwo hThm (lemOrderTwoMixed_of_pitch hThm)

end SkewRestorationClock.Domino
