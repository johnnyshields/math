/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedAssembly
import SkewRestorationClock.Domino.OrderedClassB2
import SkewRestorationClock.Domino.OrderedClassC

/-!
# `lem:ordered-step` from `thm:pitch` and the scalar term

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).

* `leadClassB`: the two-private classes (`LeadData.classB`).
* `leadClassC`: the diagonal class (`LeadData.classC`).
* `orderedStep_of_pitch'`: `OrderedStep` from `ThmPitch` and `ScalarTermReading`, the leading
  equation at `h = 0`, `n = 0` (the scalar term of `eq:period-motion`), which is used only when
  `h = 0`.  `scalarTermReading_of_pitch` (`OrderedScalar4`) proves it from `ThmPitch`.

Sorry-free; conditional on `ScalarTermReading`.
-/

namespace SkewRestorationClock.Domino

/-- The two-private classes of the leading system. -/
theorem leadClassB : LeadClassB :=
  fun _ _ _ _ _ _ _ _ _ _ D hA => D.classB hA

/-- The diagonal class of the leading system. -/
theorem leadClassC : LeadClassC :=
  fun _ _ _ _ _ _ _ _ _ _ D hA _ => D.classC hA

/-- **`OrderedStep` from `ThmPitch` and the scalar term.** -/
theorem orderedStep_of_pitch' (hThm : ThmPitch) (hZero : ScalarTermReading) : OrderedStep :=
  orderedStep_of_classes hThm hZero leadClassB leadClassC

end SkewRestorationClock.Domino
