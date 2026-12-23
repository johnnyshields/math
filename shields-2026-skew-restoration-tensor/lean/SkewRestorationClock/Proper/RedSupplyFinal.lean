/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedSupplyFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedBridge
import SkewRestorationClock.Domino.LiftHorizonS4

/-!
# `lem:red-supply` from `thm:pitch`

`lemRedSupply_of_pitch`: `LemRedSupply` from `ThmPitch`.  The blue increment is derived
(`Proper.blueIncrement_all`), as is the mean identity of the induction (`Proper.mean_identity`).  The
triple identity and the reflection of `Z`, `B₀` through degree `p + w + 1` are `liftHorizonS_of_pitch`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

theorem lemRedSupply_of_pitch (hThm : ThmPitch) : LemRedSupply :=
  lemRedSupply_of_inputs (liftHorizonS_of_pitch hThm)

end SkewRestorationClock.Proper
