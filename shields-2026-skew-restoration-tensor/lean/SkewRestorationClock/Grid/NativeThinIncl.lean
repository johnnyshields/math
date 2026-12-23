/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NativeThinIncl.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.NativeThinHead

/-!
# `NonribbonThinIncl` from native thin heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`, `lem:include`) and «Compensated inputs and the last column» (`lem:native-pair`).

`nonribbonThinIncl_of_native`: the window inclusions of a mate at the thin heads follow from
`NativeThinHead` (the head block agrees with the initial block on the rows `i ≥ 1`): the cuts of the
twelve boards come from the outer heights and the Schur equality, the source inclusions from
`chart_source_incl`, and `incl_of_enter_lower` turns the vanishing deviation into the inclusion
(`nonribbonThinIncl_of_lower`, `nonribbonThinLower_of_native`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

theorem nonribbonThinIncl_of_native (h : NativeThinHead) : NonribbonThinIncl :=
  nonribbonThinIncl_of_lower (nonribbonThinLower_of_native h)

end SkewRestorationClock.Ribbon
