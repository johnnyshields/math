/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PrivateReturnFinalBridge.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.TrialWp1

/-!
# `PrivateReturnFinal` and `PrivateReturnFinalW`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

`PrivateReturnFinalW` is `PrivateReturnFinal` without the `upper` field.  `PrivateReturnFinal.toW` forgets
`upper`.  At `w + 1 = p` the private interval is empty, so the fields `bits` and `rowsCols` hold trivially
(`privateReturnFinalW_of_wp1`): `PrivateReturnFinalW` is then `freeCuts` and `formulas`.

`upper` is not a consequence at `w + 1 = p` and is false there in general: its blocks have the truncated size
`p - w - 2 + 1 = 1`, and the entries `P[3(i+1), 3(i+1)]` of the projection of the proper board are not equal for
consecutive `i` at the mate and at the source of the `N = 20` pair, in either reading (exact rational check,
`_docs/lanes/Probes/upper_check.py`, with the positive control `p4Src`, `p = 4`, `w = 1`, where the blocks of size
`2` are equal).  The consumer `NonribbonLayoutT` asks conjunct 3 (the stationary blocks) only for
`w + 2 ≤ p`, and its conjuncts 1 and 2 are `PrivateWindowWords`, vacuous at `w + 1 = p`; nothing in the chain
consumes `PrivateReturnFinal.upper` at `w + 1 = p`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

variable {n : ℕ}

/-- Forget the upper triangles of the private blocks. -/
theorem PrivateReturnFinal.toW {PH : Profile n} {K : Diagram}
    {LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {R R' : LambdaField⟦X⟧} {p w Mw : ℕ} {large : ℕ → ℕ → Prop}
    (h : PrivateReturnFinal PH K LT R R' p w Mw large) :
    PrivateReturnFinalW PH K LT R R' p w Mw large :=
  ⟨h.freeCuts, h.bits, h.formulas, h.rowsCols⟩

/-- **At `w + 1 = p` only `freeCuts` and `formulas` carry content.** -/
theorem privateReturnFinalW_of_wp1 {PH : Profile n} {K : Diagram}
    {LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {R R' : LambdaField⟦X⟧} {p w Mw : ℕ} {large : ℕ → ℕ → Prop} (hw : w + 1 = p)
    (hfree : FreeHeadCuts (Prof.properPaddedInverse PH) p w Mw
      (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l))
    (hform : PrivateReturn jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (unitU (Prof.span PH) LT jtSeries)
      (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      (unitU (Prof.span PH) (antiT LT) jtSeries) R R' (Prof.properPaddedInverse PH) LT p w large) :
    PrivateReturnFinalW PH K LT R R' p w Mw large :=
  ⟨hfree, fun i _ r hr1 hr2 => by omega, hform, fun i _ r hr1 hr2 => by omega⟩

/-- The `PrivateWindowWords` of any window are vacuous at `w + 1 = p`. -/
theorem privateWindowWords_wp1 {B K : Diagram} {p w i : ℕ} (hw : w + 1 = p) :
    PrivateWindowWords B K p w i := fun r hr1 hr2 => by omega

end SkewRestorationClock.Probes
