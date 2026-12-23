/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/ReadingTurn.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.MateReading

/-!
# The turned reading of a board from the forward reading of its half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), turned
reading.

`readingLayout_antiT_of_rotate`: the `ReadingLayout` of the forward reading of the half-turn `rotate B` of a
connected board `B` is the `ReadingLayout` of the turned reading of `B` (`antiT (bdL B)`), for the same
`large`.  The proof transports along the span equality of `Profile.rotate` and
`properPaddedInverse_rotate`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- `ReadingLayout` transports along an equality of spans. -/
theorem readingLayout_cast {m' m : ℕ} (h : m' = m)
    {X' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    {X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (e : h ▸ X' = X) {p w M : ℕ}
    {large : ℕ → ℕ → Prop}
    (H : ReadingLayout (projOp m' X' jtSeries) (compN X') p w M large) :
    ReadingLayout (projOp m X jtSeries) (compN X) p w M large := by
  subst h; subst e; exact H

/-- **The turned reading of a board from the forward reading of its half-turn.** -/
theorem readingLayout_antiT_of_rotate {B : Diagram} (hB : IsConnectedSkew B) {p w M : ℕ}
    {large : ℕ → ℕ → Prop}
    (H : ReadingLayout (projOp (Prof.span (cellProfile (rotate B)).2) (bdL (rotate B)) jtSeries)
      (compN (bdL (rotate B))) p w M large) :
    ReadingLayout (projOp (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries)
      (compN (antiT (bdL B))) p w M large := by
  have hr := cellProfile_rotate hB
  unfold bdL at H ⊢
  rw [hr] at H
  generalize cellProfile B = Pq at H hr ⊢
  obtain ⟨n, P⟩ := Pq
  dsimp only at H hr ⊢
  exact readingLayout_cast (span_rotate_eq P) (properPaddedInverse_rotate P) H

end SkewRestorationClock.Probes
