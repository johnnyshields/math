/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LayoutTPrivateIff.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.LayoutTSource

/-!
# `NonribbonLayoutT'` is the statement `NonribbonPrivate`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

`large` in `NonribbonLayoutT'` is existentially quantified and unconstrained.  Taking
`large a l := a = 0 ∧ l = span χ.D` makes the covered-window clause the statement of
`PrivateBitsFromK` and the other two clauses vacuous.  So `NonribbonLayoutT'` is implied by
`NonribbonPrivate` (`nonribbonLayoutT'_of_private`), and implies it
(`nonribbonPrivate_of_layoutT'`): the two are equivalent (`nonribbonLayoutT'_iff_private`).  The
thin-run clause carries no content beyond `NonribbonPrivate`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

theorem nonribbonLayoutT'_of_private (h : NonribbonPrivate) : NonribbonLayoutT' := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, hK⟩ := h n ih F χ p hχ hF hn hD H hH hS
  refine ⟨K, fun a l => a = 0 ∧ l = span χ.D, ?_, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ i _ hi r hr1 hr2
    exact hK i (by omega) r hr1 hr2
  · intro i hi hfree
    exact absurd (And.intro (Nat.zero_le i) (by omega)) (hfree 0 (span χ.D) ⟨rfl, rfl⟩)
  · intro m PH v hHeq i hi hfree
    exact absurd (And.intro (Nat.zero_le i) (by omega)) (hfree 0 (span χ.D) ⟨rfl, rfl⟩)

theorem nonribbonPrivate_of_layoutT' (h : NonribbonLayoutT') : NonribbonPrivate :=
  nonribbonPrivate_of_runs (nonribbonRuns_of_layoutT' h)

theorem nonribbonLayoutT'_iff_private : NonribbonLayoutT' ↔ NonribbonPrivate :=
  ⟨nonribbonPrivate_of_layoutT', nonribbonLayoutT'_of_private⟩

end SkewRestorationClock.Ribbon
