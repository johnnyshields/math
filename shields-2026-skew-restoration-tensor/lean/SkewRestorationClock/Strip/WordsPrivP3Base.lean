/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Base.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPrivP3Layout

/-!
# Shared names at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The trial outer `p3TrialOuter`, the large intervals `p3Large'` of the turned layout, the profile
`p3Mate` as the cell profile of the composite `markP3W1 ∘ matP3A` (`p3Mate_cellProfile`) and the
transport `p3_cast` of a property of that cell profile to `p3Mate`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

/-- The trial outer of the `p = 3` pair. -/
noncomputable abbrev p3TrialOuter : Diagram := trialOuter 1 7 p3A (fun _ => cellD)

/-- The large intervals of the turned layout: the reflection of those of the trial. -/
def p3Large' (a l : ℕ) : Prop :=
  a + l ≤ 7 ∧ trialLarge 1 p3A (fun _ => cellD) (7 - a - l) l

theorem p3Mate_cellProfile : cellProfile (markP3W1.compose matP3A) = ⟨18, p3Mate⟩ := by
  obtain ⟨v, hv⟩ := p3Mate_hv
  exact cellProfile_compose_of_cells (markP3W1_legal.isConnectedSkew_compose
    outers_connected.2.2.2.1) (t := -v) (eq_translate_symm hv)

theorem p3_cast {Q : (Σ n, Profile n) → Prop} (h : Q (cellProfile (markP3W1.compose matP3A))) :
    Q ⟨18, p3Mate⟩ := p3Mate_cellProfile ▸ h

end SkewRestorationClock.Strip
