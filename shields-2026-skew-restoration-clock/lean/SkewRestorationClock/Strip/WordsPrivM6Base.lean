/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPrivM6Layout

/-!
# Shared names at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The trial outer `m6TrialOuter`, the large intervals `m6Large'` of the turned layout, the profile
`m6Mate` as the cell profile of the composite `markP4W1 ∘ m6MateOuter` (`m6Mate_cellProfile`) and
the transport `m6_cast` of a property of that cell profile to `m6Mate`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

/-- The trial outer of the `m6` pair. -/
noncomputable abbrev m6TrialOuter : Diagram := trialOuter 2 6 m6A (fun _ => cellD)

/-- The large intervals of the turned layout: the reflection of those of the trial. -/
def m6Large' (a l : ℕ) : Prop :=
  a + l ≤ 6 ∧ trialLarge 2 m6A (fun _ => cellD) (6 - a - l) l

theorem m6Mate_cellProfile : cellProfile (markP4W1.compose m6MateOuter) = ⟨16, m6Mate⟩ := by
  obtain ⟨v, hv⟩ := m6Mate_hv
  exact cellProfile_compose_of_cells (markP4W1_legal.isConnectedSkew_compose m6_outers.2.1)
    (t := -v) (eq_translate_symm hv)

theorem m6_cast {Q : (Σ n, Profile n) → Prop} (h : Q (cellProfile (markP4W1.compose m6MateOuter))) :
    Q ⟨16, m6Mate⟩ := m6Mate_cellProfile ▸ h

end SkewRestorationClock.Strip
