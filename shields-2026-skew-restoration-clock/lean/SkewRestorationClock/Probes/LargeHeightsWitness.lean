/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.LargeHeightsHead
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# Non-vacuity of `largeHeights_compose`

The generic `LargeHeights` of a composite, instantiated at the held source of `markP4W1`
(period `4`, width `1`, phases `(0, 0)` below the head, span `17`), reproduces the instance
`p4w1_src_largeHeights` that was proved by `decide`; `largeHeights_compose` has the hypotheses
`ω.IsLegal`, `ω.period = p`, `2 ≤ p`, `ω.HasPhases s t` and `IsConnectedSkew A`, all satisfied
there.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words

theorem p4w1_src_largeHeights_generic : LargeHeights (markP4W1.compose srcP4) 4 1 17 := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W1_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W1_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have h := largeHeights_compose markP4W1_legal markP4W1_period (by norm_num) hph outers_connected.1
  rw [markP4W1_width] at h
  have hs := (p4w1_src_words).1
  rw [hs] at h
  exact h

end SkewRestorationClock.Strip
