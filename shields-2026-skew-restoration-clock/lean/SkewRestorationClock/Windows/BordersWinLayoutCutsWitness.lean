/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinLayoutCuts
import SkewRestorationClock.Probes.NoLargeWitness
import SkewRestorationClock.Probes.P4Reading

/-!
# A witness for `readingLayout_of_cuts_pack`

The composite `w0Mark ∘ (4)` (period `2`, width `0`, a ribbon of span `8`, no positive component)
has every height one, so every head is free and `readingLayout_of_cuts_pack` applies with no
large interval: its `ReadingLayout` is built from the cuts of the board alone.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

theorem nl_readingLayout :
    ReadingLayout (projOp (Prof.span (cellProfile nlB).2) (bdL nlB) jtSeries)
      (compN (bdL nlB)) 2 0 4 (fun _ _ => False) := by
  obtain ⟨hL, h0, hlast⟩ := bdL_facts nlB
  have hsp : Prof.span (cellProfile nlB).2 = 8 := by
    rw [span_cellProfile nl_connected]; exact nl_facts.1
  have hcut : ∀ d, 1 ≤ d → d ≤ 8 → IsCut (bdL nlB) d := fun d h1 h2 =>
    isCut_bdL_of_height nl_connected h1 (by rw [nl_facts.1]; exact h2)
      (nl_facts.2.1 (d - 1) (by omega))
  have hcut0 : IsCut (bdL nlB) 0 := fun k l hk _ => absurd hk (Nat.not_lt_zero _)
  have hcutTop : IsCut (bdL nlB) 9 := by
    intro k l hk hl
    unfold Operators.ext
    split_ifs with hh
    · exact absurd hh.2 (by rw [hsp]; omega)
    · rfl
  refine readingLayout_of_cuts_pack hL h0 hlast (p := 2) (w := 0) (Mw := 4) (by norm_num)
    (by norm_num) (by rw [hsp]) (fun _ _ => False) (hcut 2 (by norm_num) (by norm_num)) ?_
    (fun a l h => absurd h id) (fun a l h => absurd h id)
  intro j hj _
  interval_cases j
  · exact ⟨hcut0, by simpa using hcut 1 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using hcut 2 (by norm_num) (by norm_num),
      by simpa using hcut 3 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using hcut 4 (by norm_num) (by norm_num),
      by simpa using hcut 5 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using hcut 6 (by norm_num) (by norm_num),
      by simpa using hcut 7 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using hcut 8 (by norm_num) (by norm_num), by simpa using hcutTop⟩

end SkewRestorationClock.Probes
