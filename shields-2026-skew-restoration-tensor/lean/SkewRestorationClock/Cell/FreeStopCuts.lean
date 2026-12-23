/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopCuts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopProfiles
import SkewRestorationClock.Grid.PrivateReturn

/-!
# The mate cuts of `EnterBoardData` from the free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, "Every free head has both cuts") and «Admitting a mark on a single copy»
(`lem:enter`).

`enterCuts_of_freeHeadCuts`: let `FreeHeadCuts L p w M cov` hold for the proper board `L` of the
mate of span `M p + w` (`Grid.freeHeadCuts_chart_source` for a chart source).  If the heads
`0`, `1`, `M - 1`, `M` are not covered, the six cuts of the mate board that `EnterBoardData`
asks at the first internal window `s = p` follow: of `L` at `p`, `p + w + 1`, `w + 1` and of the
turned board `antiT L` at `p`, `p + w + 1`, `w + 1` (the turned cuts are the cuts of `L` at the reflected
boundaries of the heads `M - 1`, `M`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Grid

theorem enterCuts_of_freeHeadCuts {m p w M : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {cov : ℕ → Prop}
    (hm : m = M * p + w) (hM : 1 ≤ M) (hfc : FreeHeadCuts L p w M cov)
    (h0 : ¬ cov 0) (h1 : ¬ cov 1) (hM1 : ¬ cov (M - 1)) (hMM : ¬ cov M) :
    IsCut L p ∧ IsCut L (p + (w + 1)) ∧ IsCut L (w + 1) ∧ IsCut (antiT L) p ∧
      IsCut (antiT L) (p + (w + 1)) ∧ IsCut (antiT L) (w + 1) := by
  obtain ⟨a1, a2⟩ := hfc 1 hM h1
  obtain ⟨b1, b2⟩ := hfc 0 (Nat.zero_le _) h0
  obtain ⟨c1, c2⟩ := hfc (M - 1) (by omega) hM1
  obtain ⟨d1, d2⟩ := hfc M le_rfl hMM
  have e1 : m + 1 - p = (M - 1) * p + (w + 1) := by
    have : M * p = (M - 1) * p + p := by
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      simp [Nat.add_mul]
    omega
  have e2 : m + 1 - (p + (w + 1)) = (M - 1) * p := by
    have : M * p = (M - 1) * p + p := by
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      simp [Nat.add_mul]
    omega
  have e3 : m + 1 - (w + 1) = M * p := by omega
  refine ⟨by simpa using a1, by simpa using a2, by simpa using b2, ?_, ?_, ?_⟩
  · exact isCut_antiT_of L (by rw [e1]; exact c2)
  · exact isCut_antiT_of L (by rw [e2]; exact c1)
  · exact isCut_antiT_of L (by rw [e3]; exact d1)

end SkewRestorationClock.Cell
