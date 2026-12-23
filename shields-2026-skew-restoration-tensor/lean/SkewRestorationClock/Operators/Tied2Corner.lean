/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Corner.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedWindow
import SkewRestorationClock.Operators.TiedMiddleSource

/-!
# The corners of the mate at the terminal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the leading window of the terminal head `M`, in each read, is the leading
window of the neutral head.

The corners of the window blocks of the mate at a head are, as an unordered pair, the corners of the
two source blocks (`source_mate_corner_data_win`).  If the source windows at the heads `s` and `M` have
the same selections, the source blocks agree (`blk_eq_of_winSel`), so the corners of the mate at `M`
are nonzero as soon as those at `s` are.  `corner_ne_zero_terminal`: the mate corners at `M`, in both
readings, are nonzero when the mate corners at `s` are nonzero and the source windows at `s`, `M`
have equal selections.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The mate corners at the terminal head are nonzero.** -/
theorem corner_ne_zero_terminal {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p M d s : ℕ} (hd0 : 0 < d)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1) (hwM : M * p + (d + 1) ≤ Prof.span PF + 1)
    (cs : WinCuts PF PH hm (s * p) (s * p + (d + 1))) (cM : WinCuts PF PH hm (M * p) (M * p + (d + 1)))
    (c0 : WinCuts PF PH hm (0 * p) (d + 1))
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hsrc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (s * p) d hws CF = winSel (M * p) d hwM CF ∧
        winSel (s * p) d hws IF = winSel (M * p) d hwM IF ∧
        winSel (s * p) d hws (CF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (s * p) d hws (IF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (IF.map Fin.revPerm.toEmbedding)) :
    blk (hm ▸ Prof.properPaddedInverse PH) (M * p) (M * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (M * p) (M * p) (d + 1) 0 (Fin.last d) ≠ 0 := by
  obtain ⟨hps, -⟩ := source_mate_corner_data_win p PF PH hS s hm cs c0 hd0 hws
  obtain ⟨hpM, -⟩ := source_mate_corner_data_win p PF PH hS M hm cM c0 hd0 hwM
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF', h0F', -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  obtain ⟨sC, sI, sCt, sIt⟩ := hsrc _ _ hF
  obtain ⟨⟨f1, f2, f3, f4⟩, -⟩ := id cs
  obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := id cM
  have e1 : blk (Prof.properPaddedInverse PF) (s * p) (s * p) (d + 1) =
      blk (Prof.properPaddedInverse PF) (M * p) (M * p) (d + 1) :=
    blk_eq_of_winSel hF hws hwM f1 f2 g1 g2 sC sI
  have e2 : blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (d + 1) =
      blk (antiT (Prof.properPaddedInverse PF)) (M * p) (M * p) (d + 1) :=
    blk_eq_of_winSel hF' hws hwM f3 f4 g3 g4 sIt sCt
  have ha : blk (Prof.properPaddedInverse PF) (M * p) (M * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (M * p) (M * p) (d + 1) 0 (Fin.last d) ≠ 0 := by
    rw [← e1, ← e2]
    rcases hps with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1]; exact hcs, by rw [h2]; exact hcsm⟩
    · exact ⟨by rw [h1]; exact hcsm, by rw [h2]; exact hcs⟩
  rcases hpM with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact ⟨by rw [← k1]; exact ha.1, by rw [← k2]; exact ha.2⟩
  · exact ⟨by rw [← k2]; exact ha.2, by rw [← k1]; exact ha.1⟩

end SkewRestorationClock.Operators
