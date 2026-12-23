/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CornerEq.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Corner
import SkewRestorationClock.Operators.Tied2ChiConj

/-!
# Equal mate corners at a head, and their transfer between heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "At each of the sites `1, …, M` the paired leading corner is `2 / χ`, where
`χ` is the monic of the common color.  Partial fractions therefore give that color in both mate
readings."

`mate_corner_eq_of_assoc`: when the leading components of the two mate readings at a head have
associate Schur functions, the two corners of the window block are equal.
`mate_corner_eq_transfer`: when the source windows at two heads `t`, `s` have the same selections, equal
mate corners at `t` give equal mate corners at `s`.  The corners of the mate blocks are, as an unordered
pair, those of the source blocks (`source_mate_corner_data_win`); equal source blocks and equal mate
corners at `t` make the two source corners equal, hence the two mate corners at `s`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Associate leading colors give equal mate corners.** -/
theorem mate_corner_eq_of_assoc {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p d t : ℕ} (hd0 : 0 < d)
    (hwt : t * p + (d + 1) ≤ Prof.span PF + 1)
    (wct : WinCuts PF PH hm (t * p) (t * p + (d + 1)))
    (hct : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hctm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0 (Fin.last d) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨n1, P1, hP1, hh1, -, -⟩ := window_profile_of_corner hd0 hwt hH wct.2.1 wct.2.2.1 hct
  obtain ⟨n1', P1', hP1', hh1', -, -⟩ :=
    window_profile_of_corner hd0 hwt hH' wct.2.2.2.1 wct.2.2.2.2 hctm
  have hχ := chi_eq_of_associated P1 P1' hP1 hP1' hd0 (hassoc P1 P1' hP1 hP1' hh1 hh1')
  rw [corner_of_spanning hh1, corner_of_spanning hh1', hχ]

/-- **Equal mate corners at the head `t` give equal mate corners at the head `s`** when the source
windows at `t` and `s` have the same selections. -/
theorem mate_corner_eq_transfer {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {p d t s : ℕ} (hd0 : 0 < d)
    (hwt : t * p + (d + 1) ≤ Prof.span PF + 1) (hws : s * p + (d + 1) ≤ Prof.span PF + 1)
    (ct : WinCuts PF PH hm (t * p) (t * p + (d + 1)))
    (cs : WinCuts PF PH hm (s * p) (s * p + (d + 1)))
    (c0 : WinCuts PF PH hm 0 (d + 1))
    (hsrc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (t * p) d hwt CF = winSel (s * p) d hws CF ∧
        winSel (t * p) d hwt IF = winSel (s * p) d hws IF ∧
        winSel (t * p) d hwt (CF.map Fin.revPerm.toEmbedding) =
          winSel (s * p) d hws (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (t * p) d hwt (IF.map Fin.revPerm.toEmbedding) =
          winSel (s * p) d hws (IF.map Fin.revPerm.toEmbedding))
    (hcc : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
  have c00 : WinCuts PF PH hm (0 * p) (d + 1) := by simpa using c0
  obtain ⟨pt, -⟩ := source_mate_corner_data_win p PF PH hS t hm ct c00 hd0 hwt
  obtain ⟨ps, -⟩ := source_mate_corner_data_win p PF PH hS s hm cs c00 hd0 hws
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF', h0F', -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  obtain ⟨sC, sI, sCt, sIt⟩ := hsrc _ _ hF
  obtain ⟨⟨f1, f2, f3, f4⟩, -⟩ := id ct
  obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := id cs
  have e1 : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) =
      blk (Prof.properPaddedInverse PF) (s * p) (s * p) (d + 1) :=
    blk_eq_of_winSel hF hwt hws f1 f2 g1 g2 sC sI
  have e2 : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) =
      blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (d + 1) :=
    blk_eq_of_winSel hF' hwt hws f3 f4 g3 g4 sIt sCt
  have a1 := congrFun (congrFun e1 0) (Fin.last d)
  have a2 := congrFun (congrFun e2 0) (Fin.last d)
  rcases pt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ps with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · rw [← k1, ← k2, ← a1, ← a2, h1, h2, hcc]
  · rw [← k2, ← k1, ← a1, ← a2, h1, h2, hcc]
  · rw [← k1, ← k2, ← a1, ← a2, h1, h2, hcc]
  · rw [← k2, ← k1, ← a1, ← a2, h1, h2, hcc]

end SkewRestorationClock.Operators
