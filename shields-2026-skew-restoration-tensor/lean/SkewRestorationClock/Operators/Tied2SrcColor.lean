/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SrcColor.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SelInclWire

/-!
# The same color of the source signatures

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the paired leading corner is `2/χ`, where `χ` is the monic of the common
color".

The paper calls a connected whole function a color; the corner of a spanning window depends only on the
terminal Schur complement `χ` of its profile (`corner_of_spanning`).  `source_corner_eq_of_assoc`: if the
Schur functions of the two source leading components (plus and turned reading) are associate, in
particular equal, the two source corners are equal, which is the hypothesis `hcolor` of
`lem_tied_chart_incl_sig`.  The converse fails without irreducibility, so `hcolor` is the weaker
hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Associate source components have equal corners.** -/
theorem source_corner_eq_of_assoc {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) {p d t : ℕ} (hd0 : 0 < d)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    (wct : WinCuts PF PH hm (t * p) (t * p + (d + 1)))
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) := by
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF', -, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := id wct
  obtain ⟨n1, P1, hP1, hh1, -, -⟩ := window_profile_of_corner hd0 hw hF cF cF' hsa
  obtain ⟨n1', P1', hP1', hh1', -, -⟩ := window_profile_of_corner hd0 hw hF' cFa cFa' hsb
  have hχ := chi_eq_of_associated P1 P1' hP1 hP1' hd0 (hassoc P1 P1' hP1 hP1' hh1 hh1')
  rw [corner_of_spanning hh1, corner_of_spanning hh1', hχ]

end SkewRestorationClock.Operators
