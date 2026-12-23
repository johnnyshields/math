/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyStripHead.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CopyEnds

/-!
# The neutral heads of a strip as blocks of the projection of its profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`) and «The whole cell and the first internal head» (`eq:free-first`).

`neutralHead ω R p a` and `neutralHeadTurn ω R p a` are defined through `bdL (ω.compose R)`, the
proper padded inverse of `(cellProfile (ω.compose R)).2`.  For a profile `PF` with
`PF.cells = ω.compose R`, `cellProfile (ω.compose R) = ⟨_, PF⟩`, so they are the blocks of
`projOp` of `Prof.properPaddedInverse PF` and of its turn at the window `a p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Strip Matrix

theorem cellProfile_of_cells {r : ℕ} (PF : Profile (r + 1)) {ω : MarkedInner} {R : Diagram}
    (hPF : PF.cells = ω.compose R) : cellProfile (ω.compose R) = ⟨r + 1, PF⟩ := by
  rw [← hPF]; exact cellProfile_cells PF

theorem neutralHead_eq_blk {r : ℕ} (PF : Profile (r + 1)) {ω : MarkedInner} {R : Diagram}
    (hPF : PF.cells = ω.compose R) (p a : ℕ) :
    neutralHead ω R p a = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (a * p) (a * p)
      (ω.width + 1) := by
  unfold neutralHead bdL
  rw [cellProfile_of_cells PF hPF]

theorem neutralHeadTurn_eq_blk {r : ℕ} (PF : Profile (r + 1)) {ω : MarkedInner} {R : Diagram}
    (hPF : PF.cells = ω.compose R) (p a : ℕ) :
    neutralHeadTurn ω R p a = Operators.blk
      (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (a * p) (a * p)
      (ω.width + 1) := by
  unfold neutralHeadTurn bdL
  rw [cellProfile_of_cells PF hPF]

end SkewRestorationClock.Cell
