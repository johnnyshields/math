/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.BothFreeSource
import SkewRestorationClock.Cell.OneStartN3

/-!
# The cell setting of `bfSrc` against the cell `p4K'`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): `bfSrc` (own Schur mate) has the cell `[8, 13]` with the relative flags of the cell
`p4K'` of `p4Src`.  The inputs of `lem_cell_blocks_paper_final` for `K = p4K'`:

* `p4K'_cuts`: the cuts of the board of `p4K'` at `w + 1` and `p`;
* `bfSrc_Kwin`: the flags of every cell are those of `p4K'`;
* `bfSrc_words`: the first and last `p` letters of `bfSrc` are those of `p4K'`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Windows SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Probes

theorem p4K'_heights : heightB p4K'.cells 1 = 1 ∧ heightB p4K'.cells (4 - 1) = 1 := by
  have hb : 13 < Prof.span p4Src := by rw [p4Src_span]; norm_num
  have h0c : 0 ∉ profCols p4Src := fun h => by have := Windows.cols_pos p4Src h; omega
  have h9 := Strip.hAt_eq_heightB p4Src h0c (profRows_zero_notMem p4Src) (k := 9)
    (by rw [p4Src_span]; norm_num)
  have h11 := Strip.hAt_eq_heightB p4Src h0c (profRows_zero_notMem p4Src) (k := 11)
    (by rw [p4Src_span]; norm_num)
  have e9 : hAt (profRows p4Src, profCols p4Src) (9 + 1) = 1 := by
    rw [p4Src_rows, p4Src_cols]; decide +kernel
  have e11 : hAt (profRows p4Src, profCols p4Src) (11 + 1) = 1 := by
    rw [p4Src_rows, p4Src_cols]; decide +kernel
  constructor
  · have := heightB_compProfile p4Src p4Src_comp hb (j := 1) (by norm_num)
    change heightB (compProfile p4Src_comp).cells 1 = 1
    rw [this, show 8 + 1 = 9 from rfl]; omega
  · have := heightB_compProfile p4Src p4Src_comp hb (j := 3) (by norm_num)
    change heightB (compProfile p4Src_comp).cells (4 - 1) = 1
    rw [show 4 - 1 = 3 by rfl, this, show 8 + 3 = 11 from rfl]; omega

theorem p4K'_cuts : IsCut (Prof.properPaddedInverse p4K') (1 + 1) ∧
    IsCut (Prof.properPaddedInverse p4K') 4 := by
  obtain ⟨h1, h3⟩ := p4K'_heights
  exact ⟨Strip.isCut_properPadded_generic p4K' (by norm_num) (by rw [p4K'_span]; norm_num)
    (by simpa using h1), Strip.isCut_properPadded_generic p4K' (by norm_num)
    (by rw [p4K'_span]; norm_num) h3⟩

theorem bfSrc_Kwin : ∀ g, IsPosComp (profRows bfSrc, profCols bfSrc) g (g + (4 + 1)) →
    (∀ x, 1 ≤ x → x ≤ 4 + 1 → (g + x ∈ profCols bfSrc ↔ x ∈ profCols p4K')) ∧
      (∀ x, x < 4 + 1 → (g + x ∈ profRows bfSrc ↔ x ∈ profRows p4K')) := by
  intro g hg
  obtain ⟨rfl, -⟩ := bfSrc_classify hg (by omega)
  obtain ⟨hR, hC⟩ := compProfile_flags_iff p4Src p4Src_comp
  refine ⟨fun x h1 h2 => ?_, fun x hx => ?_⟩
  · rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := hC x (by omega)
      change _ ↔ x ∈ profCols (compProfile p4Src_comp)
      rw [this]
      have key : ∀ x, x < 5 → (8 + x ∈ profCols bfSrc ↔ 8 + x ∈ profCols p4Src) := by
        rw [bfSrc_cols, p4Src_cols]; decide +kernel
      rw [key x (by omega)]
      exact ⟨fun hh => ⟨by omega, hh⟩, fun hh => hh.2⟩
    · have h5 : 5 ∉ profCols p4K' := fun hh => by
        have := cols_lt_span p4K' hh
        rw [p4K'_span] at this
        omega
      have h13 : 8 + (4 + 1) ∉ profCols bfSrc := by rw [bfSrc_cols]; decide
      exact ⟨fun hh => absurd hh h13, fun hh => absurd hh h5⟩
  · have key : ∀ x, x < 5 → (8 + x ∈ profRows bfSrc ↔ 8 + x ∈ profRows p4Src) := by
      rw [bfSrc_rows, p4Src_rows]; decide +kernel
    rw [key x hx]
    exact (hR x (by omega)).symm

theorem bfSrc_words :
    (∀ j, j < 4 → wordX bfSrc.cells j = wordX p4K'.cells j ∧ wordY bfSrc.cells j = wordY p4K'.cells j) ∧
    (∀ c, c < 4 → wordX bfSrc.cells (Prof.span bfSrc - c) = wordX p4K'.cells (4 + 1 - c) ∧
      wordY bfSrc.cells (Prof.span bfSrc - c) = wordY p4K'.cells (4 + 1 - c)) := by
  obtain ⟨hini, hterm⟩ := words_of_WA p4Src p4K' (p := 4) (w := 1) (by norm_num) p4K'_span
    (by rw [p4Src_span]; norm_num) p4K'_windowsAgree
  have e1 : ∀ j, j < 4 → wordX bfSrc.cells j = wordX p4Src.cells j ∧
      wordY bfSrc.cells j = wordY p4Src.cells j := by
    decide +kernel
  have e2 : ∀ c, c < 4 → wordX bfSrc.cells (21 - c) = wordX p4Src.cells (17 - c) ∧
      wordY bfSrc.cells (21 - c) = wordY p4Src.cells (17 - c) := by
    decide +kernel
  refine ⟨fun j hj => ?_, fun c hc => ?_⟩
  · rw [(e1 j hj).1, (e1 j hj).2]; exact hini j hj
  · rw [bfSrc_span, (e2 c hc).1, (e2 c hc).2]
    have := hterm c hc
    rwa [p4Src_span] at this

end SkewRestorationClock.Cell
