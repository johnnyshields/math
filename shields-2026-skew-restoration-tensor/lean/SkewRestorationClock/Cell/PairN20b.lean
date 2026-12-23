/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairN20b.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.Pair20Link
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Strip.Band

/-!
# A pair of span `20` with a cell and a nonspanning first head in both reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).

`b20Mate` and `b20Partner` are profiles with `12` rows, `p = 3`, `w = 2`, `M = 6`, span `20`: the
composites of the legal mark `pairMark` of the `N = 20` pair with a nonribbon outer and its
half-turn.  The proper flags:
* mate: rows `{2, 3, 5, 6, 8, 11, 12, 14, 15, 17, 18}`, columns `{1, 3, 4, 6, 7, 9, 10, 12, 15, 16, 18}`;
* partner: rows `{2, 3, 5, 8, 9, 11, 12, 14, 15, 17, 18}`, columns `{1, 3, 4, 6, 7, 9, 12, 13, 15, 16, 18}`.
The mate has the cell `[9, 14]` of span `5`, the partner `[6, 11]`; the window minors are the minor
`pairF` of the `N = 20` pair.  The corner `L[p, p + w] = L[3, 5]` of the proper board vanishes in
both reads for the mate and for the partner (cuts at `4` and `16`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Grid
  SkewRestorationClock.Strip

def b20Mate : Profile 11 where
  r := ![2, 2, 2, 3, 4, 3, 4, 2, 2, 2, 2, 2]
  g := ![0, 1, 0, 2, 2, 2, 1, 0, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def b20Partner : Profile 11 where
  r := ![2, 2, 2, 2, 2, 3, 4, 3, 4, 2, 2, 2]
  g := ![0, 1, 0, 1, 0, 2, 2, 2, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The nonribbon outer of the mate composite. -/
def b20OutM : Profile 4 where
  r := ![1, 2, 2, 1, 1]
  g := ![0, 1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The outer of the partner composite. -/
def b20OutP : Profile 4 where
  r := ![1, 1, 2, 2, 1]
  g := ![0, 0, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem b20Mate_span : Prof.span b20Mate = 20 := by decide +kernel
theorem b20Partner_span : Prof.span b20Partner = 20 := by decide +kernel
theorem b20Mate_rows : profRows b20Mate = {2, 3, 5, 6, 8, 11, 12, 14, 15, 17, 18} := by
  decide +kernel
theorem b20Mate_cols : profCols b20Mate = {1, 3, 4, 6, 7, 9, 10, 12, 15, 16, 18} := by
  decide +kernel
theorem b20Partner_rows : profRows b20Partner = {2, 3, 5, 8, 9, 11, 12, 14, 15, 17, 18} := by
  decide +kernel
theorem b20Partner_cols : profCols b20Partner = {1, 3, 4, 6, 7, 9, 12, 13, 15, 16, 18} := by
  decide +kernel

def b20OuterM : Diagram := rotate (transpose b20OutM.cells)
def b20OuterP : Diagram := rotate (transpose b20OutP.cells)

theorem b20OuterM_connected : IsConnectedSkew b20OuterM := by decide +kernel
theorem b20OuterP_connected : IsConnectedSkew b20OuterP := by decide +kernel

/-- The mate outer is not a ribbon: some overlap of adjacent rows exceeds one column. -/
theorem b20OutM_nonribbon : ∃ i : Fin 4, 0 < b20OutM.g i := ⟨1, by decide⟩

theorem b20Mate_composite : normalize b20Mate.cells = normalize (pairMark.compose b20OuterM) := by
  decide +kernel

theorem b20Partner_composite :
    normalize b20Partner.cells = normalize (pairMark.compose b20OuterP) := by
  decide +kernel

theorem b20OuterP_eq_rotate : normalize (rotate b20OuterM) = normalize b20OuterP := by
  decide +kernel

theorem b20_cellSchur_outers : cellSchur b20OuterM = cellSchur b20OuterP := by
  rw [← cellSchur_normalize b20OuterP, ← b20OuterP_eq_rotate, cellSchur_normalize,
    cellSchur_rotate]

/-- **The skew Schur functions of the mate and of the partner are equal.** -/
theorem b20Schur : b20Mate.schur = b20Partner.schur := by
  have h1 : cellSchur b20Mate.cells = cellSchur (pairMark.compose b20OuterM) := by
    rw [← cellSchur_normalize b20Mate.cells, b20Mate_composite, cellSchur_normalize]
  have h2 : cellSchur b20Partner.cells = cellSchur (pairMark.compose b20OuterP) := by
    rw [← cellSchur_normalize b20Partner.cells, b20Partner_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq pairMark_legal b20OuterM_connected b20OuterP_connected
    b20_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

/-- The partner is not the half-turn of the mate. -/
theorem b20_not_halfturn :
    profCols b20Partner ≠ (profRows b20Mate).image (fun x => 20 - x) := by
  rw [b20Partner_cols, b20Mate_rows]; decide +kernel

theorem b20Mate_comp : IsPosComp (profRows b20Mate, profCols b20Mate) 9 14 := by
  rw [b20Mate_rows, b20Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem b20Partner_comp : IsPosComp (profRows b20Partner, profCols b20Partner) 6 11 := by
  rw [b20Partner_rows, b20Partner_cols, isPosComp_iff_bdd]; decide +kernel

theorem b20Mate_hAt : hAt (profRows b20Mate, profCols b20Mate) 3 = 0 ∧
    hAt (profRows b20Mate, profCols b20Mate) 4 = 0 ∧ hAt (profRows b20Mate, profCols b20Mate) 6 = 0 ∧
    hAt (profRows b20Mate, profCols b20Mate) 15 = 0 ∧
    hAt (profRows b20Mate, profCols b20Mate) 16 = 0 ∧
    hAt (profRows b20Mate, profCols b20Mate) 18 = 0 := by
  rw [b20Mate_rows, b20Mate_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem b20Partner_hAt : hAt (profRows b20Partner, profCols b20Partner) 3 = 0 ∧
    hAt (profRows b20Partner, profCols b20Partner) 4 = 0 ∧
    hAt (profRows b20Partner, profCols b20Partner) 6 = 0 ∧
    hAt (profRows b20Partner, profCols b20Partner) 15 = 0 ∧
    hAt (profRows b20Partner, profCols b20Partner) 16 = 0 ∧
    hAt (profRows b20Partner, profCols b20Partner) 18 = 0 := by
  rw [b20Partner_rows, b20Partner_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem b20_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 20) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 20) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

/-- **The cuts of the mate** at `3`, `6`, `18` and of its turn at `3`, `6`, `5`. -/
theorem b20Mate_cuts :
    IsCut (Prof.properPaddedInverse b20Mate) 3 ∧ IsCut (Prof.properPaddedInverse b20Mate) 4 ∧
    IsCut (Prof.properPaddedInverse b20Mate) 6 ∧ IsCut (Prof.properPaddedInverse b20Mate) 18 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Mate)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Mate)) 5 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Mate)) 6 := by
  obtain ⟨h3, h4, h6, h15, h16, h18⟩ := b20Mate_hAt
  have c3 := b20_cut b20Mate b20Mate_span 3 (by norm_num) (by norm_num) h3
  have c4 := b20_cut b20Mate b20Mate_span 4 (by norm_num) (by norm_num) h4
  have c6 := b20_cut b20Mate b20Mate_span 6 (by norm_num) (by norm_num) h6
  have c15 := b20_cut b20Mate b20Mate_span 15 (by norm_num) (by norm_num) h15
  have c16 := b20_cut b20Mate b20Mate_span 16 (by norm_num) (by norm_num) h16
  have c18 := b20_cut b20Mate b20Mate_span 18 (by norm_num) (by norm_num) h18
  have e3 : Prof.span b20Mate + 1 - 3 = 18 := by rw [b20Mate_span]
  have e5 : Prof.span b20Mate + 1 - 5 = 16 := by rw [b20Mate_span]
  have e6 : Prof.span b20Mate + 1 - 6 = 15 := by rw [b20Mate_span]
  exact ⟨c3, c4, c6, c18,
    isCut_antiT_of (Prof.properPaddedInverse b20Mate) (d := 3) (by rw [e3]; exact c18),
    isCut_antiT_of (Prof.properPaddedInverse b20Mate) (d := 5) (by rw [e5]; exact c16),
    isCut_antiT_of (Prof.properPaddedInverse b20Mate) (d := 6) (by rw [e6]; exact c15)⟩

/-- **The cuts of the partner.** -/
theorem b20Partner_cuts :
    IsCut (Prof.properPaddedInverse b20Partner) 3 ∧ IsCut (Prof.properPaddedInverse b20Partner) 4 ∧
    IsCut (Prof.properPaddedInverse b20Partner) 6 ∧ IsCut (Prof.properPaddedInverse b20Partner) 18 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Partner)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Partner)) 5 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Partner)) 6 := by
  obtain ⟨h3, h4, h6, h15, h16, h18⟩ := b20Partner_hAt
  have c3 := b20_cut b20Partner b20Partner_span 3 (by norm_num) (by norm_num) h3
  have c4 := b20_cut b20Partner b20Partner_span 4 (by norm_num) (by norm_num) h4
  have c6 := b20_cut b20Partner b20Partner_span 6 (by norm_num) (by norm_num) h6
  have c15 := b20_cut b20Partner b20Partner_span 15 (by norm_num) (by norm_num) h15
  have c16 := b20_cut b20Partner b20Partner_span 16 (by norm_num) (by norm_num) h16
  have c18 := b20_cut b20Partner b20Partner_span 18 (by norm_num) (by norm_num) h18
  have e3 : Prof.span b20Partner + 1 - 3 = 18 := by rw [b20Partner_span]
  have e5 : Prof.span b20Partner + 1 - 5 = 16 := by rw [b20Partner_span]
  have e6 : Prof.span b20Partner + 1 - 6 = 15 := by rw [b20Partner_span]
  exact ⟨c3, c4, c6, c18,
    isCut_antiT_of (Prof.properPaddedInverse b20Partner) (d := 3) (by rw [e3]; exact c18),
    isCut_antiT_of (Prof.properPaddedInverse b20Partner) (d := 5) (by rw [e5]; exact c16),
    isCut_antiT_of (Prof.properPaddedInverse b20Partner) (d := 6) (by rw [e6]; exact c15)⟩

/-- **The corner `L[p, p + w]` of the proper board of the mate vanishes in both reads.** -/
theorem b20Mate_corner_zero :
    Operators.blk (Prof.properPaddedInverse b20Mate) 3 3 (2 + 1) 0 (Fin.last 2) = 0 ∧
    Operators.blk (antiT (Prof.properPaddedInverse b20Mate)) 3 3 (2 + 1) 0 (Fin.last 2) = 0 :=
  ⟨b20Mate_cuts.2.1 3 5 (by norm_num) (by norm_num),
    b20Mate_cuts.2.2.2.2.2.1 3 5 (by norm_num) (by norm_num)⟩

theorem b20Partner_corner_zero :
    Operators.blk (Prof.properPaddedInverse b20Partner) 3 3 (2 + 1) 0 (Fin.last 2) = 0 ∧
    Operators.blk (antiT (Prof.properPaddedInverse b20Partner)) 3 3 (2 + 1) 0 (Fin.last 2) = 0 :=
  ⟨b20Partner_cuts.2.1 3 5 (by norm_num) (by norm_num),
    b20Partner_cuts.2.2.2.2.2.1 3 5 (by norm_num) (by norm_num)⟩

end SkewRestorationClock.Cell
