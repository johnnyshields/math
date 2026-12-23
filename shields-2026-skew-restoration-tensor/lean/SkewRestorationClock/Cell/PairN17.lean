/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairN17.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Link
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Strip.Band

/-!
# A pair of span `17` whose first internal head is nonspanning in both reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).

`n17Mate` and `n17Partner` are profiles with `10` rows, `p = 3`, `w = 2`, `M = 5`, span `17`: the
composites of the legal mark `pairMark` of the `N = 20` pair with the two ribbons `(1, 2, 1, 1)` and
`(1, 1, 2, 1)` (half-turns of each other), read through `rotate (transpose ·)` of the profile
cells.  The proper flags:
* mate: rows `{2, 3, 5, 6, 8, 11, 12, 14, 15}`, columns `{1, 3, 4, 6, 7, 9, 12, 13, 15}`;
* partner: rows `{2, 3, 5, 8, 9, 11, 12, 14, 15}`, columns `{1, 3, 4, 6, 9, 10, 12, 13, 15}`.
The corner `L[p, p + w] = L[3, 5]` of the proper board vanishes in both reads (cuts at `4` and at
`13`), for the mate and for the partner.  The partner is not the half-turn of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Grid
  SkewRestorationClock.Strip

def n17Mate : Profile 9 where
  r := ![2, 2, 2, 3, 4, 2, 2, 2, 2, 2]
  g := ![0, 1, 0, 2, 1, 0, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def n17Partner : Profile 9 where
  r := ![2, 2, 2, 2, 2, 3, 4, 2, 2, 2]
  g := ![0, 1, 0, 1, 0, 2, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The ribbon `(1, 2, 1, 1)`. -/
def n17OutA : Profile 3 where
  r := ![1, 2, 1, 1]
  g := ![0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The ribbon `(1, 1, 2, 1)`. -/
def n17OutB : Profile 3 where
  r := ![1, 1, 2, 1]
  g := ![0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem n17Mate_span : Prof.span n17Mate = 17 := by decide +kernel
theorem n17Partner_span : Prof.span n17Partner = 17 := by decide +kernel
theorem n17Mate_rows : profRows n17Mate = {2, 3, 5, 6, 8, 11, 12, 14, 15} := by decide +kernel
theorem n17Mate_cols : profCols n17Mate = {1, 3, 4, 6, 7, 9, 12, 13, 15} := by decide +kernel
theorem n17Partner_rows : profRows n17Partner = {2, 3, 5, 8, 9, 11, 12, 14, 15} := by decide +kernel
theorem n17Partner_cols : profCols n17Partner = {1, 3, 4, 6, 9, 10, 12, 13, 15} := by decide +kernel

/-- The outer of the mate composite. -/
def n17OuterM : Diagram := rotate (transpose n17OutA.cells)

/-- The outer of the partner composite. -/
def n17OuterP : Diagram := rotate (transpose n17OutB.cells)

theorem n17OuterM_connected : IsConnectedSkew n17OuterM := by decide +kernel
theorem n17OuterP_connected : IsConnectedSkew n17OuterP := by decide +kernel

theorem n17Mate_composite : normalize n17Mate.cells = normalize (pairMark.compose n17OuterM) := by
  decide +kernel

theorem n17Partner_composite :
    normalize n17Partner.cells = normalize (pairMark.compose n17OuterP) := by
  decide +kernel

/-- The outers are half-turns of each other, up to translation. -/
theorem n17OuterP_eq_rotate : normalize (rotate n17OuterM) = normalize n17OuterP := by
  decide +kernel

theorem n17_cellSchur_outers : cellSchur n17OuterM = cellSchur n17OuterP := by
  rw [← cellSchur_normalize n17OuterP, ← n17OuterP_eq_rotate, cellSchur_normalize,
    cellSchur_rotate]

/-- **The skew Schur functions of the mate and of the partner are equal.** -/
theorem n17Schur : n17Mate.schur = n17Partner.schur := by
  have h1 : cellSchur n17Mate.cells = cellSchur (pairMark.compose n17OuterM) := by
    rw [← cellSchur_normalize n17Mate.cells, n17Mate_composite, cellSchur_normalize]
  have h2 : cellSchur n17Partner.cells = cellSchur (pairMark.compose n17OuterP) := by
    rw [← cellSchur_normalize n17Partner.cells, n17Partner_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq pairMark_legal n17OuterM_connected n17OuterP_connected
    n17_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

/-- The partner is not the half-turn of the mate: the proper column sets differ. -/
theorem n17_not_halfturn :
    profCols n17Partner ≠ (profRows n17Mate).image (fun x => 17 - x) := by
  rw [n17Partner_cols, n17Mate_rows]; decide +kernel

theorem n17Mate_hAt : hAt (profRows n17Mate, profCols n17Mate) 4 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 13 = 0 := by
  rw [n17Mate_rows, n17Mate_cols]; exact ⟨by decide +kernel, by decide +kernel⟩

theorem n17Partner_hAt : hAt (profRows n17Partner, profCols n17Partner) 4 = 0 ∧
    hAt (profRows n17Partner, profCols n17Partner) 13 = 0 := by
  rw [n17Partner_rows, n17Partner_cols]; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem n17_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 17) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 17) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

/-- **The corner `L[p, p + w]` of the proper board of the mate vanishes** (cut at `4`). -/
theorem n17Mate_corner_zero :
    Operators.blk (Prof.properPaddedInverse n17Mate) 3 3 (2 + 1) 0 (Fin.last 2) = 0 :=
  (n17_cut n17Mate n17Mate_span 4 (by norm_num) (by norm_num) n17Mate_hAt.1) 3 5
    (by norm_num) (by norm_num)

/-- **The corner of the turned proper board of the mate vanishes** (cut at `13`). -/
theorem n17Mate_corner_zero_turn :
    Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) 3 3 (2 + 1) 0 (Fin.last 2) = 0 := by
  have c13 := n17_cut n17Mate n17Mate_span 13 (by norm_num) (by norm_num) n17Mate_hAt.2
  have e : Prof.span n17Mate + 1 - 5 = 13 := by rw [n17Mate_span]
  have c5 : IsCut (antiT (Prof.properPaddedInverse n17Mate)) 5 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := 5) (by rw [e]; exact c13)
  exact c5 3 5 (by norm_num) le_rfl

/-- The same for the partner. -/
theorem n17Partner_corner_zero :
    Operators.blk (Prof.properPaddedInverse n17Partner) 3 3 (2 + 1) 0 (Fin.last 2) = 0 :=
  (n17_cut n17Partner n17Partner_span 4 (by norm_num) (by norm_num) n17Partner_hAt.1) 3 5
    (by norm_num) (by norm_num)

theorem n17Partner_corner_zero_turn :
    Operators.blk (antiT (Prof.properPaddedInverse n17Partner)) 3 3 (2 + 1) 0 (Fin.last 2) = 0 := by
  have c13 := n17_cut n17Partner n17Partner_span 13 (by norm_num) (by norm_num) n17Partner_hAt.2
  have e : Prof.span n17Partner + 1 - 5 = 13 := by rw [n17Partner_span]
  have c5 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 5 :=
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 5) (by rw [e]; exact c13)
  exact c5 3 5 (by norm_num) le_rfl

end SkewRestorationClock.Cell
