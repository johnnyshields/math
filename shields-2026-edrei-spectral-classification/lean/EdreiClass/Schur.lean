/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.SchurPolynomial
import EdreiClass.Base

/-!
# Schur polynomials from semistandard Young tableaux

The content of this module now lives in `Shields.Combinatorics.Young.SchurPolynomial`, shared across
the papers in this repository and written in the form a Mathlib pull request would take.  Nothing
was dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (BoundedSSYT BoundedSSYT.ext BoundedSSYT.lt BoundedSSYT.lt_of_mem_cells
  BoundedSSYT.zeros BoundedSSYT.restrict_injective BoundedSSYT.colLen_le
  BoundedSSYT.highestWeight BoundedSSYT.highestWeight_apply schur schur_congr
  isEmpty_boundedSSYT_of_lt_colLen schur_eq_zero_of_lt_colLen schur_nonneg schur_pos
  schur_pos_iff forall_colLen_le_iff schur_pos_iff_rowLens_length rect cells_rect mem_rect
  colLen_rect_of_lt colLen_rect_le entry_rect boundedSSYT_rect_eq schur_rect schur_bot)

end EdreiClass
