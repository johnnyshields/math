/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.PerronFrobenius
import EdreiClass.Base.TotallyNonneg

/-!
# The Perron root of an entrywise positive matrix

The content of this module now lives in `Shields.LinearAlgebra.Matrix.PerronFrobenius`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (entrySum cwPairs cwSet perronRoot continuous_mulVec_apply isClosed_cwPairs
  isCompact_cwPairs isCompact_cwSet stdSimplex_le_one cw_le_entrySum uniform_mem_stdSimplex
  mulVec_pos_of_stdSimplex exists_perron_eigenvector mulVec_pos_of_nonneg_ne_zero
  le_perronRoot_of_le norm_le_perronRoot perron_eigenvector_unique mulVec_eq_perronRoot_smul
  norm_smul_eq_of_norm_sum_eq eq_perronRoot_of_norm_eq MinorsPos increasingSelections_nonempty
  exists_perron_compound)

end EdreiClass
