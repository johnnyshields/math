/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.GantmacherKrein
import EdreiClass.Base.GenVandermonde

/-!
# From the compound spectrum to the eigenvalues

The content of this module now lives in `Shields.LinearAlgebra.Matrix.GantmacherKrein`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (charpoly_eval_eq_zero_of_mulVec charpoly_eval_perronRoot compound_map
  perronRoot_compound_eq_prod charpoly_eq_prod_diag_of_upperTriangular
  exists_eigenvector_of_charpoly_root topSel strictMono_topSel val_le_val_of_strictMono
  exists_strictMono_prod_eq prod_filter_val_lt prod_le_prod_topSel
  eq_zero_of_charpoly_zero_root exists_charpoly_eq_prod_of_compound_pos)

end EdreiClass
