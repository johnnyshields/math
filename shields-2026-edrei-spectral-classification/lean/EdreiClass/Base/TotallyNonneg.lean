/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound
import EdreiClass.Base.Bidiagonal
import Vendor.MathlibPR.PR39837.MatrixSchurTriangulation

/-!
# Compound matrices

The content of this module now lives in `Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the re-export,
so that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (principal_det_nonneg princPoly princPoly_eval princPoly_coeff_nonneg
  princPoly_coeff_zero one_le_det_one_add_smul det_smul_one_add_pos charpoly_roots_nonneg
  compound compound_apply compound_mul compound_entry_nonneg charpoly_roots_card_two
  det_submatrix_eq_zero_of_lt det_submatrix_diag_of_upperTriangular compound_upperTriangular
  compound_diag det_eq_prod_diag_of_selection_triangular charpoly_of_selection_triangular
  charpoly_compound_of_upperTriangular det_submatrix_one compound_one compoundUnit
  charpoly_compound_conj charpoly_compound_complex)

end EdreiClass
