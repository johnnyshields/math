/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.DesnanotJacobi

/-!
# Desnanot–Jacobi condensation

The content of this module now lives in `Shields.LinearAlgebra.Matrix.DesnanotJacobi`, shared
across the papers
in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace EdreiRecon

export Shields (auxN mul_auxN_apply det_of_basis_column cornerCleared
  det_mul_auxN det_cornerCleared_step cornerCleared_last_col det_mul_auxN_eq_interior auxU auxV
  auxN_eq_one_add det_auxN desnanot_jacobi_adjugate_mul_det adjugate_corner_zero_zero
  adjugate_corner_last_last adjugate_corner_offdiag_mul cornerCleared_interior
  desnanot_jacobi_mul_det desnanot_jacobi_of_det_ne_zero desnanot_jacobi)

end EdreiRecon
