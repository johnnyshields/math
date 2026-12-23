/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.GenVandermonde
import EdreiClass.Base.PerronFrobenius

/-!
# Generalized Vandermonde determinants are positive

The content of this module now lives in `Shields.LinearAlgebra.Matrix.GenVandermonde`, shared across
the papers in this repository and written in the form a Mathlib pull request would take.  Nothing
was dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (signVariations_lt_card_support expPoly expPoly_coeff expPoly_support
  expPoly_eval genVandermonde det_genVandermonde_ne_zero incCone convex_incCone
  continuous_det_genVandermonde det_genVandermonde_pos_iff det_genVandermonde_pos
  submatrix_genVandermonde minorsPos_genVandermonde minorsNonneg_genVandermonde)

end EdreiClass
