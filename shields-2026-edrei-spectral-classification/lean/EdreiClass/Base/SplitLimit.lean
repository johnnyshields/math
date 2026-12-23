/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.Charpoly.SplitLimit

/-!
# Coefficientwise limits of split monic polynomials

The content of this module now lives in `Shields.LinearAlgebra.Matrix.Charpoly.SplitLimit`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (CoeffContinuous CoeffContinuous.const CoeffContinuous.mul CoeffContinuous.sub
  CoeffContinuous.zsmul CoeffContinuous.sum CoeffContinuous.prod coeffContinuous_X_sub_C
  coeffContinuous_prod_X_sub_C coeffContinuous_charmatrix coeffContinuous_charpoly
  card_roots_of_tendsto_coeff)

end EdreiClass
