/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.TotallyNonneg.PolyaFrequency
import EdreiClass.Base.Bidiagonal

/-!
# Lower-triangular Toeplitz matrices, and the finite Pólya-frequency case

The content of this module now lives in `Shields.LinearAlgebra.Matrix.ToeplitzLower` and
`Shields.LinearAlgebra.Matrix.TotallyNonneg.PolyaFrequency`, shared across the papers in this
repository and written in the form a Mathlib pull request would take.  Nothing was dropped in the
move and no statement changed; what remains here is the re-export, so that every reference in this
development resolves exactly as before.

`Shields.minorsNonneg_rootProd` is the finite Aissen--Schoenberg--Whitney--Edrei statement of §3
`lem:strict-pf`: the Toeplitz matrix of `∏_{y ∈ ys}(1 + y t)`, `y ≥ 0`, has every
increasing-selection minor nonnegative.
-/

namespace EdreiClass

export Shields (convCoeff rootProdCoeff toeplitzLower toeplitzLower_apply toeplitzLower_mul
  toeplitzLower_one toeplitzLower_rootFactor toeplitzLower_rootProd
  minorsNonneg_rootProd)

end EdreiClass
