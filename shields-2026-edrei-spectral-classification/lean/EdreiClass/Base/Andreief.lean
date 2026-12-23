/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.CauchyBinet

/-!
# Cauchy–Binet and the discrete Andréief expansion

The content of this module now lives in `Shields.LinearAlgebra.Matrix.CauchyBinet`, shared across
the papers in this repository and written in the form a Mathlib pull request would take.  Nothing
was dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (increasingSelections mem_increasingSelections det_mul_eq_sum_increasing
  det_gram_eq_sum_increasing factorial_mul_det_gram)

end EdreiClass
