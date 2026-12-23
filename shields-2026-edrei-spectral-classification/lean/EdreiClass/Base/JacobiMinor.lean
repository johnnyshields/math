/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor
import EdreiClass.Base.BlockPerm
import EdreiClass.Base.Bidiagonal

/-!
# Jacobi's complementary-minor identity

The content of this module now lives in `Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the re-export,
so that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (lowIdx highIdx lowIdx_val highIdx_val le_highIdx strictMono_lowIdx
  strictMono_highIdx splitEquiv splitEquiv_inl splitEquiv_inr det_mul_det_inv_submatrix
  det_submatrix_perm jacobi_minor sigmaConj sigmaConj_apply sigMat sigMat_mul_self
  sigmaConj_eq_conj sigmaConj_mul sigmaConj_neg charpoly_sigmaConj det_submatrix_sigmaConj
  minorsNonneg_sigmaConj_inv)

/-- The low block lands strictly below `k`.  Proved in this development and not in
`Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor`. -/
theorem lowIdx_lt {k m N : ℕ} (hN : k + m = N) (a : Fin k) :
    ((Shields.lowIdx hN a : Fin N) : ℕ) < k := a.isLt

end EdreiClass
