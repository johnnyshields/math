/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprodTop

/-!
# The derivative of a quotient in the raws of `S`

A quotient of polynomials in the raws of `S` has zero derivative in any raw outside `S`.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response MvPolynomial

theorem InVars.gradK_eq_zero {S : Finset ℕ+} {x : LamK} (hx : InVars S x) (m : ℕ+)
    (hm : m ∉ S) : gradK m x = 0 := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  have h1 : pderiv m a = 0 := pderiv_eq_zero_of_notMem_vars (fun h => hm (ha h))
  have h2 : pderiv m b = 0 := pderiv_eq_zero_of_notMem_vars (fun h => hm (hb h))
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, gradK_iota, h1, h2]
  simp

/-- A raw at or above the seam is outside the raws below it. -/
theorem InVars.gradK_eq_zero_of_le {d : ℕ} {x : LamK} (hx : InVars (rawsBelow d) x) (m : ℕ+)
    (hm : d ≤ (m : ℕ)) : gradK m x = 0 :=
  hx.gradK_eq_zero m (notMem_rawsBelow m d hm)

end Hprod

end SkewRestorationBash
