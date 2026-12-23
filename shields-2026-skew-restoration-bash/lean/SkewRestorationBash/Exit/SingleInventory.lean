/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleInventoryUse
import SkewRestorationBash.Exit.SingleResponseStep

/-!
# Assembling the inventory

Two parents with the same whole have equal sums of the degree-`t` coefficients of their two
coframes modulo the raws below `t`.  Differentiating in a raw at or above `t` kills that
difference, so the logarithmic derivatives of the greatest heads at the two ends agree, and the
multiset of their wholes is determined.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response Hprod MvPolynomial

/-- **Inventory assembly.**  The degree-`t` coefficients of the two coframes of each parent have
derivative in `h_m`, for `t ≤ m`, equal to minus the logarithmic derivatives in `h_v` of the wholes
of the greatest heads. -/
theorem inventory_assembly {r s : ℕ} (A : Profile r) (B : Profile s) (N : ℕ+)
    (hA : ((N : ℕ) : ℤ) = A.xi 0) (hB : ((N : ℕ) : ℤ) = B.xi 0) (h : A.schur = B.schur)
    {t : ℕ} (ht0 : 0 < t) (htN : t < (N : ℕ))
    (hmid : ∀ a, 0 < a → a < t →
      InVars (rawsBelow t) ((profileForwardCoframe A).coeff a) ∧
        InVars (rawsBelow t) ((profileReflectedCoframe A).coeff a) ∧
        InVars (rawsBelow t) ((profileForwardCoframe B).coeff a) ∧
        InVars (rawsBelow t) ((profileReflectedCoframe B).coeff a))
    (m v : ℕ+) (hm : t ≤ (m : ℕ)) (Ms Mt : Multiset Lambda)
    (hirr : ∀ s ∈ Ms + Mt, Irreducible s) (hdeg : ∀ s ∈ Ms + Mt, 1 ≤ s.degreeOf v)
    (hder : ∀ s ∈ Ms + Mt, pderiv v s ≠ 0 ∧ (pderiv v s).degreeOf v = 0)
    (hassoc : ∀ s ∈ Ms + Mt, ∀ u ∈ Ms + Mt, Associated s u → s = u)
    (hgA : gradK m ((profileForwardCoframe A).coeff t + (profileReflectedCoframe A).coeff t) =
      -(Ms.map fun s => iota (pderiv v s) / iota s).sum)
    (hgB : gradK m ((profileForwardCoframe B).coeff t + (profileReflectedCoframe B).coeff t) =
      -(Mt.map fun s => iota (pderiv v s) / iota s).sum) : Ms = Mt := by
  have hd := (response_step A B N hA hB h ht0 htN hmid).gradK_eq_zero_of_le m hm
  rw [map_sub, hgA, hgB] at hd
  exact schur_multiset_eq_of_sum v Ms Mt hirr hdeg hder hassoc (by linear_combination -hd)

end Bridge

end SkewRestorationBash
