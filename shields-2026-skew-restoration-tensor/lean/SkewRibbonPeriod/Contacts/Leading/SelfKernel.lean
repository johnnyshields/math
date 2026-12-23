-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/SelfKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/SelfKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/SelfKernel.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.InvEntry

/-!
# The self kernel as a row or column residual

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-self-limit`, `eq:contact-definitions`).

With the contact normalizations `L_E(r) = 1`, `R_E(t) = 1`, the self kernel
`f_E = L_E M R_E` is the residual `(M R_E)(r)` of the omitted row, and equally the residual
`(L_E M)(t)` of the omitted column.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

variable {K : Type*} [CommRing K] {h : ℤ → K} {rowsE rowsF colsE colsF : Finset ℤ} {r t : ℤ}
  {RE LE RF LF : ℤ → K}

theorem pairing_self_right (d : ContactData h rowsE rowsF colsE colsF r t RE LE RF LF) :
    pairing h (rowsE ∪ rowsF) (colsE ∪ colsF) LE RE = rightImage h colsE RE r := by
  have pad : ∀ i, rightImage h (colsE ∪ colsF) RE i = rightImage h colsE RE i := fun i => by
    unfold rightImage
    symm
    refine Finset.sum_subset subset_union_left fun j _ hj => ?_
    rw [d.RE_supp j hj, mul_zero]
  rw [pairing_eq_sum_rightImage, Finset.sum_eq_single r]
  · rw [d.LE_r, one_mul, pad]
  · intro i _ hi
    by_cases hiE : i ∈ rowsE
    · rw [pad, d.RE_row i hiE hi, mul_zero]
    · rw [d.LE_supp i hiE, zero_mul]
  · intro hr
    exact absurd (mem_union_left _ d.r_mem_E) hr

theorem pairing_self_left (d : ContactData h rowsE rowsF colsE colsF r t RE LE RF LF) :
    pairing h (rowsE ∪ rowsF) (colsE ∪ colsF) LE RE = leftImage h rowsE LE t := by
  have pad : ∀ j, leftImage h (rowsE ∪ rowsF) LE j = leftImage h rowsE LE j := fun j => by
    unfold leftImage
    symm
    refine Finset.sum_subset subset_union_left fun i _ hi => ?_
    rw [d.LE_supp i hi, zero_mul]
  rw [pairing_eq_sum_leftImage, Finset.sum_eq_single t]
  · rw [d.RE_t, mul_one, pad]
  · intro j _ hj
    by_cases hjE : j ∈ colsE
    · rw [pad, d.LE_col j hjE hj, zero_mul]
    · rw [d.RE_supp j hjE, mul_zero]
  · intro ht
    exact absurd (mem_union_left _ d.t_mem_E) ht

end Contacts

end SkewRibbonPeriod
