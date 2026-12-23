/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/RibbonWeight.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonCoarsenings.RibbonExpansion

/-!
# Equal ribbon Schur functions have equal weight

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:cuts` (`eq:inventory`).

The ribbon Schur function of weight `n` has a nonzero coefficient at the monomial `h_n`
(`coeff_ribbon_single`), and `h_n` has weighted degree `n`, so two equal ribbon Schur functions
of positive weights `n, m` have `n = m`.  This is what lets `thm:main`, stated for equal Schur
functions, drop the weight hypothesis carried by the inventory form.
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings

/-- Equal ribbon Schur functions of positive weights have equal weights: the coefficient of `h_n`
in `r_β` is `(-1)^{|S|} ≠ 0`, while the coefficient of `h_n` in a ribbon Schur function of weight
`m ≠ n` is zero. -/
theorem ribbon_weight_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet m S') (h : ribbon n S = ribbon m S') : n = m := by
  have h1 := coeff_ribbon_single hn hS hn
  have h2 := coeff_ribbon_single hm hS' hn
  rw [h] at h1
  rw [h1] at h2
  by_contra hne
  simp [hne] at h2

end SkewRibbonAYB
