-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/CutTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/CutTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/CutTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound
import SkewRibbonPeriod.CellCut.Saturation.Transport.Monomials

/-!
# The top-degree statement for a physical cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a
cell-only proper interior" (`app:cell-cut`, `thm:cell-cut`), the claim in "The original unit
records and simultaneous cut signs" that the degree-`D_t` part of `N_t` has a unique least
squared-cost monomial, with coefficient `±1`.

`CutTopLeastCost L X Y t` says: for a board `(X, Y)`, the degree-`s - c_t` part of
`physCut L X Y t` has a monomial `μ` of coefficient `1` or `-1` such that every other monomial of
that degree with nonzero coefficient has strictly larger cost.  It was checked by exhaustive
computation on all strictly decreasing Hessenberg boards with adjacent gaps in `{0,1}`, at most
four rows, `L ∈ {2,3}` and every `t` for which the top part is nonempty.  On the live cuts it
follows from `CutTopSigned` (`CutTopSigned.leastCost`), which `signed_live` proves.
The paper's stated reason (all aliases of a monomial carry one sign by factor count) does not
hold for the marked cut, since marked coarsenings with different block counts can give the same
monomial with opposite signs.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- The unique least-cost monomial of the degree-`D_t` part of a physical cut has coefficient `±1`
(whenever that part is nonzero). -/
def CutTopLeastCost {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) : Prop :=
  (∃ e : ℕ+ →₀ ℕ, e.degree = s - (windowRows L X Y t).card ∧ (physCut L X Y t).coeff e ≠ 0) →
    ∃ μ : ℕ+ →₀ ℕ, μ.degree = s - (windowRows L X Y t).card ∧
      ((physCut L X Y t).coeff μ = 1 ∨ (physCut L X Y t).coeff μ = -1) ∧
      ∀ e : ℕ+ →₀ ℕ, e.degree = s - (windowRows L X Y t).card →
        (physCut L X Y t).coeff e ≠ 0 → e ≠ μ → costExpo μ < costExpo e

end SkewRibbonPeriod
