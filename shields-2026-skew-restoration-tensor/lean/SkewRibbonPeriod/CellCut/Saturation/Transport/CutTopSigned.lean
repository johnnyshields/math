-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/CutTopSigned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/CutTopSigned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/CutTopSigned.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Contraction.CutTop

/-!
# The signed top-degree statement for a live physical cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a
cell-only proper interior" (`app:cell-cut`, `thm:cell-cut`), the claims in "The original unit
records and simultaneous cut signs" that the degree-`D_t` part of a live cut `N_t` is nonzero, has
a unique least squared-cost monomial, and that monomial carries the sign `(-1)^{D_t - r - 1}`
of `eq:all-cut-sign`.

`CutTopSigned L X Y t r'` is that statement for the raw cut `physCut L X Y t` on a board `(X, Y)`:
the degree-`s - c_t` part is nonzero, and it has a monomial `μ` of coefficient
`(-1)^(c_t + r')`, every other monomial of that degree costing strictly more, where `c_t` is the
number of window rows and `r'` the slot loss.  It is proved on every live cut, with one common
`r'`, by `signed_live` (`Core/CellCutTheorem.lean`).  The paper's stated reason (one sign for all
aliases by factor count) does not hold for the marked cut; the proof computes the coefficient
directly (`topCut_dom`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- The signed top-degree statement for the live cut `t`. -/
def CutTopSigned {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (t : ℤ) (r' : ℕ) : Prop :=
  (∃ e : ℕ+ →₀ ℕ, e.degree = s - (windowRows L X Y t).card ∧ (physCut L X Y t).coeff e ≠ 0) ∧
    ∃ μ : ℕ+ →₀ ℕ, μ.degree = s - (windowRows L X Y t).card ∧
      (physCut L X Y t).coeff μ = (-1 : ℚ) ^ ((windowRows L X Y t).card + r') ∧
      ∀ e : ℕ+ →₀ ℕ, e.degree = s - (windowRows L X Y t).card →
        (physCut L X Y t).coeff e ≠ 0 → e ≠ μ → costExpo μ < costExpo e

theorem CutTopSigned.leastCost {s : ℕ} {L : ℕ} {X Y : Fin s → ℤ} {t : ℤ} {r' : ℕ}
    (h : CutTopSigned L X Y t r') : CutTopLeastCost L X Y t := by
  intro hex
  obtain ⟨_, μ, hd, hc, hm⟩ := h
  refine ⟨μ, hd, ?_, hm⟩
  rw [hc]
  rcases neg_one_pow_eq_or ℚ ((windowRows L X Y t).card + r') with h | h <;> simp [h]

end SkewRibbonPeriod
