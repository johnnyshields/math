/-
# The geometric tail of the exterior expansion

Formalizes the estimate that closes the proof of §6 `thm:exterior-cluster` (iii)
in `../shields-2026-exterior-sinc-hierarchies.tex`.  After the `k` contours of
`eq:andreief-staircase` are pushed out to `|t_a| = R`, every term other than the
all-residue one leaves at least one variable on that circle, where its factor
`t_a^{-n-k}` has modulus `R^{-n-k}`; a residue at a selected pole of modulus
`s < R` contributes `s^{-n-k}` instead.  The outer term is therefore smaller than
the residue scale by `(s/R)^{n+k}` per variable left outside, and that ratio is
geometric.

Two statements carry this.  `norm_circleIntegralPow_le` is the ML bound for the
`k`-fold contour integral: the polycircle has total angular measure `(2π)^k` and
each variable contributes a Jacobian of modulus `R`.  `norm_circleIntegralPow_outer_le`
puts the resulting bound in the form the paper compares against — the residue
scale times a power of `q = s/R` — and `tendsto_circleIntegralPow_outer` reads off
that the normalized outer contribution tends to zero, geometrically, as soon as
one variable stays on the contour.

The error term of `eq:exterior-determinant-asymptotic` is `O(q_K^n)` with
`q_K < 1`, and this is where that geometry comes from: a gap between two moduli,
not a saddle point.  Nothing here uses a steepest-descent or Laplace estimate.

Sorry-free and axiom-clean.
-/
import ExtSinc.ContourAndreief
import Shields.MeasureTheory.Integral.CircleAndreiefBounds

open scoped Real
open MeasureTheory Complex Set

namespace ExtSinc

export Shields (norm_circleIntegralPow_le_of_nonneg angleMeasure_univ
  instIsFiniteMeasureAngleMeasure norm_circleIntegralPow_le norm_circleIntegralPow_outer_div_le
  norm_circleIntegralPow_outer_le norm_prod_zpow_of_mem_polyCircle tendsto_circleIntegralPow_outer)

variable {k : ℕ} {ρ : ℝ}

/-! ### The total angular measure -/

/-! ### The ML bound -/

/-! ### The geometric comparison -/

end ExtSinc
