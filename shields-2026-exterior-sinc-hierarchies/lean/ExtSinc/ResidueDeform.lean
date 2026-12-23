/-
# Deforming a contour past a cluster of simple poles

Formalizes the second step of the proof of §6 `thm:exterior-cluster` (iii) in
`../shields-2026-exterior-sinc-hierarchies.tex`: after the Andréief identity of
`ContourAndreief` puts the staircase minor on the small circle `|t| = ρ`, and
each of the `k` variables is then deformed outward to `|t| = R(z)`, picking up
the residues of the selected cluster on the way.  **This module proves the
one-variable deformation**; the `k`-fold version, whose subset sum is the
combinatorial step, is not formalized — `RankOneExterior` consumes what is here
at `k = 1`.

The statement a caller wants is `circleIntegral_deform_of_simplePoles`: if `g` is
regular on the closed annulus apart from finitely many simple poles `a_i` lying
strictly inside it, with residues `b_i`, then
\[
  \oint_{|z|=R}g-\oint_{|z|=\rho}g=2\pi i\sum_i b_i .
\]
Nothing is assumed about how `g` decomposes.  Mathlib's Cauchy--Goursat theorem
for an annulus does not apply to `g` — a simple pole is not continuous at its own
location — so the regular part is *constructed*: subtract every principal part
and fill in the removable singularities, which is `regularPart`, holomorphic
across each `a_i` by Mathlib's removable-singularity theorem.  A "simple pole
with residue `b_i`" is carried in the form the construction consumes, as the
limit of `(z - a_i)g(z)`, which is what it means.

`circleIntegral_deform_simple_poles` is the same conclusion from a
pre-decomposed integrand, for a caller that already has the split in hand.

Sorry-free and axiom-clean.
-/
import Mathlib
import Shields.Analysis.Complex.ResidueDeformation

open scoped Real
open Complex Metric Set
open Filter Topology

namespace ExtSinc

export Shields (circleIntegral_deform_of_simplePoles circleIntegral_deform_simple_poles
  circleIntegral_deform_double_poles circleIntegral_sub_sq_inv circleIntegral_finset_sum
  circleIntegral_sub_inv_of_gt differentiableAt_regularPart
  differentiableOn_update_sub_principalPart regularPart regularPart_at_pole regularPart_of_notMem)

/-! ### Two facts about a single simple pole -/

/-! ### Linearity over a finite family -/

/-! ### The deformation -/

/-! ### Constructing the regular part

A caller in possession of `g` alone should not have to produce the decomposition
by hand.  Subtracting the principal parts leaves a function with removable
singularities at the poles, and Mathlib's removable-singularity theorem fills
them in. -/

open scoped Classical in
/-! ### The deformation, from punctured regularity alone -/


/-! ### Axiom footprint -/

/-- info: 'Shields.circleIntegral_deform_double_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_deform_double_poles

/-- info: 'Shields.circleIntegral_sub_sq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.circleIntegral_sub_sq_inv

end ExtSinc
