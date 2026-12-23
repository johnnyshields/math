/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ProbeContact
import SkewRestorationBash.GeneralMarkReference
import SkewRestorationBash.BoundaryCorrection
import SkewRestorationBash.ReflectedResidual
import SkewRestorationBash.NativeProbeWords
import SkewRestorationBash.GeneralMarkSolution

/-!
# The general-mark route of `subsec:maximal-words-aj`: what is proved and what is an input

This module only gathers the route.  Every declaration named below is fully proved.

## Proved, for every legal mark (any width, attachment case, phases)

* `native_row_probe_words`: closed words of the native row probe, slots included.
* `PeriodicModule.periodic_module`, `quotient_solution`, `invertible'_of_det_ne_zero`
  (`hi:periodic-module`, finite complete-period form, the `κ ≠ 0` form of its hypothesis).
* `Contact.contact_functional` (`a12low:contact`), with the flag lists as inputs.
* `general_mark_coframe_solution`, `general_mark_coframe_factorization`: the coframe of a profile of
  the composite solves the directional equations and is `γ U(z^p)`.
* `PeriodicModule.solution_eq_probe_conv`, `probe_contact_equations`, `grid_unknown_zero`: the same
  relative to any unit probe, with the contact equations on the grid unknowns.
* `Rational.grid_unknowns_rational_contact`, `grid_unknowns_coarse_contact`, `grid_unknowns_coarse_of_cut`,
  `grid_unknowns_coarse_of_probe`: the grid unknowns lie in any subfield (constants of a derivation)
  containing the probe functionals at the contact positions; uniqueness of the system is derived from
  the inverse laws, not assumed.
* `general_mark_reference_action`: the reference action of the stencil for every legal mark.
* `lengthen`, `lengthen_flag_shape`, `lengthen_boundary_correction`, `lengthen_boundary_residual`
  (`a20local:boundary-module`, local solve; the corrected coframe is in the native module through `S`
  by `general_mark_coframe_solution` for the lengthened chart).
* `Contact.terminal_one_sided_equation`, `terminal_residual_eq_reflected_row` (the one-sided spectator
  equation and `r = e_Sᵗ M_c`).

## Inputs that remain, with the statement that supplies each

* The determinant of the first window is nonzero (`Invertible' I C raw`): hypothesis of
  `hi:module`.
* The true cuts (both inverse laws on the block below `M p`, on the block below `S`): the cut facts of
  `a20local:anchor-end` and of the cap or link construction.
* The words of the profile agree with the native word off the variable slots, so that the retained
  flags have the module shape (`hcol`, `hrow`) and the probe retains no column at positive-grid copies
  of an absent column (`hnocol`): the common-windows statement of the specified mate.
* Low-field constancy of the probe's coefficients and of its products with the raw series below the
  period (`hlow`, `hlowprod`): the low raws are fixed by the protected spectator.
* Constancy of the terminal residual of the probe where it retains no row (`hterm`): the monic
  response of the native row probe in the selected residue.
* The value of the correction scalar `χ_Y` as the monic response in the coarse field: the residual
  scalar of `lengthen_boundary_residual` against the residue-field normalization of the probe.

## Not covered

* The one-period extension of the regular-high stencil in the form of the paper (its closed-window
  statement is `child_stencil_prefix` combined with `grid_unknowns_coarse_of_probe`).
* The translation covariance of compensating columns beyond the contact positions.
-/

namespace SkewRestorationBash

end SkewRestorationBash
