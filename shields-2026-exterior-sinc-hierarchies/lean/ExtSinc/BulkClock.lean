/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib
import Shields.Analysis.SpecialFunctions.Trigonometric.PerturbedCosine

/-!
# `lem:bulk-clock`: a perturbed cosine has simple, one-per-cell zeros

§9 `lem:bulk-clock` of `../shields-2026-exterior-sinc-hierarchies.tex` is stated on generic data,
as the paper says: `G_n = cos Ψ_n + E_n` with `Ψ_n = nϑ + δ`, `ϑ` and `δ` real-analytic,
`-ϑ' ≥ c > 0`, and `E_n, E_n'` both `O_I(q^n)`.  Nothing about the staircase enters, and nothing
here needs it.

The conclusions rest on one estimate.  At a zero the cosine is `-E_n`, hence `O(q^n)`, so the sine
is bounded away from `0`; the phase derivative is at least `nc - K` in modulus; and the
perturbation's derivative is `O(q^n)`.  So

  `|G_n'| ≥ (nc - K)/2 - Cq^n`,

positive for all large `n`, uniformly over the interval and with a threshold depending only on
`c`, `K`, `C` and `q`.  That gives simplicity outright, and it gives *at most* one zero on any
stretch where the cosine stays small, by Rolle.  *At least* one zero in each cell is the
intermediate value theorem against the alternation of `cos` at consecutive points of
`Ψ_n^{-1}(πℤ)`, which a perturbation smaller than `1` cannot remove.

The spacing law's identity and its `O(1/n)` scale are `exists_spacing` and `sub_le_of_psi_diff`.
What is not proved is the `O(n^{-2})` refinement, which needs a modulus of continuity for `ϑ'` and
the cell decomposition to index the zeros before consecutive ones can be compared.

Nothing above mentions the staircase, so the mathematics is paper-independent and lives in
`Shields.Analysis.SpecialFunctions.Trigonometric.PerturbedCosine`; this module re-exports it under
the paper's namespace.

Sorry-free.
-/

namespace ExtSinc

export Shields (ClockData pureClock pureClock_clockFn)

/-! ### Axiom footprint -/

/--
info: 'Shields.ClockData.eventually_zeros_simple' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.ClockData.eventually_zeros_simple

/--
info: 'Shields.ClockData.exists_zero_of_cell' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.ClockData.exists_zero_of_cell

/--
info: 'Shields.ClockData.eventually_injOn_of_abs_cos_le' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.ClockData.eventually_injOn_of_abs_cos_le

/--
info: 'Shields.pureClock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shields.pureClock

/--
info: 'Shields.ClockData.exists_spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shields.ClockData.exists_spacing

/--
info: 'Shields.ClockData.sub_le_of_psi_diff' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.ClockData.sub_le_of_psi_diff

end ExtSinc
