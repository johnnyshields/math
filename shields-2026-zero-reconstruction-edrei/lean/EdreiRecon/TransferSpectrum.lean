/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Transfer
import Shields.LinearAlgebra.Matrix.GantmacherKrein

/-!
# The transfer block's spectrum, through Gantmacher--Krein

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 (`thm:transfer`): that `K̂` is
oscillatory, and the spectral consequences the paper draws from it.

`Transfer` proves the two elementary hypotheses of the Gantmacher--Krein criterion outright
(total nonnegativity and nonsingularity) and reduces the third to positivity of the
deleted-row/deleted-column minors of `W` at adjacent index pairs -- the skew-hook estimate.
What it recorded as being "outside this module" was the implication *criterion ⟹ oscillatory*
together with everything the paper reads off oscillation.

`Shields.GantmacherKrein` supplies the second half of that: comparing the Perron roots of the
successive compounds `∧^r A` recovers the individual eigenvalues, so with every **surviving
compound entrywise positive** the characteristic polynomial splits over `ℝ`.  The two theorems
below wire that to the transfer block, with compound positivity named and in the type.

**Compound positivity is not what the criterion gives**, and
`EdreiRecon.OscillationSpectrum.not_forall_compoundPos_of_oscillatoryCriterion` refutes the
implication: a `3 × 3` Jacobi matrix satisfies the criterion and has a zero entry, so already
`∧^1` of it fails to be entrywise positive.  The criterion constrains only the three central
diagonals.  So the two theorems below are sound but not the route to `thm:transfer`; the route is
`OscillationSpectrum.exists_charpoly_eq_prod_of_isOscillatory`, which asks for oscillation -- some
power totally positive, which is what the criterion is a criterion *for* -- and proves the
splitting from it through the primitive Perron--Frobenius theory of
`EdreiRecon.PrimitivePerron`.  One classical input is left, `criterion ⟹ oscillatory`, and the
criterion itself is already proved here for `K̂`
(`Transfer.oscillatoryCriterion_transferBlock_of_hook`).

Worth recording, because it bounds how much rests on this: **nothing downstream in this tree
consumes oscillation.**  `Transfer.charpoly_roots_pos` and
`Transfer.logistic_mem_Ioo_of_charpoly_root` get the paper's conclusion — every eigenvalue
positive, so every zero `λ/(1+λ)` lies in `(0,1)` — from total nonnegativity and nonsingularity
alone.  Oscillation is a statement `thm:transfer` makes, not a hypothesis this development needs.

Sorry-free.
-/

open Polynomial

namespace EdreiRecon

variable {k m n : ℕ}

/-- **The transfer block's characteristic polynomial splits over `ℝ`**, given entrywise
positivity of its surviving compounds.

This is `Shields.exists_charpoly_eq_prod_of_compound_pos` at `K̂`.  Compound positivity is a
strictly stronger input than the Gantmacher--Krein criterion supplies, so it stays in the type
rather than in prose; `OscillationSpectrum.exists_charpoly_eq_prod_of_isOscillatory` reaches the
same conclusion from oscillation, which is the hypothesis the criterion is a criterion for. -/
theorem exists_charpoly_eq_prod_transferBlock (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ r, r ≤ m → Shields.compound r (transferBlock hn hm W) ≠ 0 →
      ∀ f g : Shields.increasingSelections r m,
        0 < Shields.compound r (transferBlock hn hm W) f g) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm W).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  Shields.exists_charpoly_eq_prod_of_compound_pos _ hpos

/-- The same conclusion with the criterion carried alongside, so that the statement reads as
`thm:transfer` states it: the criterion's three hypotheses, plus compound positivity, give a
spectrum that is real with multiplicity. -/
theorem exists_charpoly_eq_prod_of_criterion (hn : k + m = n) (hm : m + k = n)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (_hcrit : OscillatoryCriterion (transferBlock hn hm W))
    (hpos : ∀ r, r ≤ m → Shields.compound r (transferBlock hn hm W) ≠ 0 →
      ∀ f g : Shields.increasingSelections r m,
        0 < Shields.compound r (transferBlock hn hm W) f g) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm W).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_transferBlock hn hm hpos

end EdreiRecon
