/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndPoles.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndAssemble
import SkewRestorationClock.Operators.SumSqPole

/-!
# No pole is left in the top square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:top-square`): "At every pole of `r(e_d)` the preceding argument
has killed the residues of these entries.  At any other possible pole the double coefficient on the
left is a sum of squares over a formally real field ... and the right side has no double pole.  ...
Thus there are no poles left; weight `-d` forces zero for `d > 0`."

`PoleExp`: an irreducible linear form `s = a h_b + R` of `Λ` with an expansion `ι` of its fraction
field at the pole coordinate.  `diag_regular_of_top_square`: if `∑ f_l² = r ∑ f_l` in the fraction
field, and the `f_l` are regular at every pole of `r`, then they are regular at every pole
(`regular_of_sum_sq` at the poles where `r` is regular).  `diag_zero_of_top_square` adds the step
from no poles to zero (polynomiality of the entries and the weight argument), as a hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon Finset

/-- An irreducible linear form with an expansion of the fraction field at its pole coordinate. -/
structure PoleExp where
  b : ℕ+
  s : Lambda
  a₀ : Lambda
  R₀ : Lambda
  hs : LinForm b s a₀ R₀
  hirr : Irreducible s
  ι : LambdaField →+* LaurentSeries KK
  hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p

/-- **No new pole in the top square.** -/
theorem diag_regular_of_top_square {ι' : Type*} (S : Finset ι') (f : ι' → LambdaField)
    (r : LambdaField) (hid : ∑ l ∈ S, f l ^ 2 = r * ∑ l ∈ S, f l)
    (hsing : ∀ E : PoleExp, ¬ Regular (E.ι r) → ∀ l ∈ S, Regular (E.ι (f l))) :
    ∀ E : PoleExp, ∀ l ∈ S, Regular (E.ι (f l)) := by
  intro E
  by_cases hr : Regular (E.ι r)
  · have h := congrArg E.ι hid
    simp only [map_sum, map_mul, map_pow] at h
    exact regular_of_sum_sq S (fun l => E.ι (f l)) (E.ι r) hr h
  · exact hsing E hr

/-- **The diagonal of the top square vanishes**, from the vanishing of every diagonal entry with no
pole (polynomiality of the entries and the weight argument, `hpoly`). -/
theorem diag_zero_of_top_square {ι' : Type*} (S : Finset ι') (f : ι' → LambdaField)
    (r : LambdaField) (hid : ∑ l ∈ S, f l ^ 2 = r * ∑ l ∈ S, f l)
    (hsing : ∀ E : PoleExp, ¬ Regular (E.ι r) → ∀ l ∈ S, Regular (E.ι (f l)))
    (hpoly : (∀ E : PoleExp, ∀ l ∈ S, Regular (E.ι (f l))) → ∀ l ∈ S, f l = 0) :
    ∀ l ∈ S, f l = 0 :=
  hpoly (diag_regular_of_top_square S f r hid hsing)

end SkewRestorationClock.Operators
