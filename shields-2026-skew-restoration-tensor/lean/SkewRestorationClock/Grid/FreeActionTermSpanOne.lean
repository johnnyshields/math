/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermSpanOne.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermKinds
import SkewRestorationClock.Probes.TrialWitness

/-!
# The terminal monic of a one-cell outer is not small

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`): "an incident child has strip derivative by `eq:strip`, even at its
terminal by the vanishing correction and fixed monic."

`TermDataStrip.hκ` asks `FSmall fpr (χ_A(c) / c_1)` with `χ_A(c) = [z^M](c · l)`.  For an outer of
span `M = 1` (a single cell, the case `a = t = 1`) the coarse input is `l = 1`, so `χ_A(c) = c_1`
and the ratio is `1`, which is not small at a prime.  `not_termDataStrip_span_one`: no
`TermDataStrip` with `M = 1` exists (the coarse letter `c_1` is nonzero by
`coarse_aeval_injective`).  Hence the terminal route of the strip chain is empty at `t = 1`: both
`exists_termDataStrip_row` and `exists_termDataStrip` need `M ≥ 2`, and the terminal head of a
one-cell outer (every end and child at `a = t = 1`) needs a different derivative.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- `1` is not small at a prime. -/
theorem not_fsmall_one {fpr : Lambda} (hf : Prime fpr) : ¬ FSmall fpr 1 := by
  rintro ⟨a, b, ha, hb, h⟩
  rw [one_mul] at h
  have : b = a := (IsFractionRing.injective Lambda LambdaField) h
  exact hb (this ▸ ha)

/-- **No terminal datum has an outer of span one.** -/
theorem not_termData_span_one {p a : ℕ} {fpr : Lambda} (T : TermData fpr p a) (hM : T.M = 1) :
    False := by
  have hinj := coarse_aeval_injective T.hω T.hp T.hf2 T.hph T.hR T.hspR T.hRrow T.hσ T.hHc
  have hN : 2 ≤ T.N := by have := T.hMN; omega
  have hc1 : coeff 1 T.c ≠ 0 := by
    have h0 : (0 : ℕ) < T.N - 1 := by omega
    have hne : (MvPolynomial.X ⟨0, h0⟩ : MvPolynomial (Fin (T.N - 1)) ℚ) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    intro h
    apply hne
    apply hinj
    simpa using h
  have hc0 : coeff 0 T.c = 1 := by
    rw [T.hHc 0, zero_mul, zero_add]; exact div_self T.hσ
  have hlM := T.hlM
  rw [hM] at hlM
  have hk := T.hκ
  rw [hM] at hk
  have hmul : coeff 1 (T.c * T.l) = coeff 1 T.c := by
    rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
    simp [hlM, T.hl0, hc0]
  rw [hmul, div_self hc1, map_one, one_mul] at hk
  exact not_fsmall_one T.hfpr hk

/-- The same for the data of a `TermDataStrip`. -/
theorem not_termDataStrip_span_one {p a : ℕ} {fpr : Lambda} (T : TermDataStrip fpr p a)
    (hM : T.M = 1) : False :=
  not_termData_span_one T.toTermData hM

/-- **At the `N = 20` pair the incident child is not terminal data.**  The first occurrence of the
mate is `ω ∘ cellD` with `span cellD = 1 = a = t`, so it is terminal at the head, and no `TermData`
has this outer. -/
theorem n20_child_not_termData {p a : ℕ} {fpr : Lambda} (T : TermData fpr p a)
    (hA : T.A = Probes.cellD) : False :=
  not_termData_span_one T (by rw [← T.hspA, hA]; exact Probes.cellD_span)

end SkewRestorationClock.Grid
