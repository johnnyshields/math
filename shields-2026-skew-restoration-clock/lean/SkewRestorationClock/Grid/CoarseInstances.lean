/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CoframeBelow
import SkewRestorationClock.Probes.N20Coframe

/-!
# Non-vacuity of the coarse-letter independence at the mark `pairMark'`

The hypotheses of `Strip.coarse_deriv` and `Strip.coarse_aeval_injective` are met together at
the mark `pairMark'` (period `3`, width `2`) over the row `(7)`: the phase `s = 1` has
`σ_s ≠ 0` for the port label of the case of the mark (the signal of the composite is not the
trivial one, since its words `Y` are nonzero), and `c` is the series of the ratios
`σ_{3i+1} / σ_1`.  The conclusion is the injectivity of the evaluation of `ℚ[x_1, …, x_6]` at
`c_1, …, c_6`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- **Instance**: all hypotheses of `coarse_aeval_injective` hold at `pairMark'` over the row `(7)`,
with `σ_s ≠ 0`, and the conclusion follows. -/
theorem pair_coarse_aeval_injective :
    ∃ (s t : ℕ) (c : LambdaField⟦X⟧), pairMark'.HasPhases s t ∧
      coeff s (diagSignal (pairMark'.compose (skewOf [7] [])) (xPortLabel pairMark'.case)) ≠ 0 ∧
      (∀ i, coeff i c = coeff (i * 3 + s)
          (diagSignal (pairMark'.compose (skewOf [7] [])) (xPortLabel pairMark'.case)) /
        coeff s (diagSignal (pairMark'.compose (skewOf [7] [])) (xPortLabel pairMark'.case))) ∧
      Function.Injective (MvPolynomial.aeval (fun i : Fin (7 - 1) => coeff ((i : ℕ) + 1) c) :
        MvPolynomial (Fin (7 - 1)) ℚ →ₐ[ℚ] LambdaField) := by
  obtain ⟨hR, -⟩ := pair_row_words
  have hcell : IsConnectedSkew (skewOf [3] []) := by decide
  obtain ⟨s, t, -, -, c, -, hph, -, hσ, -, hHc, -⟩ :=
    pair_coframe (A := skewOf [3] []) hcell (by decide)
  refine ⟨s, t, c, hph, hσ, hHc, ?_⟩
  exact coarse_aeval_injective (N := 7) pairMark'_legal pairMark'_period (by norm_num) hph hR
    (by decide +kernel)
    (fun i h1 h2 => by interval_cases i <;> decide +kernel) hσ hHc

end SkewRestorationClock.Grid
