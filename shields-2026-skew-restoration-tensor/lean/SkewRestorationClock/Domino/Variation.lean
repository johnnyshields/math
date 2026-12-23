/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Variation.lean (neutral strip)
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Domino.CyclicPeriodSum

/-!
# The variations `∂𝓗 = 𝓗 z^k` on the field of the letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`: positive inputs `f = z^k` are variations of the proper letters).

`hder_jtSeries` supplies the hypothesis `hder` of `cyc_period_sum` for `K = Frac Λ` and the generic
heat `H = jtSeries`: for every `k ≥ 1` a derivation `∂` with `∂H ≡ H z^k` through degree `2p - 1`.
Up to `k ≤ 2p` it is the letter variation of `Ribbon.exists_variation`; beyond, the zero derivation.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries

theorem hder_jtSeries (p : ℕ) :
    ∀ k, 1 ≤ k → ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField,
      IsVariation D (2 * p) jtSeries ((X : PowerSeries LambdaField) ^ k) := by
  intro k hk
  by_cases h : k ≤ 2 * p
  · exact SkewRestorationClock.Ribbon.exists_variation (2 * p) k hk h
  · refine ⟨0, fun n hn => ?_⟩
    rw [coeff_serD, coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
    simp

end SkewRestorationClock.Domino
