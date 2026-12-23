/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/JetAlgebra.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The linear algebra of the second derivative in `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): the last step of the proof, "The fourth summed term contributes
`-z' \dot r(u) ρ/χ`, the fifth `-2 z' \dot r(u) ρ/χ`.  Thus `z' ρ(u Δ_+ u) = 0`."

`two_starts_algebra` is the module identity on the two readings: with `a = Δ_+ u`,
`a' = Δ_- u`, `a + a' ∈ 𝕂 e`, the paired sum `p_1 + p_2` of `(Δ_σ x - ω b_σ)` in `𝕂 e`, the
first derivatives `D t_± = m ∓ q/χ` of the values `t_σ = r_σ(u)`, and the sum of the two second
derivatives of the projected expression in `𝕂 e`, the vector `6 ω q χ⁻² a` lies in `𝕂 e`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem two_starts_algebra (e a a' p1 p2 : V)
    (χi ω q m m2 m2x t1 t2 κ1 κ2 Dt1 Dt2 c1 c2 c3 : K)
    (hDt1 : Dt1 = m - χi * q) (hDt2 : Dt2 = m + χi * q)
    (hc1 : a + a' = c1 • e) (hc2 : p1 + p2 = c2 • e)
    (hS : (m2 • p1 - (2 * ω * Dt1) • (χi • (a + t1 • e)) + (κ1 - t1 * ω) • ((χi * Dt1) • e)
          + (m2x + χi * (Dt2 * ω)) • a)
        + (m2 • p2 - (2 * ω * Dt2) • (χi • (a' + t2 • e)) + (κ2 - t2 * ω) • ((χi * Dt2) • e)
          + (m2x + χi * (Dt1 * ω)) • a') = c3 • e) :
    ∃ n : K, (6 * χi ^ 2 * ω * q) • a = n • e := by
  subst hDt1 hDt2
  refine ⟨c3 - m2 * c2 - (-2 * ω * χi * (m + χi * q) + m2x + χi * (m - χi * q) * ω) * c1
    - (-2 * ω * χi * ((m - χi * q) * t1 + (m + χi * q) * t2)
      + (κ1 - t1 * ω) * χi * (m - χi * q) + (κ2 - t2 * ω) * χi * (m + χi * q)), ?_⟩
  linear_combination (norm := module) hS - m2 • hc2
    - (-2 * ω * χi * (m + χi * q) + m2x + χi * (m - χi * q) * ω) • hc1

end SkewRestorationClock.Cell
