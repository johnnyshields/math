/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/SigmaPort.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.StripSupport
import SkewRestorationClock.Strip.WordsPorts

/-!
# The port entry of a strip signal is nonzero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
first sequence on a row strip is `a_0, 0, …`, and the second is `b_0 c_j`, with `a_0 b_0 ≠ 0`,
`c_0 = 1`."

For a legal mark `ω` with phases `(s, t)` and any connected outer `R`, the entry of the signal of
`ω ∘ R` at the second port, the label `xPortLabel` at the phase `s`, is nonzero
(`sigma_port_ne_zero`): its support bit is `1 - X_R(0) = 1` (`Words.compose_signals`), and a signal
is nonzero on its support (`diagSignal_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip PowerSeries

/-- **`σ_s ≠ 0`.**  The second-port entry of the signal of `ω ∘ R` at the phase `s` is nonzero. -/
theorem sigma_port_ne_zero {ω : MarkedInner} {s t p : ℕ} {R : Diagram} (hω : ω.IsLegal)
    (hp : ω.period = p) (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) :
    coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · cases hℓ : xPortLabel ω.case
    · simp only [diagSignal, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_jtSeries,
        constantCoeff_diagU, mul_one]
      exact one_ne_zero
    · simp only [diagSignal, coeff_zero_diagU]
      exact one_ne_zero
  · have hB := hω.isConnectedSkew_compose hR
    have hsw := (phases_le hω hph).1
    have hspan := span_compose_nat hω hp hR
    have h := (compose_signals hω hp hph hR (j := 0) (Nat.zero_le _)).2
    rw [zero_mul, zero_add, wordX_zero] at h
    exact diagSignal_ne_zero hB _ hs (by omega) (by simpa using h)

end SkewRestorationClock.Grid
