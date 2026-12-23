/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairChartStop

/-!
# `hXd` from the native action of the head `1` and of the reference

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`: "its principal projection agrees on `R_0` with a native neutral projection").

`hXd_of_native_action`: if the plus block at the head `1` and the plus block at the reference head `s₀` both
act on `R_0` as one matrix `N` (the native neutral projection with the gauge of the board), then
`(P_1 - P_{s₀}) v = 0` on `R_0`, which is the `hXd` field of `RunStructural`.

The first half, for the head `1`, is `lem:free-action` (`FreeHeadAction`, with the end-board gauge identified
with that of the board through degree `w`).  The second half, `refNative_rho`, is the named sub-statement:
the reference block `P_{s₀}` acts on `R_0` as the native neutral projection.  It holds when the first-row
difference `P_{s₀} - N` is a multiple of `E_0` (the two neutral choices differ by `E_0`; a native head differs from
the neutral one by a first row `e ⊗ r`, and `(e ⊗ r) v = (r · v) e_0` vanishes on `R_0` exactly when `r` is a
multiple of `ρ`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- The reference acts on `R_0` as the native neutral projection `N`. -/
def RefNativeRho (m w p s₀ : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m L) ⬝ᵥ v = 0 → pB m L (s₀ * p) w *ᵥ v = N *ᵥ v

theorem hXd_of_native_action {m w p s₀ : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (h1 : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m L) ⬝ᵥ v = 0 →
      pB m L (1 * p) w *ᵥ v = N *ᵥ v)
    (hs : RefNativeRho m w p s₀ L N) :
    ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m L) ⬝ᵥ v = 0 →
      (pB m L (1 * p) w - pB m L (s₀ * p) w) *ᵥ v = 0 := by
  intro v hv
  rw [Matrix.sub_mulVec, h1 v hv, hs v hv, sub_self]

end SkewRestorationClock.Compensation
