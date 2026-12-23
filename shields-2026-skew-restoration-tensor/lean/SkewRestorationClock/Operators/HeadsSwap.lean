/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSwap.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPerIndex

/-!
# The mate reference is a source head modulo `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "The source has its own references with all deviations zero."

`InitBlockAgree PH0 Fp0 Fm0`: the initial plus block `PH0` of the mate agrees modulo `K E_0` with
the
initial plus block `Fp0` of the source or with its initial minus block `Fm0` (the half-turn case).
`hswap_of_init` is the algebra from this agreement, from the reference `A = B_{s₀}^+ - c E_0`, and
from
the comparisons modulo `K E_0` of the mate head at `s₀` and of the source heads at the window `1`
with the
initial blocks.  Those comparisons hold only when the terminal window is included in the initial one
in
both readings, which fails for many sources, so the hypotheses `hHs`, `hP1`, `hM1` are not available
in
general; `ref_eq_of_firstRow` (`HeadsSwapRef`) obtains the same conclusion from the first-row form
of the
differences and the paired sums.  **Quarantined: `hswap_of_init` is not used by the assembly**; it
applies
only where the three comparisons hold.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- The initial plus block of the mate agrees with an initial block of the source modulo `K E_0`. -/
def InitBlockAgree (W : K⟦X⟧) (PH0 Fp0 Fm0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Prop :=
  (∃ c : K, PH0 = Fp0 + c • E0 w W) ∨ (∃ c : K, PH0 = Fm0 + c • E0 w W)

/-- **`hswap` from the initial blocks.** -/
theorem hswap_of_init (S : HeadSplit w W M) (s₀ : ℕ)
    (PH0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hA : ∃ c : K, S.A = S.Bp s₀ + c • E0 w W)
    (hHs : ∃ c : K, S.Bp s₀ = PH0 + c • E0 w W)
    (hinit : InitBlockAgree W PH0 (Fp 0) (Fm 0))
    (hP1 : ∃ c : K, Fp 1 = Fp 0 + c • E0 w W) (hM1 : ∃ c : K, Fm 1 = Fm 0 + c • E0 w W) :
    (∃ c : K, S.A = Fp 1 + c • E0 w W) ∨ (∃ c : K, S.A = Fm 1 + c • E0 w W) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hHs
  obtain ⟨p, hp⟩ := hP1
  obtain ⟨q, hq⟩ := hM1
  rcases hinit with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨a + b + c - p, by rw [ha, hb, hc, hp]; module⟩
  · exact Or.inr ⟨a + b + c - q, by rw [ha, hb, hc, hq]; module⟩

end SkewRestorationClock.Operators
