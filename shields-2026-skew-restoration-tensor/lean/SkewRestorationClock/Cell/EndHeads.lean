/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/EndHeads.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.Form

/-!
# The end heads of the mate in the two readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): "Write `A_σ, T_σ` for the initial and terminal proper head projections of the mate.
[...] Write `Δ_σ = A_σ - T_σ`. [...] Apply the paired end equalities to obtain
`π(Δ_+ + Δ_-)|_{R_0} = 0`.  Since `Δ_+^* = -Δ_-`, the form `ρ(x Δ_+ y)` is symmetric on `R_0^2`."

`EndHeads` records the operators on `R` (the head blocks of the mate in the readings `σ = ±1`),
the reflection `T^σ = (A^{-σ})^*` and the paired end equality.  `lem_two_starts_of_quad` is
`lem:two-starts` from the dichotomy `z' ρ(u Δ_+ u) = 0` of its second-derivative calculation.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- The end heads of the mate on `R = 𝕂[z]/z^(w+1)` in the readings `σ = ±1`: the initial block
`A_σ` and the terminal block `T_σ`, with `T^σ = (A^{-σ})^*` (reflection) and
`π(Δ_+ + Δ_-)|_{R_0} = 0` (the paired end equalities), `Δ_σ = A_σ - T_σ`. -/
structure EndHeads (K : Type*) [Field K] (w : ℕ) (W : K⟦X⟧) where
  /-- The initial head projection `A_σ`. -/
  A : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- The terminal head projection `T_σ`. -/
  T : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K
  /-- `T^σ = (A^{-σ})^*`. -/
  turn : ∀ σ, T σ = adj (gram w W) (A (-σ))
  /-- `π(Δ_+ + Δ_-)|_{R_0} = 0`. -/
  paired : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
    InKe w ((A 1 - T 1 + (A (-1) - T (-1))) *ᵥ x)

namespace EndHeads

variable {W : K⟦X⟧} (E : EndHeads K w W)

/-- `Δ_σ = A_σ - T_σ`. -/
def Δ (σ : ℤˣ) : Matrix (Fin (w + 1)) (Fin (w + 1)) K := E.A σ - E.T σ

/-- `Δ_+^* = -Δ_-`. -/
theorem adj_Δ (hW : constantCoeff W ≠ 0) : adj (gram w W) (E.Δ 1) = -E.Δ (-1) := by
  have hG := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) (K := K) W
  have h1 : E.T 1 = adj (gram w W) (E.A (-1)) := E.turn 1
  have h2 : E.T (-1) = adj (gram w W) (E.A 1) := by
    have := E.turn (-1)
    rwa [neg_neg] at this
  unfold Δ
  rw [adj_sub, h1, adj_adj hG hs, ← h2]
  abel

end EndHeads

/-- **`lem:two-starts`**, from the dichotomy of its second-derivative calculation: if for every
`u ∈ R_0` either `π Δ_+ u = 0` or `ρ(u Δ_+ u) = 0`, then `π Δ_+|_{R_0} = 0`. -/
theorem lem_two_starts_of_quad [CharZero K] {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads K w W)
    (hquad : ∀ u, rhoRow w W ⬝ᵥ u = 0 → bilG W u (E.Δ 1 *ᵥ u) ≠ 0 → InKe w (E.Δ 1 *ᵥ u)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) :=
  two_starts_core hW (E.Δ 1) (E.Δ (-1)) (E.adj_Δ hW) E.paired hquad

end SkewRestorationClock.Cell
