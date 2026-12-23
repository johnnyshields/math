/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPairFirstRow.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairSum
import SkewRestorationClock.Operators.HeadsOfHeads

/-!
# The paired sums at the internal indices differ from `A + A^*` by a multiple of `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): "Any included head whose reflection is included differs from its
reference by a multiple of `E_0`, by the two axes.  The paired sum at every internal index
similarly differs from `A + B` by a multiple of `E_0`: compare its positive rows with the initial
sum and apply the same comparison at the reflected index."

`pair_first_row`: the principal blocks `B_i^±` have the star duality `B_{M-i}^+ = (B_i^-)^*`; at
every internal index the paired sum differs from the initial paired sum `A^+ + A^-` in the first
row only (`hrow`); at one internal index `s₀` the plus block differs from `A^+` in the first row
only
(`hC`) and the minus block at `M - s₀` differs from `A^-` in the first row only (`hD`).  Then, for
the reference `A = B_{s₀}^+ - c E_0`, the paired sum at every internal index is `A + A^* + μ E_0`
(`hpair` of `HeadSplit.ofHeads`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem pair_first_row {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (M : ℕ)
    (Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hrow : ∀ i, 1 ≤ i → i < M →
      ∃ r : Fin (w + 1) → K, Bp i + Bm i = Ap + Am + Matrix.vecMulVec (e0 w) r)
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M) (c : K) {r₁ r₂ : Fin (w + 1) → K}
    (hC : Bp s₀ - Ap = Matrix.vecMulVec (e0 w) r₁)
    (hD : Bm (M - s₀) - Am = Matrix.vecMulVec (e0 w) r₂) :
    ∀ i, 1 ≤ i → i < M → ∃ μ : K, Bp i + Bm i =
      (Bp s₀ - c • E0 w W) + adj (gram w W) (Bp s₀ - c • E0 w W) + μ • E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hdualP : ∀ i, 1 ≤ i → i < M → adj (gram w W) (Bp i) = Bm (M - i) := by
    intro i hi1 hi
    have := hstar (M - i) (by omega) (by omega)
    rw [show M - (M - i) = i by omega] at this
    rw [this, adj_adj hGu hsym]
  have hadjC := hdualP s₀ hs1 hs2
  have hadjA : adj (gram w W) (Bp s₀ - c • E0 w W) = Bm (M - s₀) - c • E0 w W := by
    rw [adj_sub, adj_smul, adj_E0 hW, hadjC]
  have hBp : Bp s₀ = Ap + Matrix.vecMulVec (e0 w) r₁ := by rw [← hC]; abel
  have hBm : Bm (M - s₀) = Am + Matrix.vecMulVec (e0 w) r₂ := by rw [← hD]; abel
  have key : ∀ j, 1 ≤ j → j < M → ∃ ψ : Fin (w + 1) → K, Bp j + Bm j =
      (Bp s₀ - c • E0 w W) + adj (gram w W) (Bp s₀ - c • E0 w W) +
        Matrix.vecMulVec (e0 w) ψ := by
    intro j hj1 hj2
    obtain ⟨r, hr⟩ := hrow j hj1 hj2
    refine ⟨fun b => r b - r₁ b - r₂ b + 2 * c * rhoRow w W b, ?_⟩
    rw [hr, hadjA, hBp, hBm]
    ext a b
    simp [Matrix.vecMulVec_apply, E0]
    ring
  intro i hi1 hi2
  obtain ⟨φ, hφ⟩ := key i hi1 hi2
  obtain ⟨ψ, hψ⟩ := key (M - i) (by omega) (by omega)
  have hdual : Bp (M - i) + Bm (M - i) = adj (gram w W) (Bp i + Bm i) := by
    have h1 := hstar i hi1 hi2
    have h2 := hdualP i hi1 hi2
    rw [adj_add, h1, ← h2]
    abel
  exact pairSum_E0 hW _ _ _ φ ψ hφ hψ hdual

end SkewRestorationClock.Operators
