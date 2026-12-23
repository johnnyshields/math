/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSpanning.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.HeadsTrace
import SkewRestorationClock.Operators.Energy
import SkewRestorationClock.Operators.FormallyReal

/-!
# The telescoped energy of `prop:spanning`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`): "Sum from 0 to `M`; the linear terms telescope. ... The matrices
`T ΔX` are lower triangular with the disputed diagonal unchanged.  Their total quadratic trace is a
sum of squares with two zero end values.  Hence the diagonal is zero throughout."

Over a formally real field, if the edge energies satisfy `ℬ(ΔX_j, ΔX_j) = Λ(ΔX_j)` for an additive
functional `Λ`, `X_0 = X_M = 0`, and every `T ΔX_j` is lower triangular, then every diagonal entry
of every `T ΔX_j` vanishes (`spanning_diagonal_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] [IsFormallyReal K] {w : ℕ}

omit [IsFormallyReal K] in
/-- `ℬ(Δ, Δ) = tr((T Δ)²)`. -/
theorem bilinB_self_eq_trace (u : K⟦X⟧) (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    bilinB u Δ Δ = ((mulMat w u * Δ) * (mulMat w u * Δ)).trace := by
  unfold bilinB
  simp only [Matrix.mul_assoc]

/-- **Telescoped energy.** -/
theorem spanning_diagonal_zero (u : K⟦X⟧) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (M : ℕ)
    (Λ : Matrix (Fin (w + 1)) (Fin (w + 1)) K →+ K) (h0 : X 0 = 0) (hM : X M = 0)
    (hedge : ∀ j < M, bilinB u (X (j + 1) - X j) (X (j + 1) - X j) = Λ (X (j + 1) - X j))
    (htri : ∀ j < M, ∀ a b : Fin (w + 1), a < b → (mulMat w u * (X (j + 1) - X j)) a b = 0) :
    ∀ j < M, ∀ i, (mulMat w u * (X (j + 1) - X j)) i i = 0 := by
  have hsum : ∑ j ∈ Finset.range M, bilinB u (X (j + 1) - X j) (X (j + 1) - X j) = 0 := by
    rw [Finset.sum_congr rfl fun j hj => hedge j (Finset.mem_range.mp hj)]
    simp only [map_sub]
    rw [Finset.sum_range_sub (fun j => Λ (X j)), hM, h0]
    simp
  have hsq : ∑ jp ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin (w + 1))),
      (mulMat w u * (X (jp.1 + 1) - X jp.1)) jp.2 jp.2 *
        (mulMat w u * (X (jp.1 + 1) - X jp.1)) jp.2 jp.2 = 0 := by
    rw [Finset.sum_product, ← hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [bilinB_self_eq_trace, trace_sq_lowerTriangular _ (htri j (Finset.mem_range.mp hj))]
  intro j hj i
  exact eq_zero_of_sum_mul_self_eq_zero _ _ hsq (j, i) (by simp [hj])

end SkewRestorationClock.Operators
