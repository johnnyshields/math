/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSwapRef.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairSum

/-!
# Two references that differ in the first row and have the same paired sum agree modulo `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "Any included head whose reflection is included differs from its
reference by a multiple of `E_0`, by the two axes."

Let `A`, `A'` be matrices on `R` whose difference `A - A'` has zeros below the first row, and whose
paired sums `A + A^*`, `A' + A'^*` differ in the first row only.  The difference of the paired sums
is
self-adjoint, so it is a multiple of `E_0` (`firstRow_adj_E0`).  Then `Δ + Δ^* ∈ K E_0` for
`Δ = A - A'`, so the adjoint of the first-row matrix `Δ` is again a first-row matrix, and `Δ ∈ K
E_0`
by the same axes (`ref_eq_of_firstRow`).  This gives `A = A' + c E_0` from the equal initial blocks
and
the equal initial paired sums of two boards, without a comparison of the head with the initial block
modulo `K E_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **The reference of a head is determined modulo `K E_0` by its first row and its paired sum.** -/
theorem ref_eq_of_firstRow {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A A' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (δ ψ : Fin (w + 1) → K)
    (hDif : A - A' = Matrix.vecMulVec (e0 w) δ)
    (hSum : (A + adj (gram w W) A) - (A' + adj (gram w W) A') = Matrix.vecMulVec (e0 w) ψ) :
    ∃ c : K, A = A' + c • E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  -- the difference of the paired sums is self-adjoint, hence a multiple of E_0
  have hself : adj (gram w W) (Matrix.vecMulVec (e0 w) ψ) = Matrix.vecMulVec (e0 w) ψ := by
    rw [← hSum, adj_sub, adj_add, adj_add, adj_adj hGu hsym, adj_adj hGu hsym]
    abel
  obtain ⟨c, hc⟩ := firstRow_adj_E0 hW ψ ψ hself
  -- Δ + Δ^* = c E_0
  have hsum : Matrix.vecMulVec (e0 w) δ + adj (gram w W) (Matrix.vecMulVec (e0 w) δ) =
      c • E0 w W := by
    rw [← hDif, adj_sub, ← hc, ← hSum]
    abel
  have hE : E0 w W = Matrix.vecMulVec (e0 w) (rhoRow w W) := rfl
  have hadj : adj (gram w W) (Matrix.vecMulVec (e0 w) δ) =
      Matrix.vecMulVec (e0 w) (c • rhoRow w W - δ) := by
    have h1 : adj (gram w W) (Matrix.vecMulVec (e0 w) δ) =
        c • E0 w W - Matrix.vecMulVec (e0 w) δ := by rw [← hsum]; abel
    rw [h1, hE]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_sub]
    ring
  obtain ⟨c', hc'⟩ := firstRow_adj_E0 hW δ _ hadj
  exact ⟨c', by rw [← hc', ← hDif]; abel⟩

end SkewRestorationClock.Operators
