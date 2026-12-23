/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelfUnit.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSelfConst
import SkewRestorationClock.Operators.HeadsReflect

/-!
# The self identity for the constant driver

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self` at the unit driver `u = e`).

At an index whose two corners vanish the heads are `B_i^+ = A + X_i` and `B_i^- = B - X_i`.  If the
reference and both heads are idempotent modulo \(K E_0\) and `D = A - B` takes the constant series
to a
multiple of the constant series, adding the two idempotence identities gives
`D X_i + X_i D + 2 X_i^2 ≡ 0`, which is `eq:self` at the constant driver
(`selfExpr_one_of_idem`: `selfExpr S i 1 ∈ K E_0`).  Together with `selfAll_of_const` this gives the
identity for every driver once it holds for the drivers without constant term.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- The reflected idempotence: if `A^2 = A + c E_0` then `B^2 = B + c E_0` for `B = A^*`. -/
theorem B_sq_of_A_sq (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) {c : K}
    (h : S.A * S.A = S.A + c • E0 w W) : S.B * S.B = S.B + c • E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have h2 := congrArg (adj (gram w W)) h
  rw [adj_mul hGu, adj_add, adj_smul, adj_E0 hW] at h2
  exact h2

/-- **`eq:self` at the constant driver.**  If `A` and the two heads at `i` (with both corners zero)
are idempotent modulo \(K E_0\), and `A e`, `B e` are constant, then
`X_i U_1 + V_1 X_i + 2 X_i M_1 X_i ∈ K E_0`. -/
theorem selfExpr_one_of_idem (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (i : ℕ)
    (hP0 : S.lamP i = 0) (hM0 : S.lamM i = 0)
    (hA : ∃ c : K, S.A * S.A = S.A + c • E0 w W)
    (hP : ∃ c : K, S.Bp i * S.Bp i = S.Bp i + c • E0 w W)
    (hM : ∃ c : K, S.Bm i * S.Bm i = S.Bm i + c • E0 w W)
    (hAe : ∃ s : K, act S.A 1 = s • (1 : K⟦X⟧))
    (hBe : ∃ s : K, act S.B 1 = s • (1 : K⟦X⟧)) :
    ∃ c : K, selfExpr S i 1 = c • E0 w W := by
  obtain ⟨c0, h0⟩ := hA
  obtain ⟨c1, h1⟩ := hP
  obtain ⟨c2, h2⟩ := hM
  obtain ⟨s, hs⟩ := hAe
  obtain ⟨s', hs'⟩ := hBe
  have h0' := B_sq_of_A_sq hW S h0
  have hplus : S.Bp i = S.A + S.X i := by rw [S.plus, hP0]; simp
  have hminus : S.Bm i = S.B - S.X i := by
    rw [S.minus, hM0]; simp [HeadSplit.B]
  rw [hplus] at h1
  rw [hminus] at h2
  simp only [Matrix.add_mul, Matrix.mul_add, h0] at h1
  simp only [Matrix.sub_mul, Matrix.mul_sub, h0'] at h2
  have hD : act S.D 1 = (s - s') • (1 : K⟦X⟧) := by
    rw [HeadSplit.D, act_sub, hs, hs', sub_smul]
  refine ⟨c1 - c0 + (c2 - c0), ?_⟩
  unfold selfExpr HeadSplit.U HeadSplit.V
  rw [hD, mulMat_smul, mulMat_one]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, HeadSplit.D]
  linear_combination (norm := module) h1 + h2

end SkewRestorationClock.Operators
