/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelfConst.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSplitInternal
import SkewRestorationClock.Operators.EnterPaired

/-!
# The self identity for every driver, from the drivers without constant term

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`): "`X_i U_u + V_u X_i + 2 X_i T X_i ≡ 0`" for the drivers
`u`.

The expression `selfExpr S i x = X_i U_x + V_x X_i + 2 X_i M_x X_i` is additive and homogeneous in
the
driver `x` (`selfExpr_add`, `selfExpr_smul`).  A variation `IsVariation D m H f` exists only for
`f(0) = 0`, so the low derivatives and `self_identity` apply to the drivers without constant term.
`selfAll_of_const`: the identity for every driver follows from it for the drivers with `x(0) = 0`
and
for the constant driver `x = 1` (`selfExpr S i 1 ∈ K E_0`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- `X_i U_x + V_x X_i + 2 X_i M_x X_i`. -/
noncomputable def selfExpr (S : HeadSplit w W M) (i : ℕ) (x : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  S.X i * S.U x + S.V x * S.X i + (2 : K) • (S.X i * mulMat w x * S.X i)

theorem selfExpr_add (S : HeadSplit w W M) (i : ℕ) (x y : K⟦X⟧) :
    selfExpr S i (x + y) = selfExpr S i x + selfExpr S i y := by
  unfold selfExpr HeadSplit.U HeadSplit.V
  rw [act_add_right, mulMat_add, mulMat_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub]
  abel

theorem selfExpr_smul (S : HeadSplit w W M) (i : ℕ) (a : K) (x : K⟦X⟧) :
    selfExpr S i (a • x) = a • selfExpr S i x := by
  unfold selfExpr HeadSplit.U HeadSplit.V
  rw [act_smul_right, mulMat_smul, mulMat_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul, smul_add,
    smul_sub, smul_comm a (2 : K)]

/-- **The self identity for every driver** from the drivers without constant term and the constant
driver. -/
theorem selfAll_of_const (S : HeadSplit w W M) (i : ℕ)
    (h0 : ∀ x : K⟦X⟧, constantCoeff x = 0 → ∃ c : K, selfExpr S i x = c • E0 w W)
    (h1 : ∃ c : K, selfExpr S i 1 = c • E0 w W) :
    ∀ x : K⟦X⟧, ∃ c : K, selfExpr S i x = c • E0 w W := by
  intro x
  obtain ⟨c1, hc1⟩ := h1
  have hx : constantCoeff (x - constantCoeff x • (1 : K⟦X⟧)) = 0 := by simp
  obtain ⟨c2, hc2⟩ := h0 _ hx
  refine ⟨constantCoeff x * c1 + c2, ?_⟩
  have : x = constantCoeff x • (1 : K⟦X⟧) + (x - constantCoeff x • (1 : K⟦X⟧)) := by abel
  rw [this, selfExpr_add, selfExpr_smul, hc1, hc2, smul_smul, add_smul]
  congr 3 <;> simp

/-- **A nonzero source corner at one internal index gives a nonzero mate corner at every internal
index** when the source corners are stationary and the corners of source and mate form the same
unordered pair at each index (`source_mate_corner_data`). -/
theorem mate_corner_nonzero {a b c d a' b' c' d' : K}
    (h1 : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) (h2 : (a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c'))
    (hs : a = a' ∧ b = b') (hnz : c' ≠ 0 ∨ d' ≠ 0) : c ≠ 0 ∨ d ≠ 0 := by
  obtain ⟨hs1, hs2⟩ := hs
  subst hs1 hs2
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> subst_vars <;> tauto

/-- **`hselfAll` in the spanning branch.**  If the deviation at the index `1` vanishes (which holds
when one of its two corners is nonzero, `xzero_chartfree`, and by `mate_corner_nonzero` a spanning
head at one internal index forces this at index `1`), the self identity holds for every driver
trivially: the doubly nonspanning index `1` with a spanning head elsewhere does not occur, so the
constant driver is not needed. -/
theorem selfAll_of_X_zero (S : HeadSplit w W M) (hX : S.X 1 = 0) :
    ∀ x : K⟦X⟧, ∃ c : K, S.X 1 * S.U x + S.V x * S.X 1 +
      (2 : K) • (S.X 1 * mulMat w x * S.X 1) = c • E0 w W := fun x =>
  ⟨0, by simp [hX]⟩

end SkewRestorationClock.Operators
