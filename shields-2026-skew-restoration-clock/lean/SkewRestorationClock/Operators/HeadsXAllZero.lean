/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsSplitCorners

/-!
# Every internal deviation vanishes when one internal head spans

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): "`X_i = 0` when either corner is nonzero"; "Partial fractions in
`h_w`
determine the two corners at each index as an unordered pair".

`X_all_zero`: let the corners `[B_i^±]_{0,w}` at every internal index be the pair `(c^+, c^-)` in
some
order (the corners of the stationary source heads, `source_mate_corner_data`), with `c^+` or `c^-`
nonzero (a spanning head at one internal index), and let the reference have zero corner.  Then
`λ_i^+` or `λ_i^-` is nonzero at every internal index, so `X_i = 0` there (`hXc`, which is
`xzero_chartfree`), and with `X_0 = X_M = 0` every deviation of the split vanishes.
`diag_zero_of_X_zero`: the conclusion of `prop_spanning_assembled` is then immediate.

**Quarantined: not used by the assembly.**  The hypothesis `hpair` (the same unordered pair of
corners at
every internal index) holds only when the source heads are stationary, which fails when the slot
bits at
the internal windows vary; the proof of `X_i = 0` used elsewhere is `xzero_chartfree` at each index.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

theorem X_all_zero (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (hA0 : corner S.A = 0)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0) (cp cm : K) (hne : cp ≠ 0 ∨ cm ≠ 0)
    (hpair : ∀ i, 1 ≤ i → i < M → (corner (S.Bp i) = cp ∧ corner (S.Bm i) = cm) ∨
      (corner (S.Bp i) = cm ∧ corner (S.Bm i) = cp))
    (h0 : S.X 0 = 0) (hM : S.X M = 0) : ∀ i, i ≤ M → S.X i = 0 := by
  have cB : corner S.B = 0 := by
    have : corner S.B = corner S.A := by unfold HeadSplit.B; exact corner_adj hW S.A
    rw [this, hA0]
  intro i hi
  by_cases h1 : i = 0
  · subst h1; exact h0
  by_cases h2 : i = M
  · subst h2; exact hM
  apply hXc
  have hP := lamP_mul S i
  have hQ := lamM_mul S i
  rw [corner_sub, hA0, sub_zero] at hP
  rw [corner_sub, cB, sub_zero] at hQ
  have hint : 1 ≤ i ∧ i < M := ⟨by omega, by omega⟩
  rcases hpair i hint.1 hint.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases hne with h | h
    · left; intro hz; rw [hz, zero_mul] at hP; exact h (by rw [← e1]; exact hP.symm)
    · right; intro hz; rw [hz, zero_mul] at hQ; exact h (by rw [← e2]; exact hQ.symm)
  · rcases hne with h | h
    · right; intro hz; rw [hz, zero_mul] at hQ; exact h (by rw [← e2]; exact hQ.symm)
    · left; intro hz; rw [hz, zero_mul] at hP; exact h (by rw [← e1]; exact hP.symm)

theorem diag_zero_of_X_zero (S : HeadSplit w W M) (hX : ∀ i, i ≤ M → S.X i = 0) (u : K⟦X⟧) :
    ∀ j < M, ∀ i, (mulMat w u * (S.X (j + 1) - S.X j)) i i = 0 := by
  intro j hj i
  rw [hX (j + 1) (by omega), hX j (by omega)]
  simp

end SkewRestorationClock.Operators
