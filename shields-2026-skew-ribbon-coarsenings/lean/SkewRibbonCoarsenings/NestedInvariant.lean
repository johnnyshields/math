/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.NestedIdentity

/-!
# The deletion invariant of the nested identity

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, section `sec:detector`
(`eq:deletion-invariant` in the proof of `thm:nested`).

`deletion_invariant` is the displayed identity `eq:deletion-invariant` for every
`0 ≤ i ≤ L - 1`, in the chain-sum form `JJ` over the positions `Jset L i` (the labels
`(y_{i-1}, …, y_0, r, s, z)`) with shift `y_i`.  The case `i = L - 1` is `delta_K_eq` followed by
the first contraction; the case `i = 0` is `deletion_invariant_zero`, which with `bottom` recovers
`delta_K_formula`.  The contraction `eq:deletion-rule` of `cor:deletion` is `JJ_contract`
(`NestedJ`).  The signs and `Δ` agree with the paper:
`ΔK = K_b - K_c` and `Δ = b(a + t) - b(t)`.
Sorry-free.
-/

namespace SkewRibbonCoarsenings

open Finset Nested

variable {n : ℕ} {S S' : Finset ℕ} {d e L : ℕ} {p : ℕ → ℕ} {a r s z : ℕ} {y : ℕ → ℕ}

namespace NestedData

variable (D : NestedData n S S' d e L p a r s z y) (h : NormalizedSetting n S S' d e)
include D h

/-- `eq:deletion-invariant`: for `0 ≤ i ≤ L - 1`,
`ΔK = v(a) Δ (∏_{k=i}^{L-2} θ_k) 𝓙_{y_i}(y_{i-1}, …, y_0, r, s, z)`, where the empty product
(`i = L - 1`) is one. -/
theorem deletion_invariant [NeZero n] {i : ℕ} (hi : i ≤ L - 1) :
    (K S (detList L a r s z y) : ℤ) - (K S' (detList L a r s z y) : ℤ) =
      vFun n S S' (a : ZMod n) * deltaFun n S a (y (L - 1)) *
        (∏ k ∈ Finset.Ico i (L - 1), thetaFun n S p y k) *
        JJ n S (detList L a r s z y) (y i) (Jset L i) := by
  have hL := D.L_pos
  obtain ⟨m, hm⟩ : ∃ m, L - 1 - i = m := ⟨_, rfl⟩
  induction m generalizing i with
  | zero =>
    have hiL : i = L - 1 := by omega
    subst hiL
    have hlabL : Nested.lab L a y L = a := by simp [Nested.lab]
    have hs := D.step h hL le_rfl
    rw [hlabL] at hs
    rw [D.delta_K_eq h, hs]
    have h1 : stepFactor n S L a y L = deltaFun n S a (y (L - 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      unfold stepFactor deltaFun
      simp only [Nat.add_sub_cancel, Nested.lab, lt_irrefl, ite_false, lt_add_one, ite_true]
    have hlab : Nested.lab L a y (L - 1) = y (L - 1) := by
      simp [Nested.lab, show L - 1 < L by omega]
    rw [h1, hlab]
    simp [mul_assoc]
  | succ m ih =>
    have hi1 : 1 ≤ i + 1 := by omega
    have hiL : i + 1 ≤ L - 1 := by omega
    have e1 := ih (i := i + 1) hiL (by omega)
    have hs := D.step h (i := i + 1) hi1 (by omega)
    have hl1 : Nested.lab L a y (i + 1) = y (i + 1) := by
      simp [Nested.lab, show i + 1 < L by omega]
    have hl0 : Nested.lab L a y (i + 1 - 1) = y i := by
      simp [Nested.lab, show i < L by omega]
    rw [hl1, hl0, Nat.add_sub_cancel, D.stepFactor_eq_theta h hi1 (by omega),
      Nat.add_sub_cancel] at hs
    rw [e1, hs, Finset.prod_eq_prod_Ico_succ_bot (show i < L - 1 by omega)]
    ring

/-- `eq:deletion-invariant` at `i = 0`: the remaining list is `(r, s, z)` and
`ΔK = v(a) Δ (∏_{k=0}^{L-2} θ_k) 𝓙_{y_0}(r, s, z)`. -/
theorem deletion_invariant_zero [NeZero n] :
    (K S (detList L a r s z y) : ℤ) - (K S' (detList L a r s z y) : ℤ) =
      vFun n S S' (a : ZMod n) * deltaFun n S a (y (L - 1)) *
        (∏ k ∈ Finset.range (L - 1), thetaFun n S p y k) *
        JJ n S (detList L a r s z y) (y 0) (Jset L 0) := by
  have := D.deletion_invariant h (i := 0) (Nat.zero_le _)
  rwa [Finset.range_eq_Ico]

end NestedData

end SkewRibbonCoarsenings
