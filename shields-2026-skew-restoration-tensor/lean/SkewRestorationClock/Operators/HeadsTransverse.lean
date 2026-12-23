/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsTransverse.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsSelf

/-!
# The transverse identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): for `u ∈ R_0`, `j, d ≥ 1`, `k = j + d`, `y = X_d u`,

`X_k U_u + V_u X_j + 2 X_k T X_j + [D, M_y] + 2 X_k M_y - 2 M_y X_j`
`  + δ_k e (ρ T X_j + y^♭) + δ_j (X_k u - y) ρ ≡ 0`  modulo `K E_0`,

where `e (ρ T X_j + y^♭) = E_0 (T X_j + M_y)` and `(X_k u - y) ρ = (X_k T - M_y) E_0`.

Readings.  The edge block of `eq:edge` from head `j` to head `k = j + d` is
`B_k T (1 - B_j) + Z B_j - B_k Z` with `Z = M_{B_d u}` (full heads).  The references of the plus
direction are `L_i^+ = A + λ_i^+ E_0` with `Z = M_{A u}`, and of the minus direction
`L_i^- = B + λ_i^- E_0` with `Z = M_{B u}` (`E_0 u = 0` for `u ∈ R_0`).  The hypothesis `hPair`
is that the paired actual edge equals the paired reference edge modulo `K E_0`: the paired value is
common to the boards and the reference pair depends only on the sums of the references and of the
corners.  The conclusion is the expansion of the actual minus the reference edge by
`eq:head-split`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- The edge block `B_k T (1 - B_j) + Z B_j - B_k Z`. -/
def edgeBlock (Bk Bj Z T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Bk * T * (1 - Bj) + Z * Bj - Bk * Z

theorem act_E0_smul_zero {W : K⟦X⟧} (c : K) (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    act (c • E0 w W) u = 0 := by
  have h : (c • E0 w W) *ᵥ coeffVec w u = 0 := by
    rw [Matrix.smul_mulVec, E0_mulVec, rhoLin_apply, hu]; simp
  ext n
  unfold act
  by_cases hn : n < w + 1
  · rw [coeff_ofVec_of_lt _ hn, h]; simp
  · rw [coeff_ofVec_of_not_lt _ hn]; simp

/-- **`eq:transverse`**. -/
theorem transverse_identity {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (hPair : ∃ c : K,
      edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) + c • E0 w W) :
    ∃ c : K, S.X k * S.U u + S.V u * S.X j + (2 : K) • (S.X k * mulMat w u * S.X j) +
      (S.D * mulMat w (act (S.X d) u) - mulMat w (act (S.X d) u) * S.D) +
      (2 : K) • (S.X k * mulMat w (act (S.X d) u)) - (2 : K) • (mulMat w (act (S.X d) u) * S.X j) +
      S.delta k • (E0 w W * (mulMat w u * S.X j + mulMat w (act (S.X d) u))) +
      S.delta j • ((S.X k * mulMat w u - mulMat w (act (S.X d) u)) * E0 w W) = c • E0 w W := by
  obtain ⟨c, hc⟩ := hPair
  have hZp : act (S.Bp d) u = act S.A u + act (S.X d) u := by
    rw [S.plus, act_add, act_add, act_E0_smul_zero _ u hu, add_zero]
  have hZm : act (S.Bm d) u = act S.B u - act (S.X d) u := by
    rw [S.minus, act_sub, act_add, act_E0_smul_zero _ u hu, add_zero]
    rfl
  rw [hZp, hZm, mulMat_add, mulMat_sub] at hc
  unfold edgeBlock at hc
  rw [S.plus k, S.plus j, S.minus k, S.minus j] at hc
  refine ⟨-c, ?_⟩
  simp only [HeadSplit.U, HeadSplit.V, HeadSplit.D, HeadSplit.delta, HeadSplit.B] at hc ⊢
  simp only [act_sub, mulMat_sub] at hc ⊢
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    mul_one, smul_add, smul_sub, sub_smul, neg_smul] at hc ⊢
  linear_combination (norm := module) (-1 : K) • hc

end SkewRestorationClock.Operators
