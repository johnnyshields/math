/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsNeighbors.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.CompletionRows
import SkewRestorationClock.Operators.HeadsTrace

/-!
# `π X_k u = 0` from `π X_k U_u = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "completion gives `π X_k U_u = 0` everywhere.  Hence `π X_k u = 0`
and `b_k = 0`."

With `U_u = M_u D + M_{Du}` alone the step does not follow from the displayed formula: it needs the
centralizer statement `hcent`, that a multiplication `M_f` commuting with `D` has `f` a constant
multiple of `1`.  Under `hcent`: each row `n = G f` of `X_k` (rows other than the first, which `π`
removes) has `[M_f, D] = 0` by completion (`row_commutator_eq_zero`), so `f = c e`, `n = c ρ`, and
`(X_k u)_i = c ρ(u) = 0` for `u ∈ R_0`; then `b_k = ρ(u X_k u) = 0` (`neighbors_step`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

theorem neighbors_step {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (Xk : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hcent : ∀ f : Fin (w + 1) → K,
      mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) = 0 → ∃ c : K, f = c • e0 w)
    (h : ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      ∀ i : Fin (w + 1), i ≠ 0 → (Xk *ᵥ (S.U u *ᵥ coeffVec w x)) i = 0)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    (∀ i : Fin (w + 1), i ≠ 0 → (Xk *ᵥ coeffVec w u) i = 0) ∧
      rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (Xk *ᵥ coeffVec w u)) = 0 := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  have hrow : ∀ i : Fin (w + 1), i ≠ 0 → (Xk *ᵥ coeffVec w u) i = 0 := by
    intro i hi
    set n : Fin (w + 1) → K := fun j => Xk i j with hn
    set f : Fin (w + 1) → K := (gram w W)⁻¹ *ᵥ n with hf
    have hnf : gram w W *ᵥ f = n := by
      rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
    have hE := row_commutator_eq_zero hW S f (fun u' x' hu' hx' => by
      rw [hnf]
      have := h u' x' hu' hx' i hi
      simpa [Matrix.mulVec, hn] using this)
    obtain ⟨c, hc⟩ := hcent f hE
    have : n = c • rhoRow w W := by
      rw [← hnf, hc, Matrix.mulVec_smul, gram_mulVec_e0]
    have h2 : (Xk *ᵥ coeffVec w u) i = n ⬝ᵥ coeffVec w u := by simp [Matrix.mulVec, hn]
    rw [h2, this, smul_dotProduct, hu, smul_zero]
  refine ⟨hrow, ?_⟩
  have hv : Xk *ᵥ coeffVec w u = (Xk *ᵥ coeffVec w u) 0 • e0 w := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · simp [hrow i hi, e0, Pi.single_apply, hi]
  rw [hv, Matrix.mulVec_smul, mulMat_mulVec_e0, dotProduct_smul, hu, smul_zero]

end SkewRestorationClock.Operators
