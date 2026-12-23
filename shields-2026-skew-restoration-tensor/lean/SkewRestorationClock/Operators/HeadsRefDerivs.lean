/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsRefDerivs.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.LowDerivative
import SkewRestorationClock.Operators.HeadsSelf
import SkewRestorationClock.Operators.HeadsReflect

/-!
# The low derivatives of the references

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`): "Subtract the paired reference self derivatives from the
actual ones".

`ref_derivatives`: let `P` be the plus block at a head whose differences from the initial blocks are
first-row only in both readings (`P - A⁺ = e ⊗ r₁`, and `Q - A⁻ = e ⊗ r₂` for the star dual
`Q = P^*`), both satisfying the self motion with the usual driver, and `ρ` satisfying the motion
`eq:rho-motion`.  For every `c`, the reference `A = P - c E_0` and its adjoint `B = A^*` have the
low
derivatives modulo `K E_0` required by `self_identity` (`hrefP`, `hrefM`), and `A - B` acts on `u`
as
`(A⁺ - A⁻) u` up to a constant (`hDu`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem vecMulVec_e0_mulVec (r x : Fin (w + 1) → K) :
    Matrix.vecMulVec (e0 w) r *ᵥ x = (r ⬝ᵥ x) • e0 w := by
  ext i
  simp [Matrix.vecMulVec_mulVec]
  exact mul_comm _ _

theorem ref_derivatives {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (D : Derivation ℤ K K) (u : K⟦X⟧)
    (Ap Am P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r₁ r₂ : Fin (w + 1) → K)
    (hdual : adj (gram w W) P = Q)
    (hPm : matD D P = mulMat w (act P u) * P - P * mulMat w (act P u) +
      P * mulMat w u * (1 - P))
    (hQm : matD D Q = mulMat w (act Q u) * Q - Q * mulMat w (act Q u) +
      Q * mulMat w u * (1 - Q))
    (hρ : ∀ j, D (rhoRow w W j) = (rhoRow w W ᵥ* mulMat w (u - act Ap u - act Am u)) j)
    (hP : P - Ap = Matrix.vecMulVec (e0 w) r₁) (hQ : Q - Am = Matrix.vecMulVec (e0 w) r₂)
    (c : K) :
    (∃ c' : K, matD D (P - c • E0 w W) =
      (P - c • E0 w W) * mulMat w u * (1 - (P - c • E0 w W)) +
        (mulMat w (act Ap u) * (P - c • E0 w W) - (P - c • E0 w W) * mulMat w (act Ap u)) +
        c' • E0 w W) ∧
    (∃ c' : K, matD D (adj (gram w W) (P - c • E0 w W)) =
      adj (gram w W) (P - c • E0 w W) * mulMat w u * (1 - adj (gram w W) (P - c • E0 w W)) +
        (mulMat w (act Am u) * adj (gram w W) (P - c • E0 w W) -
          adj (gram w W) (P - c • E0 w W) * mulMat w (act Am u)) + c' • E0 w W) ∧
    (∃ s : K, act ((P - c • E0 w W) - adj (gram w W) (P - c • E0 w W)) u =
      act Ap u - act Am u + s • (1 : K⟦X⟧)) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hQP : adj (gram w W) Q = P := by rw [← hdual, adj_adj hGu hsym]
  have hφ : (P - Ap) *ᵥ coeffVec w u = (r₁ ⬝ᵥ coeffVec w u) • e0 w := by
    rw [hP, vecMulVec_e0_mulVec]
  have hψ : (adj (gram w W) P - Am) *ᵥ coeffVec w u = (r₂ ⬝ᵥ coeffVec w u) • e0 w := by
    rw [hdual, hQ, vecMulVec_e0_mulVec]
  have hφ' : (Q - Am) *ᵥ coeffVec w u = (r₂ ⬝ᵥ coeffVec w u) • e0 w := by
    rw [hQ, vecMulVec_e0_mulVec]
  have hψ' : (adj (gram w W) Q - Ap) *ᵥ coeffVec w u = (r₁ ⬝ᵥ coeffVec w u) • e0 w := by
    rw [hQP, hP, vecMulVec_e0_mulVec]
  have hρ' : ∀ j, D (rhoRow w W j) =
      (rhoRow w W ᵥ* mulMat w (u - act Am u - act Ap u)) j := by
    intro j
    rw [hρ j, show u - act Am u - act Ap u = u - act Ap u - act Am u by abel]
  have h1 := low_derivative hW D P Ap Am u (-c) hPm hρ _ _ hφ hψ
  have h2 := low_derivative hW D Q Am Ap u (-c) hQm hρ' _ _ hφ' hψ'
  have eA : P + (-c) • E0 w W = P - c • E0 w W := by rw [neg_smul, sub_eq_add_neg]
  have eB : Q + (-c) • E0 w W = adj (gram w W) (P - c • E0 w W) := by
    rw [adj_sub, adj_smul, adj_E0 hW, hdual, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [eA] at h1; exact h1
  · rw [eB] at h2; exact h2
  · refine ⟨(r₁ ⬝ᵥ coeffVec w u) - (r₂ ⬝ᵥ coeffVec w u), ?_⟩
    have e1 : (P - c • E0 w W) - adj (gram w W) (P - c • E0 w W) = P - Q := by
      rw [adj_sub, adj_smul, adj_E0 hW, hdual]; abel
    have e2 : P - Q = (P - Ap) - (Q - Am) + (Ap - Am) := by abel
    rw [e1, e2, act_add, act_sub, act_eq_smul_one _ u _ hφ, act_eq_smul_one _ u _ hφ', act_sub]
    rw [sub_smul]
    abel

end SkewRestorationClock.Operators
