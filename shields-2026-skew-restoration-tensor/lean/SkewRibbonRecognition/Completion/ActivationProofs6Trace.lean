-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs6Trace.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs6Trace.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs6Trace.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs6Main

/-!
# The compound identity of a mixed source: the raised traces

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`),
"the directional adjugate identity converts the last contraction exactly to the displayed compound
formula".  For a one-port bordered matrix `M` with core `N` (the source minor `K_t`) and raised
matrix `K`, with `K_N` the core part of `K`,
`(adj M · K · adj M)_{t,S} = det N · tr(adj M · K) - det M · tr(adj N · K_N)`
(`mx_Gamma_eq_traces`), and with `mixed_core` this is the compound identity of the paper
(`mixed_compound_alg`): `(det N · T(M) - det M · T(N)) · det G' = - det G_t · det H · det Z`.

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

section Port

variable {J F : Type*} [Field F] [Fintype J] [DecidableEq J]

/-- **The directional adjugate identity at the port of a bordered matrix.** -/
theorem portBordered_Gamma (N : Matrix J J F) (q p : J → F) (hS : F) (hD : N.det ≠ 0)
    (K : Matrix (J ⊕ Unit) (J ⊕ Unit) F) :
    (adjugate (portBordered N q p hS) * K * adjugate (portBordered N q p hS))
        (Sum.inr ()) (Sum.inr ()) =
      N.det * trace (adjugate (portBordered N q p hS) * K) -
        (portBordered N q p hS).det *
          trace (adjugate N * Matrix.of fun x y => K (Sum.inl x) (Sum.inl y)) := by
  have hadj := adjugate_portBordered N q p hS hD
  have hdet := det_portBordered N q p hS hD
  set M := portBordered N q p hS with hM
  set D := N.det with hDdef
  set u := N⁻¹ *ᵥ q with hu
  set v := p ᵥ* N⁻¹ with hv
  set σ := portSigma N q p hS with hσ
  have hNa : adjugate N = D • N⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hD, one_smul]
  have ecc : ∀ i j, adjugate M (Sum.inl i) (Sum.inl j) = D * σ * N⁻¹ i j + D * (u i * v j) := by
    intro i j
    rw [hadj]
    simp [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply]
  have ecp : ∀ i, adjugate M (Sum.inl i) (Sum.inr ()) = - (D * u i) := by
    intro i; rw [hadj]; simp [fromBlocks_apply₁₂]
  have epc : ∀ j, adjugate M (Sum.inr ()) (Sum.inl j) = - (D * v j) := by
    intro j; rw [hadj]; simp [fromBlocks_apply₂₁]
  have epp : adjugate M (Sum.inr ()) (Sum.inr ()) = D := by
    rw [hadj]; simp [fromBlocks_apply₂₂]
  set S1 := ∑ i, ∑ j, N⁻¹ i j * K (Sum.inl j) (Sum.inl i) with hS1
  set S2 := ∑ i, ∑ j, u i * v j * K (Sum.inl j) (Sum.inl i) with hS2
  set S3 := ∑ i, u i * K (Sum.inr ()) (Sum.inl i) with hS3
  set S4 := ∑ j, v j * K (Sum.inl j) (Sum.inr ()) with hS4
  set Kpp := K (Sum.inr ()) (Sum.inr ()) with hKpp
  have hTM : trace (adjugate M * K) = D * σ * S1 + D * S2 - D * S3 - D * S4 + D * Kpp := by
    simp only [trace, diag, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, ecc, ecp, epc, epp]
    simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum, hS1, hS2, hS3, hS4, hKpp]
    simp only [mul_assoc, ← Finset.mul_sum, mul_left_comm D]
    ring
  have hTN : trace (adjugate N * Matrix.of fun x y => K (Sum.inl x) (Sum.inl y)) = D * S1 := by
    simp only [trace, diag, Matrix.mul_apply, hNa, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      hS1, Finset.mul_sum, mul_assoc]
  have hG : (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ()) =
      D * D * S2 - D * D * S3 - D * D * S4 + D * D * Kpp := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, ecc, ecp, epc, epp]
    have e1 : ∀ x, (∑ x1, -(D * v x1) * K (Sum.inl x1) (Sum.inl x) +
          D * K (Sum.inr ()) (Sum.inl x)) * -(D * u x) =
        D * D * (∑ x1, u x * v x1 * K (Sum.inl x1) (Sum.inl x)) -
          D * D * (u x * K (Sum.inr ()) (Sum.inl x)) := by
      intro x
      have h1 : ∑ x1, -(D * v x1) * K (Sum.inl x1) (Sum.inl x) * -(D * u x) =
          D * D * ∑ x1, u x * v x1 * K (Sum.inl x1) (Sum.inl x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x1 _ => by ring
      rw [add_mul, Finset.sum_mul, h1]
      ring
    have e2 : (∑ x, -(D * v x) * K (Sum.inl x) (Sum.inr ()) + D * K (Sum.inr ()) (Sum.inr ())) * D =
        -(D * D * S4) + D * D * Kpp := by
      have h2 : ∑ x, -(D * v x) * K (Sum.inl x) (Sum.inr ()) * D = -(D * D * S4) := by
        rw [hS4, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [add_mul, Finset.sum_mul, h2]
      ring
    rw [e2]
    simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [hS2, hS3]
    ring
  rw [hG, hTM, hTN, hdet]
  ring

end Port

section Mixed

variable {γ κ β F : Type*} [Field F] [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ]
  [DecidableEq κ] [DecidableEq β]
  {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {M K : Matrix (MxI γ κ β) (MxI γ κ β) F}

/-- The core part of the raised matrix. -/
def mxCoreK (K : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix (MxJ γ κ β) (MxJ γ κ β) F :=
  Matrix.of fun x y => K (Sum.inl x) (Sum.inl y)

theorem mx_Gamma_eq_traces (h : MxBlocks up cm M K) :
    (adjugate M * K * adjugate M) (Sum.inr ()) (Sum.inr ()) =
      (mxCore M).det * trace (adjugate M * K) -
        M.det * trace (adjugate (mxCore M) * mxCoreK K) := by
  have := portBordered_Gamma (mxCore M) (fun x => M (Sum.inl x) (Sum.inr ()))
    (fun y => M (Sum.inr ()) (Sum.inl y)) (M (Sum.inr ()) (Sum.inr ())) h.core_ne K
  rw [← eq_portBordered_mx M] at this
  exact this

/-- **`ph:mixed-compound`, block form.**  With `T(A) = tr (adj A · K)`:
`(det K_t · T(M) - det M · T(K_t)) · det G' = - det G_t · det H · det Z`. -/
theorem mixed_compound_alg (h : MxBlocks up cm M K) :
    ((mxCore M).det * trace (adjugate M * K) -
        M.det * trace (adjugate (mxCore M) * mxCoreK K)) *
      ((mxGt M).submatrix up.symm cm).det =
      - (mxGt M).det * (mxHp M).det * (mxZ up cm M K).det := by
  rw [← mx_Gamma_eq_traces h]
  exact mixed_core h

end Mixed

end SkewRibbonRecognition
