/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPairAlgebra.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsTransverse
import SkewRestorationClock.Operators.HeadsNeighborsAssemble
import SkewRestorationClock.Operators.HeadsFirstEdge
import SkewRestorationClock.Operators.HeadsSplitCorners

/-!
# The reference edge value from the source heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "the reference pair depends only on the sums of
the references and of the corners".

Let `A` be a reference, `B = A^*` and `D = A - B`.  For `u ∈ R_0` one has `E_0 M_u E_0 = 0`,
`act E_0 u = 0`, `E_0 U_u = 0` and `V_u E_0 = 0` (`U_u = M_u D + M_{Du}`, `V_u = D M_u - M_{Du}`;
`D` skew for `W`).  Hence the edge block with the corners `a`, `b` at the two ends is the edge block
without corners plus the linear terms `a (E_0 T (1 - X) - E_0 Z) + b (Z E_0 - X T E_0)`
(`edgeBlock_shift`), and the paired reference edge with corners `(λ_k^±, λ_j^±)` equals the paired
edge of the stationary source heads `{A + α E_0, B + β E_0}` as soon as at each end the pair
`(λ^+, λ^-)` is `(α, β)` or `(β, α)` (`refEdge_eq_source`): the swapped corners contribute
`(β - α) E_0 U_u` and `(β - α) V_u E_0`, both zero.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem edgeBlock_shift {W : K⟦X⟧} (X' Z T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : K)
    (hETE : E0 w W * T * E0 w W = 0) :
    edgeBlock (X' + a • E0 w W) (X' + b • E0 w W) Z T =
      edgeBlock X' X' Z T + a • (E0 w W * T * (1 - X') - E0 w W * Z) +
        b • (Z * E0 w W - X' * T * E0 w W) := by
  unfold edgeBlock
  have h' : E0 w W * (T * E0 w W) = 0 := by rw [← Matrix.mul_assoc]; exact hETE
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_add, smul_sub, h',
      smul_zero, add_zero]
  module

theorem ETE_zero {W : K⟦X⟧} (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    E0 w W * mulMat w u * E0 w W = 0 := by
  refine matrix_eq_of_forall_series fun x => ?_
  have e1 : E0 w W *ᵥ coeffVec w x = (rhoRow w W ⬝ᵥ coeffVec w x) • e0 w := by
    rw [E0_mulVec, rhoLin_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, mulMat_mulVec_e0,
    Matrix.mulVec_smul, E0_mulVec, rhoLin_apply, hu]
  simp

theorem EU_zero {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (u : K⟦X⟧)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hD : adj (gram w W) D = -D) :
    E0 w W * (mulMat w u * D + mulMat w (act D u)) = 0 := by
  refine matrix_eq_of_forall_series fun x => ?_
  rw [← Matrix.mulVec_mulVec, E0_mulVec, rhoLin_apply]
  have t1 : rhoRow w W ⬝ᵥ ((mulMat w u * D) *ᵥ coeffVec w x) =
      bilG W (coeffVec w u) (D *ᵥ coeffVec w x) := by
    rw [← Matrix.mulVec_mulVec, rho_mulMat]
  have t2 : rhoRow w W ⬝ᵥ (mulMat w (act D u) *ᵥ coeffVec w x) =
      bilG W (D *ᵥ coeffVec w u) (coeffVec w x) := by
    rw [rho_mulMat, coeffVec_act]
  have t3 : bilG W (coeffVec w u) (D *ᵥ coeffVec w x) =
      bilG W (adj (gram w W) D *ᵥ coeffVec w u) (coeffVec w x) := (bilG_adj hW D _ _).symm
  have hneg : ∀ a b : Fin (w + 1) → K, bilG W (-a) b = -bilG W a b := fun a b => by
    simp [bilG, neg_dotProduct]
  have h1 : rhoRow w W ⬝ᵥ ((mulMat w u * D + mulMat w (act D u)) *ᵥ coeffVec w x) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, t1, t2, t3, hD, Matrix.neg_mulVec, hneg]
    ring
  rw [h1]; simp

theorem VE_zero {W : K⟦X⟧} (u : K⟦X⟧) (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (mulMat w (act D u) - D * mulMat w u) * E0 w W = 0 := by
  refine matrix_eq_of_forall_series fun x => ?_
  rw [← Matrix.mulVec_mulVec, E0_mulVec, rhoLin_apply, Matrix.mulVec_smul, Matrix.sub_mulVec,
    mulMat_mulVec_e0, ← Matrix.mulVec_mulVec, mulMat_mulVec_e0, coeffVec_act]
  simp

/-- **The paired reference edge is the paired edge of the source heads.** -/
theorem refEdge_eq_source {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (α β lpk lmk lpj lmj : K)
    (hk : (lpk = α ∧ lmk = β) ∨ (lpk = β ∧ lmk = α))
    (hj : (lpj = α ∧ lmj = β) ∨ (lpj = β ∧ lmj = α)) :
    edgeBlock (A + lpk • E0 w W) (A + lpj • E0 w W) (mulMat w (act A u)) (mulMat w u) +
      edgeBlock (adj (gram w W) A + lmk • E0 w W) (adj (gram w W) A + lmj • E0 w W)
        (mulMat w (act (adj (gram w W) A) u)) (mulMat w u) =
    edgeBlock (A + α • E0 w W) (A + α • E0 w W) (mulMat w (act (A + α • E0 w W) u)) (mulMat w u) +
      edgeBlock (adj (gram w W) A + β • E0 w W) (adj (gram w W) A + β • E0 w W)
        (mulMat w (act (adj (gram w W) A + β • E0 w W) u)) (mulMat w u) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set B := adj (gram w W) A with hB
  have hETE := ETE_zero (W := W) u hu
  have hD : adj (gram w W) (A - B) = -(A - B) := adj_D hGu hsym A
  have h1 := EU_zero hW u (A - B) hD
  have h2 := VE_zero (W := W) u (A - B)
  rw [act_sub, mulMat_sub] at h1 h2
  have hact : ∀ (X' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K),
      act (X' + c • E0 w W) u = act X' u := fun X' c => by
    rw [act_add, act_E0_smul_zero c u hu, add_zero]
  rw [hact, hact, edgeBlock_shift _ _ _ _ _ hETE, edgeBlock_shift _ _ _ _ _ hETE,
    edgeBlock_shift _ _ _ _ _ hETE, edgeBlock_shift _ _ _ _ _ hETE]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    at h1 h2
  rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hj with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e2, e3, e4] <;>
    simp only [edgeBlock, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub] <;>
    first
      | (linear_combination (norm := module) 0 • h1 + 0 • h2)
      | (linear_combination (norm := module) 0 • h1 + (α - β) • h2)
      | (linear_combination (norm := module) 0 • h1 + (β - α) • h2)
      | (linear_combination (norm := module) (α - β) • h1 + 0 • h2)
      | (linear_combination (norm := module) (α - β) • h1 + (α - β) • h2)
      | (linear_combination (norm := module) (α - β) • h1 + (β - α) • h2)
      | (linear_combination (norm := module) (β - α) • h1 + 0 • h2)
      | (linear_combination (norm := module) (β - α) • h1 + (α - β) • h2)
      | (linear_combination (norm := module) (β - α) • h1 + (β - α) • h2)

/-- **`hPair` of `transverse_identity` from the source edge.**  If the paired actual edge equals the
paired edge of the source heads `F^+`, `F^-` (`edge_pair_common` with stationary source heads), the
source heads are `{A + α E_0, A^* + β E_0}` in some order, and the corners `(λ^+, λ^-)` at the two
ends are `(α, β)` or `(β, α)`, then the paired actual edge is the paired reference edge. -/
theorem hPair_of_source {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K)
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock Fp Fp (mulMat w (act Fp u)) (mulMat w u) +
        edgeBlock Fm Fm (mulMat w (act Fm u)) (mulMat w u))
    (hF : (Fp = S.A + α • E0 w W ∧ Fm = S.B + β • E0 w W) ∨
      (Fp = S.B + β • E0 w W ∧ Fm = S.A + α • E0 w W))
    (hk : (S.lamP k = α ∧ S.lamM k = β) ∨ (S.lamP k = β ∧ S.lamM k = α))
    (hj : (S.lamP j = α ∧ S.lamM j = β) ∨ (S.lamP j = β ∧ S.lamM j = α)) :
    ∃ c : K,
      edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) + c • E0 w W := by
  refine ⟨0, ?_⟩
  rw [zero_smul, add_zero, hsum]
  have h := refEdge_eq_source hW u hu S.A α β (S.lamP k) (S.lamM k) (S.lamP j) (S.lamM j) hk hj
  have hB : S.B = adj (gram w W) S.A := rfl
  rcases hF with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, hB]; exact h.symm
  · rw [e1, e2, hB]; exact (add_comm _ _).trans h.symm

/-- **The corners `(λ_i^+, λ_i^-)` are `(α, β)` or `(β, α)`** when the corners of the blocks `B_i^±`
are those of the source heads `F^±` in some order, and `F^±` are the references shifted by
`α E_0`, `β E_0`. -/
theorem lam_pair {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (i : ℕ)
    (Fp Fm : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K)
    (hF : (Fp = S.A + α • E0 w W ∧ Fm = S.B + β • E0 w W) ∨
      (Fp = S.B + β • E0 w W ∧ Fm = S.A + α • E0 w W))
    (hc : (corner (S.Bp i) = corner Fp ∧ corner (S.Bm i) = corner Fm) ∨
      (corner (S.Bp i) = corner Fm ∧ corner (S.Bm i) = corner Fp)) :
    (S.lamP i = α ∧ S.lamM i = β) ∨ (S.lamP i = β ∧ S.lamM i = α) := by
  have cB : corner S.B = corner S.A := by unfold HeadSplit.B; exact corner_adj hW S.A
  have hP := lamP_mul S i
  have hQ := lamM_mul S i
  rw [corner_sub] at hP hQ
  have cE : corner (E0 w W) = constantCoeff W := corner_E0 W
  have cA : ∀ c : K, corner (S.A + c • E0 w W) = corner S.A + c * constantCoeff W := fun c => by
    unfold corner at cE ⊢
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cE]
  have cBc : ∀ c : K, corner (S.B + c • E0 w W) = corner S.A + c * constantCoeff W := fun c => by
    rw [← cB]
    unfold corner at cE ⊢
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cE]
  rcases hF with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, cA] at hc
    rw [e2, cBc] at hc
    rcases hc with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · left
      exact ⟨mul_right_cancel₀ hW (by rw [hP, f1]; ring),
        mul_right_cancel₀ hW (by rw [hQ, cB, f2]; ring)⟩
    · right
      exact ⟨mul_right_cancel₀ hW (by rw [hP, f1]; ring),
        mul_right_cancel₀ hW (by rw [hQ, cB, f2]; ring)⟩
  · rw [e1, cBc] at hc
    rw [e2, cA] at hc
    rcases hc with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · right
      exact ⟨mul_right_cancel₀ hW (by rw [hP, f1]; ring),
        mul_right_cancel₀ hW (by rw [hQ, cB, f2]; ring)⟩
    · left
      exact ⟨mul_right_cancel₀ hW (by rw [hP, f1]; ring),
        mul_right_cancel₀ hW (by rw [hQ, cB, f2]; ring)⟩

/-- **`eq:transverse` at `(j, d, k)` from the source edge.**  `hsum`: the paired actual edge equals
the
paired edge of the source heads `F^±` (`edge_pair_common`); `hF`: the source heads are the
references
shifted by multiples of `E_0`; `hcj`, `hck`: the corners of `B_j^±`, `B_k^±` are those of `F^±` in
some
order (`source_mate_corner_data`). -/
theorem transverse_of_source {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K)
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock Fp Fp (mulMat w (act Fp u)) (mulMat w u) +
        edgeBlock Fm Fm (mulMat w (act Fm u)) (mulMat w u))
    (hF : (Fp = S.A + α • E0 w W ∧ Fm = S.B + β • E0 w W) ∨
      (Fp = S.B + β • E0 w W ∧ Fm = S.A + α • E0 w W))
    (hck : (corner (S.Bp k) = corner Fp ∧ corner (S.Bm k) = corner Fm) ∨
      (corner (S.Bp k) = corner Fm ∧ corner (S.Bm k) = corner Fp))
    (hcj : (corner (S.Bp j) = corner Fp ∧ corner (S.Bm j) = corner Fm) ∨
      (corner (S.Bp j) = corner Fm ∧ corner (S.Bm j) = corner Fp)) :
    Transverse S u j d k :=
  transverse_identity S u hu j d k
    (hPair_of_source hW S u hu j d k Fp Fm α β hsum hF (lam_pair hW S k Fp Fm α β hF hck)
      (lam_pair hW S j Fp Fm α β hF hcj))

end SkewRestorationClock.Operators
