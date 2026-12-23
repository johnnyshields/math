/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPairAlgebra3.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairAlgebra

/-!
# The reference edge value from source heads that differ from index to index

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "the reference pair depends only on the sums of
the references and of the corners".

`HeadsPairAlgebra` compares the paired actual edge with the edge of one stationary pair of source
heads.  The source heads need not be stationary: at each window `t` the plus head is `A + α_t E_0`
and
the minus head is `A^* + β_t E_0`, with the multiples `α_t`, `β_t` depending on `t`.  The mate's
corners
`(λ_t^+, λ_t^-)` at the two end windows `k`, `j` are `(α_t, β_t)` or `(β_t, α_t)` independently at
each
end.  For `u ∈ R_0` the swapped corners contribute `(β_t - α_t) E_0 U_u` and `(β_t - α_t) V_u E_0`
(`EU_zero`, `VE_zero`), so the paired reference edge equals the paired edge of the per-index source
heads (`refEdge_eq_source3`, `hPair_of_source3`, `transverse_of_source3`).  The source heads of the
two
readings may also be exchanged as a whole (`A^* + β_t E_0` in the plus reading).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **The paired reference edge with corners `(λ_k^±, λ_j^±)` is the paired edge with the source
corners
`(α_k, β_k)`, `(α_j, β_j)`** when at each end the pair is the source pair or its swap. -/
theorem refEdge_eq_source3 {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (αk βk αj βj lpk lmk lpj lmj : K)
    (hk : (lpk = αk ∧ lmk = βk) ∨ (lpk = βk ∧ lmk = αk))
    (hj : (lpj = αj ∧ lmj = βj) ∨ (lpj = βj ∧ lmj = αj)) :
    edgeBlock (A + lpk • E0 w W) (A + lpj • E0 w W) (mulMat w (act A u)) (mulMat w u) +
      edgeBlock (adj (gram w W) A + lmk • E0 w W) (adj (gram w W) A + lmj • E0 w W)
        (mulMat w (act (adj (gram w W) A) u)) (mulMat w u) =
    edgeBlock (A + αk • E0 w W) (A + αj • E0 w W) (mulMat w (act A u)) (mulMat w u) +
      edgeBlock (adj (gram w W) A + βk • E0 w W) (adj (gram w W) A + βj • E0 w W)
        (mulMat w (act (adj (gram w W) A) u)) (mulMat w u) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set B := adj (gram w W) A with hB
  have hETE := ETE_zero (W := W) u hu
  have hD : adj (gram w W) (A - B) = -(A - B) := adj_D hGu hsym A
  have h1 := EU_zero hW u (A - B) hD
  have h2 := VE_zero (W := W) u (A - B)
  rw [act_sub, mulMat_sub] at h1 h2
  rw [edgeBlock_shift _ _ _ _ _ hETE, edgeBlock_shift _ _ _ _ _ hETE,
    edgeBlock_shift _ _ _ _ _ hETE, edgeBlock_shift _ _ _ _ _ hETE]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at h1 h2
  rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hj with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e2, e3, e4] <;>
    simp only [edgeBlock, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one,
      smul_sub] <;>
    first
      | (linear_combination (norm := module) 0 • h1 + 0 • h2)
      | (linear_combination (norm := module) 0 • h1 + (αj - βj) • h2)
      | (linear_combination (norm := module) 0 • h1 + (βj - αj) • h2)
      | (linear_combination (norm := module) (αk - βk) • h1 + 0 • h2)
      | (linear_combination (norm := module) (αk - βk) • h1 + (αj - βj) • h2)
      | (linear_combination (norm := module) (αk - βk) • h1 + (βj - αj) • h2)

/-- **`hPair` of `transverse_identity` from the per-index source heads.**  At the three windows `j`,
`d`,
`k` the plus source heads are `A + α_t E_0` and the minus heads `A^* + β_t E_0` (or all exchanged),
the
paired actual edge equals the paired edge of these heads, and the corners `(λ^+, λ^-)` of the mate
at `k`
and `j` are `(α, β)` or `(β, α)` there.  Then the paired actual edge is the paired reference edge.
-/
theorem hPair_of_source3 {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : ℕ → K)
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hF : (∀ t, (t = j ∨ t = d ∨ t = k) → Fp t = S.A + α t • E0 w W ∧ Fm t = S.B + β t • E0 w W) ∨
      (∀ t, (t = j ∨ t = d ∨ t = k) → Fp t = S.B + β t • E0 w W ∧ Fm t = S.A + α t • E0 w W))
    (hk : (S.lamP k = α k ∧ S.lamM k = β k) ∨ (S.lamP k = β k ∧ S.lamM k = α k))
    (hj : (S.lamP j = α j ∧ S.lamM j = β j) ∨ (S.lamP j = β j ∧ S.lamM j = α j)) :
    ∃ c : K,
      edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) + c • E0 w W := by
  refine ⟨0, ?_⟩
  rw [zero_smul, add_zero, hsum]
  have h := refEdge_eq_source3 hW u hu S.A (α k) (β k) (α j) (β j) (S.lamP k) (S.lamM k)
    (S.lamP j) (S.lamM j) hk hj
  have hB : S.B = adj (gram w W) S.A := rfl
  have hact : ∀ (X' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K),
      act (X' + c • E0 w W) u = act X' u := fun X' c => by
    rw [act_add, act_E0_smul_zero c u hu, add_zero]
  rcases hF with hF | hF
  · obtain ⟨ek1, ek2⟩ := hF k (Or.inr (Or.inr rfl))
    obtain ⟨ej1, ej2⟩ := hF j (Or.inl rfl)
    obtain ⟨ed1, ed2⟩ := hF d (Or.inr (Or.inl rfl))
    rw [ek1, ek2, ej1, ej2, ed1, ed2, hact, hact, hB]
    exact h.symm
  · obtain ⟨ek1, ek2⟩ := hF k (Or.inr (Or.inr rfl))
    obtain ⟨ej1, ej2⟩ := hF j (Or.inl rfl)
    obtain ⟨ed1, ed2⟩ := hF d (Or.inr (Or.inl rfl))
    rw [ek1, ek2, ej1, ej2, ed1, ed2, hact, hact, hB]
    exact (add_comm _ _).trans h.symm

/-- **`eq:transverse` at `(j, d, k)` from the per-index source heads.**  The corners of `B_j^±`,
`B_k^±` are those of the source heads at `j`, `k` in some order. -/
theorem transverse_of_source3 {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : ℕ → K)
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hF : (∀ t, (t = j ∨ t = d ∨ t = k) → Fp t = S.A + α t • E0 w W ∧ Fm t = S.B + β t • E0 w W) ∨
      (∀ t, (t = j ∨ t = d ∨ t = k) → Fp t = S.B + β t • E0 w W ∧ Fm t = S.A + α t • E0 w W))
    (hck : (corner (S.Bp k) = corner (Fp k) ∧ corner (S.Bm k) = corner (Fm k)) ∨
      (corner (S.Bp k) = corner (Fm k) ∧ corner (S.Bm k) = corner (Fp k)))
    (hcj : (corner (S.Bp j) = corner (Fp j) ∧ corner (S.Bm j) = corner (Fm j)) ∨
      (corner (S.Bp j) = corner (Fm j) ∧ corner (S.Bm j) = corner (Fp j))) :
    Transverse S u j d k := by
  have hFt : ∀ t, (t = j ∨ t = d ∨ t = k) →
      (Fp t = S.A + α t • E0 w W ∧ Fm t = S.B + β t • E0 w W) ∨
        (Fp t = S.B + β t • E0 w W ∧ Fm t = S.A + α t • E0 w W) := fun t ht => by
    rcases hF with hF | hF
    · exact Or.inl (hF t ht)
    · exact Or.inr (hF t ht)
  exact transverse_identity S u hu j d k
    (hPair_of_source3 hW S u hu j d k Fp Fm α β hsum hF
      (lam_pair hW S k (Fp k) (Fm k) (α k) (β k) (hFt k (Or.inr (Or.inr rfl))) hck)
      (lam_pair hW S j (Fp j) (Fm j) (α j) (β j) (hFt j (Or.inl rfl)) hcj))

end SkewRestorationClock.Operators
