/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsNeighborsAssemble.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.HeadsNeighborsBoth
import SkewRestorationClock.Operators.HeadsAssemble
import SkewRestorationClock.Operators.CompletionRows

/-!
# `lem:neighbors`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`).

`Transverse S u j d k` is the conclusion of `eq:transverse` (`transverse_identity`).  For `δ_s ≠ 0`
the deviation `X_s` vanishes, and `b_{s+1} = b_1` follows in three cases:

* `X_1 = 0` (`neighbors_case_a`): `eq:transverse` at `j = s`, `d = 1` gives `X_k U_u x = 0` on
  `R_0`, and `neighbors_step` finishes; it is conditional on `hcent` (the centralizer statement).
* `X_k = 0` (`neighbors_case_b`): `eq:transverse` at `j = s`, `d = 1` gives, on `R_0 × R_0`,
  `π [D, M_{X_1 u}] x = 0`; the form of the self-adjoint commutator `[D, M_{X_1 u}]` vanishes on
  `R_0²`, so it is zero (`commutator_eq_zero`), and the same identity on `x = e_w` gives
  `δ_s π X_1 u = 0`, hence `b_1 = 0`.  No `hcent`.
* both nonzero (`neighbors_both`): `X_k = X_1`.

`neighbors_first` combines the cases; `neighbors_second` is the reflected statement `b_{s-1} = -b_1`
(`X_{M-i} = -X_i^*`, `δ_{M-i} = -δ_i`); `hnb_of_neighbors` is the hypothesis `hnb` of
`prop_spanning_assembled`.

Sorry-free; `neighbors_case_a`, `neighbors_first`, `neighbors_second` and `hnb_of_neighbors` carry the
hypothesis `hcent`, and `neighbors_first` the case `neighbors_both` as the hypothesis `hboth`.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] {w : ℕ}

/-- The conclusion of `eq:transverse` at `(j, d, k)`. -/
def Transverse {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) (j d k : ℕ) : Prop :=
  ∃ c : K, S.X k * S.U u + S.V u * S.X j + (2 : K) • (S.X k * mulMat w u * S.X j) +
    (S.D * mulMat w (act (S.X d) u) - mulMat w (act (S.X d) u) * S.D) +
    (2 : K) • (S.X k * mulMat w (act (S.X d) u)) - (2 : K) • (mulMat w (act (S.X d) u) * S.X j) +
    S.delta k • (E0 w W * (mulMat w u * S.X j + mulMat w (act (S.X d) u))) +
    S.delta j • ((S.X k * mulMat w u - mulMat w (act (S.X d) u)) * E0 w W) = c • E0 w W

theorem E0_mulVec_of_mem {W : K⟦X⟧} {x : Fin (w + 1) → K} (hx : rhoRow w W ⬝ᵥ x = 0) :
    E0 w W *ᵥ x = 0 := by
  rw [E0_mulVec, rhoLin_apply, hx, zero_smul]

theorem dot_gram_E0 {W : K⟦X⟧} {y : Fin (w + 1) → K} (hy : rhoRow w W ⬝ᵥ y = 0)
    (z : Fin (w + 1) → K) : y ⬝ᵥ (gram w W *ᵥ (E0 w W *ᵥ z)) = 0 := by
  rw [E0_mulVec, Matrix.mulVec_smul, gram_mulVec_e0, dotProduct_smul, dotProduct_comm, hy,
    smul_zero]

theorem transverse_case_b {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (s : ℕ) (hXs : S.X s = 0)
    (hXk : S.X (s + 1) = 0) (u : K⟦X⟧) (h : Transverse S u s 1 (s + 1)) :
    ∃ c : K, S.D * mulMat w (act (S.X 1) u) - mulMat w (act (S.X 1) u) * S.D +
      S.delta (s + 1) • (E0 w W * mulMat w (act (S.X 1) u)) -
      S.delta s • (mulMat w (act (S.X 1) u) * E0 w W) = c • E0 w W := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [← hc]
  simp only [hXs, hXk, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add, sub_zero,
    zero_sub, Matrix.neg_mul, smul_neg, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add]
  abel

/-- **`lem:neighbors`, the case `X_k = 0`.**  No centralizer statement is needed. -/
theorem neighbors_case_b [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (s : ℕ) (hXs : S.X s = 0) (hXk : S.X (s + 1) = 0)
    (hδ : S.delta s ≠ 0)
    (htr : ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 → Transverse S u' s 1 (s + 1))
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    (∀ i : Fin (w + 1), i ≠ 0 → (S.X 1 *ᵥ coeffVec w u) i = 0) ∧ bVal S u 1 = 0 := by
  -- the self-adjoint commutator `[D, M_y]`, `y = X_1 u'`, vanishes for `u' ∈ R_0`
  have hcomm : ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 →
      mulMat w (act (S.X 1) u') * S.D - S.D * mulMat w (act (S.X 1) u') = 0 := by
    intro u' hu'
    refine commutator_eq_zero hW S.D (S.adj_D hW) _ ?_
    intro x y hx hy
    obtain ⟨c, hc⟩ := transverse_case_b S s hXs hXk u' (htr u' hu')
    set Mm := mulMat w (act (S.X 1) u') with hMm
    have e1 : Mm * S.D - S.D * Mm = -(c • E0 w W - S.delta (s + 1) • (E0 w W * Mm) +
        S.delta s • (Mm * E0 w W)) := by
      rw [← hc]; abel
    rw [e1, Matrix.mul_neg, Matrix.neg_mulVec, dotProduct_neg]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul]
    simp only [← Matrix.mulVec_mulVec, E0_mulVec_of_mem hx, Matrix.mulVec_zero, dotProduct_zero,
      smul_zero, add_zero, sub_zero, neg_zero]
    have h2 := dot_gram_E0 hy (Mm *ᵥ x)
    rw [h2]; simp
  obtain ⟨c, hc⟩ := transverse_case_b S s hXs hXk u (htr u hu)
  have hc' := hcomm u hu
  have e2 : S.D * mulMat w (act (S.X 1) u) - mulMat w (act (S.X 1) u) * S.D = 0 := by
    rw [← neg_sub, hc', neg_zero]
  rw [e2, zero_add] at hc
  have hew : rhoRow w W ⬝ᵥ (Pi.single (Fin.last w) (1 : K) : Fin (w + 1) → K) =
      constantCoeff W := by
    simp [rhoRow, dotProduct_single]
  have key := congrArg (fun Q => Q *ᵥ (Pi.single (Fin.last w) (1 : K) : Fin (w + 1) → K)) hc
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    E0_mulVec, rhoLin_apply, hew, Matrix.mulVec_smul, mulMat_mulVec_e0, coeffVec_act] at key
  have hrow : ∀ i : Fin (w + 1), i ≠ 0 → (S.X 1 *ᵥ coeffVec w u) i = 0 := by
    intro i hi
    have := congrFun key i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, e0, Pi.single_apply, hi, smul_eq_mul,
      ite_false, mul_zero] at this
    have h3 : S.delta s * (constantCoeff W * (S.X 1 *ᵥ coeffVec w u) i) = 0 := by
      linear_combination -this
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hδ
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hW
      · exact h
  refine ⟨hrow, ?_⟩
  have hv : S.X 1 *ᵥ coeffVec w u = (S.X 1 *ᵥ coeffVec w u) 0 • e0 w := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · simp [hrow i hi, e0, Pi.single_apply, hi]
  unfold bVal
  rw [hv, Matrix.mulVec_smul, mulMat_mulVec_e0, dotProduct_smul, hu, smul_zero]

theorem adj_transpose_mul_gram {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (adj (gram w W) Y)ᵀ * gram w W = gram w W * Y := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  have hGs : (gram w W)ᵀ = gram w W := gram_symm W
  unfold adj
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs,
    Matrix.transpose_nonsing_inv, hGs]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hGu, Matrix.mul_one]

/-- The adjoint relation `⟨Y^* a, b⟩ = ⟨a, Y b⟩` of the form `(x, y) = ρ(xy)`. -/
theorem bilG_adj {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : Fin (w + 1) → K) :
    bilG W (adj (gram w W) Y *ᵥ a) b = bilG W a (Y *ᵥ b) := by
  unfold bilG
  calc (adj (gram w W) Y *ᵥ a) ⬝ᵥ gram w W *ᵥ b
      = a ⬝ᵥ ((adj (gram w W) Y)ᵀ *ᵥ (gram w W *ᵥ b)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    _ = a ⬝ᵥ (((adj (gram w W) Y)ᵀ * gram w W) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ (gram w W *ᵥ (Y *ᵥ b)) := by
        rw [adj_transpose_mul_gram hW, ← Matrix.mulVec_mulVec]

theorem rho_eq_bilG {W : K⟦X⟧} (z : Fin (w + 1) → K) : rhoRow w W ⬝ᵥ z = bilG W (e0 w) z := by
  rw [← gram_mulVec_e0 W, dotProduct_comm]
  exact bilG_comm W z (e0 w)

theorem rho_mulMat {W : K⟦X⟧} (u : K⟦X⟧) (z : Fin (w + 1) → K) :
    rhoRow w W ⬝ᵥ (mulMat w u *ᵥ z) = bilG W (coeffVec w u) z := by
  rw [rho_eq_bilG, ← mulMat_mulVec_e0 u, bilG_mulMat]

theorem bVal_eq_bilG {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) (i : ℕ) :
    bVal S u i = bilG W (coeffVec w u) (S.X i *ᵥ coeffVec w u) := rho_mulMat u _

/-- `b_{M-i} = -b_i` from `X_{M-i} = -X_i^*`. -/
theorem bVal_reflect {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) {i j : ℕ} (h : S.X j = -adj (gram w W) (S.X i)) : bVal S u j = -bVal S u i := by
  have hneg : ∀ a b : Fin (w + 1) → K, bilG W a (-b) = -bilG W a b := fun a b => by
    simp [bilG, Matrix.mulVec_neg, dotProduct_neg]
  rw [bVal_eq_bilG, bVal_eq_bilG, h, Matrix.neg_mulVec, hneg, bilG_comm, bilG_adj hW]

/-- **`lem:neighbors`, the case `X_1 = 0`**, conditional on the centralizer statement `hcent`. -/
theorem neighbors_case_a [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (s : ℕ) (hX1 : S.X 1 = 0) (hXs : S.X s = 0)
    (hcent : ∀ f : Fin (w + 1) → K,
      mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) = 0 → ∃ c : K, f = c • e0 w)
    (htr : ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 → Transverse S u' s 1 (s + 1))
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    bVal S u (s + 1) = 0 := by
  have h0 : ∀ v : K⟦X⟧, act (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) v = 0 := by
    intro v
    ext n
    by_cases hn : n < w + 1
    · simp [act, coeff_ofVec_of_lt _ hn]
    · simp [act, coeff_ofVec_of_not_lt _ hn]
  have hm0 : mulMat w (0 : K⟦X⟧) = (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    ext i j; simp [mulMat]
  have key := neighbors_step hW S (S.X (s + 1)) hcent (fun u' x' hu' hx' i _ => by
    obtain ⟨c, hc⟩ := htr u' hu'
    rw [hX1, hXs, h0, hm0] at hc
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, add_zero, zero_add,
      sub_self] at hc
    have h2 := congrArg (fun Q => Q *ᵥ coeffVec w x') hc
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      E0_mulVec_of_mem hx', Matrix.mulVec_zero, smul_zero, add_zero] at h2
    rw [h2]; rfl) u hu
  exact key.2

/-- **`lem:neighbors`, first equality**: for `δ_s ≠ 0`, `b_{s+1} = b_1`.  Conditional on the
centralizer statement `hcent` (case `X_1 = 0`) and on `hboth`, the case of two nonzero deviations
(`neighbors_both`). -/
theorem neighbors_first [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (s : ℕ)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0) (hδ : S.delta s ≠ 0)
    (hcent : ∀ f : Fin (w + 1) → K,
      mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) = 0 → ∃ c : K, f = c • e0 w)
    (htr : ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 → Transverse S u' s 1 (s + 1))
    (hboth : S.X 1 ≠ 0 → S.X (s + 1) ≠ 0 → S.X (s + 1) = S.X 1)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    bVal S u (s + 1) = bVal S u 1 := by
  have hXs : S.X s = 0 := by
    apply hXc
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hδ (by simp [HeadSplit.delta, hcon.1, hcon.2])
  have hb0 : ∀ i, S.X i = 0 → bVal S u i = 0 := by
    intro i hi; simp [bVal, hi]
  by_cases h1 : S.X 1 = 0
  · rw [hb0 1 h1, neighbors_case_a hW S s h1 hXs hcent htr u hu]
  by_cases hk : S.X (s + 1) = 0
  · rw [hb0 _ hk, (neighbors_case_b hW S s hXs hk hδ htr u hu).2]
  · unfold bVal; rw [hboth h1 hk]

/-- **`lem:neighbors`**, with both equalities, from the reflection `X_{M-i} = -X_i^*`,
`δ_{M-i} = -δ_i`: for `δ_s ≠ 0`, `b_{s+1} = b_1` and `b_{s-1} = -b_1`. -/
theorem hnb_of_neighbors [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0)
    (hcent : ∀ f : Fin (w + 1) → K,
      mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) = 0 → ∃ c : K, f = c • e0 w)
    (hrefl : ∀ i, i ≤ M → S.X (M - i) = -adj (gram w W) (S.X i))
    (hδrefl : ∀ i, i ≤ M → S.delta (M - i) = -S.delta i)
    (htr : ∀ j, 1 ≤ j → j + 1 < M → ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 →
      Transverse S u' j 1 (j + 1))
    (hboth : ∀ j, 1 ≤ j → j + 1 < M → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    ∀ j, 1 ≤ j → j + 1 < M →
      S.delta (j + 1) * (bVal S u j + bVal S u 1) +
        S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0 := by
  intro j hj1 hjM
  have t2 : S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0 := by
    by_cases hd : S.delta j = 0
    · rw [hd, zero_mul]
    · rw [neighbors_first hW S j hXc hd hcent (htr j hj1 hjM) (hboth j hj1 hjM) u hu, sub_self,
        mul_zero]
  have t1 : S.delta (j + 1) * (bVal S u j + bVal S u 1) = 0 := by
    by_cases hd : S.delta (j + 1) = 0
    · rw [hd, zero_mul]
    · -- the reflected index `s' = M - (j + 1)`
      have hd' : S.delta (M - (j + 1)) ≠ 0 := by
        rw [hδrefl (j + 1) (by omega)]; exact neg_ne_zero.mpr hd
      have hs1 : 1 ≤ M - (j + 1) := by omega
      have hs2 : M - (j + 1) + 1 < M := by omega
      have h := neighbors_first hW S (M - (j + 1)) hXc hd' hcent (htr _ hs1 hs2)
        (hboth _ hs1 hs2) u hu
      have e1 : M - (M - (j + 1) + 1) = j := by omega
      have r1 := bVal_reflect hW S u (i := j) (j := M - j) (by
        have := hrefl j (by omega); exact this)
      have r2 := bVal_reflect hW S u (i := M - (j + 1) + 1) (j := j) (by
        have := hrefl (M - (j + 1) + 1) (by omega)
        rwa [e1] at this)
      have e2 : M - (j + 1) + 1 = M - j := by omega
      rw [e2] at h r2
      rw [h] at r2
      rw [r2]; ring
  rw [t1, t2, add_zero]

end SkewRestorationClock.Operators
