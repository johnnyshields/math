/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2NeighborsA.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsNeighborsAssemble
import SkewRestorationClock.Operators.Tied2NeighborsDelta

/-!
# `lem:neighbors`, case `X_1 = 0`, without the centralizer statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "If `X_1 = 0`, set `j = s`, `d = 1` in `eq:transverse`.  This gives
`π X_k (U_u + δ_s u ρ) = 0`."

`transverse_case_a_form` derives the hypothesis of `neighbors_step_delta` from the built identity
`Transverse S u s 1 (s + 1)` (`eq:transverse` at `j = s`, `d = 1`, `k = s + 1`) with `X_1 = 0` and
`X_s = 0`: the identity reduces to `X_k U_u + δ_s X_k M_u E_0 ≡ 0 (mod E_0)`, and `M_u E_0 = u ρ`.
`neighbors_case_a_delta`, `neighbors_first_delta`, `hnb_of_neighbors_delta` are
`neighbors_case_a`, `neighbors_first`, `hnb_of_neighbors` with `hcent` replaced by `corner D = 0`
(the `δ_s` term of the identity does the work; `δ_s ≠ 0` is a hypothesis of the lemma).  `hDc` holds
for every reference (`corner_D_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] {w : ℕ}

/-- **The `(s, 1)` instance of `eq:transverse` with `X_1 = X_s = 0`, on the rows other than the first.** -/
theorem transverse_case_a_form {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (s : ℕ)
    (hX1 : S.X 1 = 0) (hXs : S.X s = 0) (u : K⟦X⟧) (h : Transverse S u s 1 (s + 1))
    (x : K⟦X⟧) (i : Fin (w + 1)) (hi : i ≠ 0) :
    (S.X (s + 1) *ᵥ (S.U u *ᵥ coeffVec w x)) i +
      S.delta s * ((S.X (s + 1) *ᵥ coeffVec w u) i * (rhoRow w W ⬝ᵥ coeffVec w x)) = 0 := by
  have h0 : ∀ v : K⟦X⟧, act (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) v = 0 := by
    intro v
    ext n
    by_cases hn : n < w + 1
    · simp [act, coeff_ofVec_of_lt _ hn]
    · simp [act, coeff_ofVec_of_not_lt _ hn]
  have hm0 : mulMat w (0 : K⟦X⟧) = (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    ext i j; simp [mulMat]
  obtain ⟨c, hc⟩ := h
  rw [hX1, hXs, h0, hm0] at hc
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, add_zero, zero_add,
    sub_self] at hc
  have h2 := congrArg (fun Q => Q *ᵥ coeffVec w x) hc
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, E0_mulVec,
    rhoLin_apply, Matrix.mulVec_smul, mulMat_mulVec_e0] at h2
  have h3 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, e0, Pi.single_apply, hi, smul_eq_mul, ite_false,
    mul_zero] at h3
  simpa [mul_comm, mul_left_comm] using h3

/-- **`lem:neighbors`, the case `X_1 = 0`, without `hcent`.** -/
theorem neighbors_case_a_delta {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (s : ℕ) (hX1 : S.X 1 = 0) (hXs : S.X s = 0)
    (hDc : S.D 0 (Fin.last w) = 0) (hδ : S.delta s ≠ 0)
    (htr : ∀ u' : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u' = 0 → Transverse S u' s 1 (s + 1))
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    bVal S u (s + 1) = 0 :=
  (neighbors_step_delta hW S hDc hδ (S.X (s + 1)) (fun u' x' hu' i hi =>
    transverse_case_a_form S s hX1 hXs u' (htr u' hu') x' i hi) u hu).2

/-- **`lem:neighbors`, first equality, without `hcent`.** -/
theorem neighbors_first_delta [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (s : ℕ)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0) (hδ : S.delta s ≠ 0)
    (hDc : S.D 0 (Fin.last w) = 0)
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
  · rw [hb0 1 h1, neighbors_case_a_delta hW S s h1 hXs hDc hδ htr u hu]
  by_cases hk : S.X (s + 1) = 0
  · rw [hb0 _ hk, (neighbors_case_b hW S s hXs hk hδ htr u hu).2]
  · unfold bVal; rw [hboth h1 hk]

/-- **`lem:neighbors`, both equalities, without `hcent`.** -/
theorem hnb_of_neighbors_delta [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0)
    (hDc : S.D 0 (Fin.last w) = 0)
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
    · rw [neighbors_first_delta hW S j hXc hd hDc (htr j hj1 hjM) (hboth j hj1 hjM) u hu, sub_self,
        mul_zero]
  have t1 : S.delta (j + 1) * (bVal S u j + bVal S u 1) = 0 := by
    by_cases hd : S.delta (j + 1) = 0
    · rw [hd, zero_mul]
    · have hd' : S.delta (M - (j + 1)) ≠ 0 := by
        rw [hδrefl (j + 1) (by omega)]; exact neg_ne_zero.mpr hd
      have hs1 : 1 ≤ M - (j + 1) := by omega
      have hs2 : M - (j + 1) + 1 < M := by omega
      have h := neighbors_first_delta hW S (M - (j + 1)) hXc hd' hDc (htr _ hs1 hs2)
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

/-- **`corner D = 0` for every reference `A`:** `D = A - A^*` and `(A^*)_{0,w} = A_{0,w}`
(`corner_adj_apply`), so the hypothesis `hDc` of the lemmas above always holds. -/
theorem corner_D_zero {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) :
    S.D 0 (Fin.last w) = 0 := by
  unfold HeadSplit.D HeadSplit.B
  rw [Matrix.sub_apply, corner_adj_apply hW, sub_self]

end SkewRestorationClock.Operators
