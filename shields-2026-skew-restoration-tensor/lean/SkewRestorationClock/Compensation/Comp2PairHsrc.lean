/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairHsrc.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairEntranceBoards
import SkewRestorationClock.Compensation.RunKernel

/-!
# `hsrc` from the source heads being references, and the paired sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column» (`eq:outgoing`):
"The paired low derivatives agree modulo the first row", "the reference value depends only on the sums of
the references and of the corners".

Let `S` be a head split of the mate, `u ∈ R_0`, and suppose the source heads at `j`, `d`, `k` are
`A + ν_i^+ E_0` and `B + ν_i^- E_0` (the references of the mate up to a multiple of `E_0`) and that the
paired sums of the source and of the mate agree at `j` and `k` (the Schur equality,
`pairedSumAt_of_profiles`).  Then the offsets satisfy `ν_i^+ + ν_i^- = λ_i^+ + λ_i^-`, and the paired edge
value of the source equals that of the references of the mate, with `c = 0`:

`edge_shift`: the edge block at references shifted by multiples of `E_0` differs from the unshifted one by
`a (E T (1 - Q) - E Z) + b (Z E - Q T E) - a b E T E`, and `E T E = 0` for `u ∈ R_0`.  With
`ν^- - λ^- = -(ν^+ - λ^+)` the remaining terms are `-(ν_k^+ - λ_k^+) E U_u` and `-(ν_j^+ - λ_j^+) V_u E`,
and `E U_u = 0` (skewness, `rho_U_zero`), `V_u E = 0` (`V_u e_0 = D u - D u = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

section Alg

variable {K : Type*} [Field K] {w : ℕ}

theorem edge_shift (Q Z T E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : K) :
    edgeBlock (Q + a • E) (Q + b • E) Z T =
      edgeBlock Q Q Z T + a • (E * T * (1 - Q) - E * Z) + b • (Z * E - Q * T * E) -
        (a * b) • (E * T * E) := by
  unfold edgeBlock
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_sub, smul_add,
    smul_smul]
  module

theorem E0_T_E0 {W : K⟦X⟧} {u : K⟦X⟧} (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    E0 w W * mulMat w u * E0 w W = 0 := by
  have h1 : (E0 w W * mulMat w u) *ᵥ e0 w = 0 := by
    rw [← Matrix.mulVec_mulVec, mulMat_mulVec_e0, E0_mulVec, rhoLin_apply, hu, zero_smul]
  rw [E0, Matrix.mul_vecMulVec]
  have : (E0 w W * mulMat w u) *ᵥ e0 w = 0 := h1
  rw [E0] at this
  rw [this]
  ext a b; simp [Matrix.vecMulVec_apply]

theorem V_E0 {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) :
    S.V u * E0 w W = 0 := by
  have h : S.V u *ᵥ e0 w = 0 := by
    rw [HeadSplit.V, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec_e0, mulMat_mulVec_e0,
      coeffVec_act, sub_self]
  rw [E0, Matrix.mul_vecMulVec, h]
  ext a b; simp [Matrix.vecMulVec_apply]

theorem E0_U {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) :
    E0 w W * S.U u = 0 := by
  rw [E0, Matrix.vecMulVec_mul]
  ext a b
  have h := rho_U_zero hW S u (Pi.single b 1)
  rw [Matrix.mulVec_single_one] at h
  simp only [Matrix.vecMulVec_apply, Matrix.zero_apply]
  have : (rhoRow w W ᵥ* S.U u) b = 0 := by
    rw [Matrix.vecMul, ← h]
    rfl
  rw [this, mul_zero]

end Alg

section Main

variable {K : Type*} [Field K] {w : ℕ}

/-- The offsets of the source heads match the corners of the mate in the sum. -/
theorem offsets_sum {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (i : ℕ)
    (Fp Fm : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : K)
    (hp : Fp = S.A + a • E0 w W) (hm : Fm = S.B + b • E0 w W)
    (hsum : Fp + Fm = S.Bp i + S.Bm i) : a + b = S.lamP i + S.lamM i := by
  have h := headSplit_pair_sum S i
  rw [← hsum, hp, hm] at h
  have h2 : (a + b) • E0 w W = (S.lamP i + S.lamM i) • E0 w W := by
    have h3 : S.A + a • E0 w W + (S.B + b • E0 w W) =
        S.A + S.B + (a + b) • E0 w W := by rw [add_smul]; abel
    rw [h3] at h
    have h4 : S.B = adj (gram w W) S.A := rfl
    rw [h4] at h
    have := add_left_cancel (a := S.A + adj (gram w W) S.A) h
    exact this
  have h5 := congrArg (fun N => corner N) h2
  simp only [corner_smul, corner_E0] at h5
  exact mul_right_cancel₀ hW h5

end Main

section Hsrc

variable {K : Type*} [Field K] {w : ℕ}

/-- **`hsrc` from the source heads being references of the mate, and the common paired sum.** -/
theorem hsrc_of_source_references {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ}
    (S : HeadSplit w W M) {u : K⟦X⟧} (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hFp : ∀ i, i = j ∨ i = d ∨ i = k → ∃ ν : K, Fp i = S.A + ν • E0 w W)
    (hFm : ∀ i, i = j ∨ i = d ∨ i = k → ∃ ν : K, Fm i = S.B + ν • E0 w W)
    (hsum : ∀ i, i = j ∨ i = k → Fp i + Fm i = S.Bp i + S.Bm i) :
    edgeBlockU (Fp k) (Fp j) (Fp d) u + edgeBlockU (Fm k) (Fm j) (Fm d) u =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) := by
  obtain ⟨aj, hAj⟩ := hFp j (Or.inl rfl)
  obtain ⟨ad, hAd⟩ := hFp d (Or.inr (Or.inl rfl))
  obtain ⟨ak, hAk⟩ := hFp k (Or.inr (Or.inr rfl))
  obtain ⟨bj, hBj⟩ := hFm j (Or.inl rfl)
  obtain ⟨bd, hBd⟩ := hFm d (Or.inr (Or.inl rfl))
  obtain ⟨bk, hBk⟩ := hFm k (Or.inr (Or.inr rfl))
  have sj := offsets_sum hW S j (Fp j) (Fm j) aj bj hAj hBj (hsum j (Or.inl rfl))
  have sk := offsets_sum hW S k (Fp k) (Fm k) ak bk hAk hBk (hsum k (Or.inr rfl))
  have hZ0 := E0_T_E0 (W := W) hu
  have hEU := E0_U hW S u
  have hVE := V_E0 S u
  have hactA : act (Fp d) u = act S.A u := by
    rw [hAd, act_add, act_E0_smul_zero _ u hu, add_zero]
  have hactB : act (Fm d) u = act S.B u := by
    rw [hBd, act_add, act_E0_smul_zero _ u hu, add_zero]
  unfold edgeBlockU
  rw [hactA, hactB, hAj, hAk, hBj, hBk, edge_shift, edge_shift, edge_shift, edge_shift, hZ0]
  -- the two obstructions
  have hU' : S.U u = mulMat w u * (S.A - S.B) +
      (mulMat w (act S.A u) - mulMat w (act S.B u)) := by
    simp only [HeadSplit.U, HeadSplit.D, act_sub, mulMat_sub]
  have hV' : S.V u = (S.A - S.B) * mulMat w u -
      (mulMat w (act S.A u) - mulMat w (act S.B u)) := by
    simp only [HeadSplit.V, HeadSplit.D, act_sub, mulMat_sub]
  have h1 : E0 w W * mulMat w u * (1 - S.A) - E0 w W * mulMat w (act S.A u) =
      E0 w W * mulMat w u * (1 - S.B) - E0 w W * mulMat w (act S.B u) := by
    have e : E0 w W * mulMat w u * (1 - S.A) - E0 w W * mulMat w (act S.A u) -
        (E0 w W * mulMat w u * (1 - S.B) - E0 w W * mulMat w (act S.B u)) =
        -(E0 w W * S.U u) := by
      rw [hU']
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [hEU, neg_zero] at e
    exact sub_eq_zero.mp e
  have h2 : mulMat w (act S.A u) * E0 w W - S.A * mulMat w u * E0 w W =
      mulMat w (act S.B u) * E0 w W - S.B * mulMat w u * E0 w W := by
    have e : mulMat w (act S.A u) * E0 w W - S.A * mulMat w u * E0 w W -
        (mulMat w (act S.B u) * E0 w W - S.B * mulMat w u * E0 w W) = -(S.V u * E0 w W) := by
      rw [hV']
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hVE, neg_zero] at e
    exact sub_eq_zero.mp e
  have eb : bk = S.lamP k + S.lamM k - ak := by linear_combination sk
  have ej : bj = S.lamP j + S.lamM j - aj := by linear_combination sj
  rw [eb, ej, h1, h2]
  module

end Hsrc

end SkewRestorationClock.Compensation
