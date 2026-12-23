/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsTrace.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsTransverse

/-!
# The trace identity along an edge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`): for `u ∈ R_0`, `T = M_u`, `ℬ(X, Y) = tr(T X T Y)`,
`L(X) = tr(T M_{(D + 2X_1)u} X)`, `b_i = ρ(u X_i u)`: tracing `eq:transverse` (`d = 1`) against `T`
and using `ℬ(X_i, D) = -ℬ(X_i, X_i)` from `eq:self`, for `ΔX = X_{j+1} - X_j`,

`ℬ(ΔX, ΔX) = L(ΔX) + δ_{j+1} (b_j + b_1) + δ_j (b_{j+1} - b_1)`.

The two signed terms are the ones `lem:neighbors` removes.  The hypotheses are the conclusions of
`self_identity`-type and `transverse_identity` statements: `eq:self` at `j` and `j + 1` and
`eq:transverse` with `d = 1`, each modulo `K E_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- `ℬ(X, Y) = tr(T X T Y)`. -/
noncomputable def bilinB (u : K⟦X⟧) (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : K :=
  (mulMat w u * (X * (mulMat w u * Y))).trace

theorem trace_comm_mulMat (u f : K⟦X⟧) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (mulMat w u * (X * mulMat w f)).trace = (mulMat w u * (mulMat w f * X)).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← mulMat_comm u f,
    Matrix.mul_assoc]

theorem bilinB_comm (u : K⟦X⟧) (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    bilinB u X Y = bilinB u Y X := by
  unfold bilinB
  have h1 : mulMat w u * (X * (mulMat w u * Y)) = (mulMat w u * X) * (mulMat w u * Y) := by
    simp only [Matrix.mul_assoc]
  have h2 : mulMat w u * (Y * (mulMat w u * X)) = (mulMat w u * Y) * (mulMat w u * X) := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.trace_mul_comm]

theorem trace_T_E0 {W : K⟦X⟧} (N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    (mulMat w u * (E0 w W * N)).trace = rhoRow w W ⬝ᵥ (N *ᵥ coeffVec w u) := by
  rw [E0, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, mulMat_mulVec_e0, Matrix.trace_vecMulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec]

theorem trace_T_mul_E0 {W : K⟦X⟧} (N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    (mulMat w u * (N * E0 w W)).trace = rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (N *ᵥ e0 w)) := by
  rw [E0, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, ← Matrix.mulVec_mulVec]

/-- The value `b_i = ρ(u X_i u)`. -/
noncomputable def bVal {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) (i : ℕ) : K :=
  rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (S.X i *ᵥ coeffVec w u))

theorem bilinB_sub_self (u : K⟦X⟧) (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    bilinB u (X - Y) (X - Y) = bilinB u X X - bilinB u X Y - bilinB u Y X + bilinB u Y Y := by
  simp only [bilinB, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  ring

/-- **The trace identity along an edge** (`prop:spanning`). -/
theorem trace_transverse [CharZero K] {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j : ℕ)
    (hsj : ∃ c : K, S.X j * S.U u + S.V u * S.X j + (2 : K) • (S.X j * mulMat w u * S.X j) =
      c • E0 w W)
    (hsk : ∃ c : K, S.X (j + 1) * S.U u + S.V u * S.X (j + 1) +
      (2 : K) • (S.X (j + 1) * mulMat w u * S.X (j + 1)) = c • E0 w W)
    (ht : ∃ c : K, S.X (j + 1) * S.U u + S.V u * S.X j +
      (2 : K) • (S.X (j + 1) * mulMat w u * S.X j) +
      (S.D * mulMat w (act (S.X 1) u) - mulMat w (act (S.X 1) u) * S.D) +
      (2 : K) • (S.X (j + 1) * mulMat w (act (S.X 1) u)) -
      (2 : K) • (mulMat w (act (S.X 1) u) * S.X j) +
      S.delta (j + 1) • (E0 w W * (mulMat w u * S.X j + mulMat w (act (S.X 1) u))) +
      S.delta j • ((S.X (j + 1) * mulMat w u - mulMat w (act (S.X 1) u)) * E0 w W) =
      c • E0 w W) :
    bilinB u (S.X (j + 1) - S.X j) (S.X (j + 1) - S.X j) =
      (mulMat w u * (mulMat w (act (S.D + (2 : K) • S.X 1) u) * (S.X (j + 1) - S.X j))).trace +
        S.delta (j + 1) * (bVal S u j + bVal S u 1) +
        S.delta j * (bVal S u (j + 1) - bVal S u 1) := by
  obtain ⟨c1, h1⟩ := hsj
  obtain ⟨c2, h2⟩ := hsk
  obtain ⟨c3, h3⟩ := ht
  have tr := fun {N N' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (h : N = N') =>
    congrArg (fun Q => (mulMat w u * Q).trace) h
  have e1 := tr h1
  have e2 := tr h2
  have e3 := tr h3
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.mul_assoc, HeadSplit.U, HeadSplit.V,
    smul_eq_mul] at e1 e2 e3
  have hy : coeffVec w (act (S.X 1) u) = S.X 1 *ᵥ coeffVec w u := coeffVec_act _ _
  have hTE : (mulMat w u * E0 w W).trace = 0 := by
    have := trace_T_E0 (W := W) (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) u
    rw [Matrix.mul_one, Matrix.one_mulVec] at this
    rw [this]; exact hu
  have hb1 : rhoRow w W ⬝ᵥ (mulMat w (act (S.X 1) u) *ᵥ coeffVec w u) = bVal S u 1 := by
    rw [mulMat_mulVec, bVal, ← hy, mulMat_mulVec, mul_comm]
  have l1 : ∀ i, (mulMat w u * (E0 w W * (mulMat w u * S.X i))).trace = bVal S u i := by
    intro i; rw [trace_T_E0, bVal, ← Matrix.mulVec_mulVec]
  have l2 : (mulMat w u * (E0 w W * mulMat w (act (S.X 1) u))).trace = bVal S u 1 := by
    rw [trace_T_E0, hb1]
  have l3 : ∀ i, (mulMat w u * (S.X i * (mulMat w u * E0 w W))).trace = bVal S u i := by
    intro i
    rw [← Matrix.mul_assoc (S.X i), trace_T_mul_E0, ← Matrix.mulVec_mulVec (e0 w) (S.X i),
      mulMat_mulVec_e0 u, bVal]
  have l4 : (mulMat w u * (mulMat w (act (S.X 1) u) * E0 w W)).trace = bVal S u 1 := by
    rw [trace_T_mul_E0, mulMat_mulVec_e0, hy, bVal]
  rw [hTE, mul_zero] at e1 e2 e3
  rw [l1, l2, l3, l4] at e3
  set T := mulMat w u with hT
  set Md := mulMat w (act S.D u) with hMd
  set My := mulMat w (act (S.X 1) u) with hMy
  have q1 : ∀ X : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      (T * (S.D * (T * X))).trace = (T * (X * (T * S.D))).trace := fun X => bilinB_comm u S.D X
  have q2 : ∀ X : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      (T * (X * Md)).trace = (T * (Md * X)).trace := fun X => trace_comm_mulMat u _ X
  have q3 : ∀ X : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      (T * (X * My)).trace = (T * (My * X)).trace := fun X => trace_comm_mulMat u _ X
  have q4 : (T * (S.D * My)).trace = (T * (My * S.D)).trace := q3 S.D
  have hSj : (T * (S.X j * (T * S.D))).trace + (T * (S.X j * (T * S.X j))).trace = 0 := by
    linear_combination (1 / 2 : K) * e1 - (1 / 2 : K) * q1 (S.X j) - (1 / 2 : K) * q2 (S.X j)
  have hSk : (T * (S.X (j + 1) * (T * S.D))).trace +
      (T * (S.X (j + 1) * (T * S.X (j + 1)))).trace = 0 := by
    linear_combination (1 / 2 : K) * e2 - (1 / 2 : K) * q1 (S.X (j + 1)) -
      (1 / 2 : K) * q2 (S.X (j + 1))
  have hsym : bilinB u (S.X j) (S.X (j + 1)) = bilinB u (S.X (j + 1)) (S.X j) := bilinB_comm u _ _
  have hL : mulMat w (act (S.D + (2 : K) • S.X 1) u) = Md + (2 : K) • My := by
    rw [act_add, act_smul, mulMat_add, mulMat_smul]
  rw [bilinB_sub_self, hsym, hL]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  simp only [bilinB, ← hT]
  linear_combination (-1 : K) * e3 + hSk + hSj + q2 (S.X (j + 1)) + q1 (S.X j) +
    (2 : K) * q3 (S.X (j + 1)) + q4

end SkewRestorationClock.Operators
