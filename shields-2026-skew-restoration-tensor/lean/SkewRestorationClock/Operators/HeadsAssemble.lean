/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsAssemble.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.HeadsSpanning
import SkewRestorationClock.Operators.HeadsFirstEdge

/-!
# Assembly of `prop:spanning`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`): the trace identity along every edge, the first edge from the
first-edge identity, the last edge by adjunction (`X_{M-1} = -X_1^*`), and the telescoped sum of
squares.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem trace_adj {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (adj (gram w W) A).trace = A.trace := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  unfold adj
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul,
    Matrix.trace_transpose]

/-- `ℬ(Y^*, Y^*) = ℬ(Y, Y)`. -/
theorem bilinB_adj {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (u : K⟦X⟧)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    bilinB u (adj (gram w W) Y) (adj (gram w W) Y) = bilinB u Y Y := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  have hT := adj_mulMat hGu u
  rw [bilinB_self_eq_trace, bilinB_self_eq_trace]
  rw [← trace_adj hW (mulMat w u * Y * (mulMat w u * Y))]
  rw [adj_mul hGu, adj_mul hGu, hT]
  rw [Matrix.trace_mul_comm]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The additive functional `Λ(Y) = tr(T M_{(D + 2 X_1) u} Y)`. -/
noncomputable def lamFun {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K →+ K :=
  AddMonoidHom.mk' (fun Y => (mulMat w u * (mulMat w (act (S.D + (2 : K) • S.X 1) u) * Y)).trace)
    (by intro Y Z; simp [Matrix.mul_add, Matrix.trace_add])

theorem lamFun_apply {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    lamFun S u Y =
      (mulMat w u * (mulMat w (act (S.D + (2 : K) • S.X 1) u) * Y)).trace := rfl

/-- `eq:self` traced against `T`: `ℬ(X_i, D) + ℬ(X_i, X_i) = 0`. -/
theorem bilinB_D_add_self [CharZero K] {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (i : ℕ)
    (h : ∃ c : K, S.X i * S.U u + S.V u * S.X i + (2 : K) • (S.X i * mulMat w u * S.X i) =
      c • E0 w W) :
    bilinB u (S.X i) S.D + bilinB u (S.X i) (S.X i) = 0 := by
  obtain ⟨c, h1⟩ := h
  have e1 := congrArg (fun Q => (mulMat w u * Q).trace) h1
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.mul_assoc, HeadSplit.U, HeadSplit.V,
    smul_eq_mul] at e1
  have hTE : (mulMat w u * E0 w W).trace = 0 := by
    have := trace_T_E0 (W := W) (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) u
    rw [Matrix.mul_one, Matrix.one_mulVec] at this
    rw [this]; exact hu
  rw [hTE, mul_zero] at e1
  have q1 : (mulMat w u * (S.D * (mulMat w u * S.X i))).trace =
      (mulMat w u * (S.X i * (mulMat w u * S.D))).trace := bilinB_comm u S.D (S.X i)
  have q2 : (mulMat w u * (S.X i * mulMat w (act S.D u))).trace =
      (mulMat w u * (mulMat w (act S.D u) * S.X i)).trace := trace_comm_mulMat u _ _
  unfold bilinB
  linear_combination (1 / 2 : K) * e1 - (1 / 2 : K) * q1 - (1 / 2 : K) * q2

/-- The first edge: `ℬ(X_1, X_1) = Λ(X_1)`. -/
theorem trace_first_edge [CharZero K] {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0)
    (hselfAll : ∀ x : K⟦X⟧, ∃ c : K, S.X 1 * S.U x + S.V x * S.X 1 +
      (2 : K) • (S.X 1 * mulMat w x * S.X 1) = c • E0 w W) :
    bilinB u (S.X 1) (S.X 1) = lamFun S u (S.X 1) := by
  have F := first_edge_identity S 1 u hu hselfAll
  have hS := bilinB_D_add_self S u hu 1 (hselfAll u)
  have e := congrArg (fun Q => (mulMat w u * Q).trace) F
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.mul_assoc, HeadSplit.U, smul_eq_mul, Matrix.mul_zero,
    Matrix.trace_zero] at e
  have q2 : (mulMat w u * (S.X 1 * mulMat w (act S.D u))).trace =
      (mulMat w u * (mulMat w (act S.D u) * S.X 1)).trace := trace_comm_mulMat u _ _
  have q3 : (mulMat w u * (S.X 1 * mulMat w (act (S.X 1) u))).trace =
      (mulMat w u * (mulMat w (act (S.X 1) u) * S.X 1)).trace := trace_comm_mulMat u _ _
  have q4 : (mulMat w u * (S.D * mulMat w (act (S.X 1) u))).trace =
      (mulMat w u * (mulMat w (act (S.X 1) u) * S.D)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← mulMat_comm]
    simp only [Matrix.mul_assoc]
  rw [lamFun_apply, act_add, act_smul, mulMat_add, mulMat_smul]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  unfold bilinB at hS ⊢
  linear_combination hS - e + q2 + 2 * q3 + q4

theorem lamFun_adj {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    lamFun S u (adj (gram w W) Y) = lamFun S u Y := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  rw [lamFun_apply, lamFun_apply]
  set N := mulMat w (act (S.D + (2 : K) • S.X 1) u) with hN
  have hT := adj_mulMat hGu u
  have hN' := adj_mulMat hGu (act (S.D + (2 : K) • S.X 1) u)
  rw [← hN] at hN'
  have : mulMat w u * (N * adj (gram w W) Y) = adj (gram w W) (Y * (N * mulMat w u)) := by
    rw [adj_mul hGu, adj_mul hGu, hT, hN']
    simp only [Matrix.mul_assoc]
  have hc : N * mulMat w u = mulMat w u * N := by rw [hN]; exact mulMat_comm _ _
  rw [this, trace_adj hW, Matrix.trace_mul_comm, hc, Matrix.mul_assoc]

/-- **`prop:spanning`, assembled.**  The diagonal of every `T ΔX_j` is zero, from the self identity
at every internal index, the transverse identity along every internal edge, the vanishing of the two
signed terms (`lem:neighbors`), the first edge, the reflection `X_{M-1} = -X_1^*`, and the
triangularity of `T ΔX_j`. -/
theorem prop_spanning_assembled [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (h0 : S.X 0 = 0) (hM : S.X M = 0)
    (hrefl : 1 ≤ M → S.X (M - 1) = -adj (gram w W) (S.X 1))
    (hselfAll : ∀ x : K⟦X⟧, ∃ c : K, S.X 1 * S.U x + S.V x * S.X 1 +
      (2 : K) • (S.X 1 * mulMat w x * S.X 1) = c • E0 w W)
    (hself : ∀ i, 1 ≤ i → i < M → ∃ c : K, S.X i * S.U u + S.V u * S.X i +
      (2 : K) • (S.X i * mulMat w u * S.X i) = c • E0 w W)
    (htrans : ∀ j, 1 ≤ j → j + 1 < M → ∃ c : K, S.X (j + 1) * S.U u + S.V u * S.X j +
      (2 : K) • (S.X (j + 1) * mulMat w u * S.X j) +
      (S.D * mulMat w (act (S.X 1) u) - mulMat w (act (S.X 1) u) * S.D) +
      (2 : K) • (S.X (j + 1) * mulMat w (act (S.X 1) u)) -
      (2 : K) • (mulMat w (act (S.X 1) u) * S.X j) +
      S.delta (j + 1) • (E0 w W * (mulMat w u * S.X j + mulMat w (act (S.X 1) u))) +
      S.delta j • ((S.X (j + 1) * mulMat w u - mulMat w (act (S.X 1) u)) * E0 w W) =
      c • E0 w W)
    (hnb : ∀ j, 1 ≤ j → j + 1 < M →
      S.delta (j + 1) * (bVal S u j + bVal S u 1) +
        S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0)
    (htri : ∀ j < M, ∀ a b : Fin (w + 1), a < b → (mulMat w u * (S.X (j + 1) - S.X j)) a b = 0) :
    ∀ j < M, ∀ i, (mulMat w u * (S.X (j + 1) - S.X j)) i i = 0 := by
  have hfirst := trace_first_edge S u hu hselfAll
  refine spanning_diagonal_zero u S.X M (lamFun S u) h0 hM ?_ htri
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    rw [h0, sub_zero]; exact hfirst
  by_cases hint : j + 1 < M
  · have ht := trace_transverse S u hu j (hself j (Nat.one_le_iff_ne_zero.mpr hj0) (by omega))
      (hself (j + 1) (by omega) hint) (htrans j (Nat.one_le_iff_ne_zero.mpr hj0) hint)
    rw [ht, add_assoc, hnb j (Nat.one_le_iff_ne_zero.mpr hj0) hint, add_zero, lamFun_apply]
  · have hjM : j = M - 1 := by omega
    have hX : S.X (j + 1) - S.X j = adj (gram w W) (S.X 1) := by
      have : j + 1 = M := by omega
      rw [this, hM, hjM, hrefl (by omega)]; simp
    rw [hX, bilinB_adj hW, lamFun_adj hW]
    exact hfirst

end SkewRestorationClock.Operators
