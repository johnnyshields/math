/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2RealSelf.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.RunKernel
import SkewRestorationClock.Operators.HeadsSelf

/-!
# The exact self identity from its form modulo `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `eq:real-self`): "At every unreturned doubly free pair the exact self identity
is `X_i U_u + V_u X_i + 2 X_i M_u X_i = 0` (`u ∈ R`)", from the identity modulo `K E_0` of
`eq:self` and the zero corner `X_i[0,w] = 0`.

Write `Φ(u) = X U_u + V_u X + 2 X M_u X` and suppose `Φ(u) ∈ K E_0` for every `u`.  The entry
`(0, w)` of `Φ(u)` is `c(u) W(0)` for `Φ(u) = c(u) E_0`.  For `u = z^w` the matrix `M_u` is the unit
`e_w e_0^t`, and the entry `(0, w)` of `Φ(z^w)` consists of products with the corner of `X` and of
the commutator `[X, M_{D z^w}]`, so it vanishes: `Φ(z^w) = 0`.  For general `u` the same expansion
gives `Φ(u)_{0,w} = tr (Φ(z^w) M_u)`, so `c(u) W(0) = 0`.  Neither the skewness of `D` nor any
property of `X` beyond the zero corner enters.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- `M_{z^w}` is the matrix unit with a single `1` at the position `(w, 0)`. -/
theorem mulMat_X_pow_last_apply (a b : Fin (w + 1)) :
    mulMat w ((X : K⟦X⟧) ^ w) a b = if a = Fin.last w ∧ b = 0 then 1 else 0 := by
  rw [mulMat_apply, coeff_X_pow]
  have ha := a.2
  have hb := b.2
  have e1 : a = Fin.last w ↔ (a : ℕ) = w := by
    rw [Fin.ext_iff, Fin.val_last]
  have e2 : b = 0 ↔ (b : ℕ) = 0 := by
    rw [Fin.ext_iff, Fin.val_zero]
  by_cases h : (b : ℕ) ≤ a ∧ (a : ℕ) - b = w
  · have h1 : (a : ℕ) = w := by omega
    have h2 : (b : ℕ) = 0 := by omega
    have hc : a = Fin.last w ∧ b = 0 := ⟨e1.mpr h1, e2.mpr h2⟩
    simp only [h.1, h.2, ↓reduceIte]
    simp only [hc, and_self, ↓reduceIte]
  · have hc : ¬ (a = Fin.last w ∧ b = 0) := by
      rintro ⟨h1, h2⟩
      exact h ⟨by rw [Fin.ext_iff, Fin.val_zero] at h2; rw [h2]; omega,
        by rw [Fin.ext_iff, Fin.val_last] at h1; rw [Fin.ext_iff, Fin.val_zero] at h2; omega⟩
    by_cases hle : (b : ℕ) ≤ a
    · have h3 : (a : ℕ) - b ≠ w := fun e => h ⟨hle, e⟩
      simp only [hle, ↓reduceIte, h3, hc]
    · simp only [hle, ↓reduceIte, hc]

theorem mw_mul_apply (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : Fin (w + 1)) :
    (mulMat w ((X : K⟦X⟧) ^ w) * Q) a b = if a = Fin.last w then Q 0 b else 0 := by
  simp only [Matrix.mul_apply, mulMat_X_pow_last_apply]
  by_cases ha : a = Fin.last w
  · rw [Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [ha]
    · intro c _ hc; simp [hc]
    · simp
  · simp [ha]

theorem mul_mw_apply (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : Fin (w + 1)) :
    (Q * mulMat w ((X : K⟦X⟧) ^ w)) a b = if b = 0 then Q a (Fin.last w) else 0 := by
  simp only [Matrix.mul_apply, mulMat_X_pow_last_apply]
  by_cases hb : b = 0
  · rw [Finset.sum_eq_single (Fin.last w)]
    · simp [hb]
    · intro c _ hc; simp [hc]
    · simp
  · simp [hb]

theorem mw_trace (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix.trace (mulMat w ((X : K⟦X⟧) ^ w) * Q) = Q 0 (Fin.last w) := by
  simp only [Matrix.trace, Matrix.diag_apply, mw_mul_apply]
  rw [Finset.sum_eq_single (Fin.last w)]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem mul_mw_mul_apply (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (A * mulMat w ((X : K⟦X⟧) ^ w) * B) 0 (Fin.last w) = A 0 (Fin.last w) * B 0 (Fin.last w) := by
  rw [Matrix.mul_apply]
  simp_rw [mul_mw_apply]
  rw [Finset.sum_eq_single (0 : Fin (w + 1))]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem mulMat_lower_entry (q : K⟦X⟧) {x y : Fin (w + 1)} (h : x < y) : mulMat w q x y = 0 := by
  simp [mulMat_apply, not_le.mpr h]

/-- The commutator of `X` with a multiplication matrix has zero entry `(0, w)` when `X` has zero
corner. -/
theorem comm_mulMat_corner (X' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hX : X' 0 (Fin.last w) = 0)
    (q : K⟦X⟧) : (X' * mulMat w q - mulMat w q * X') 0 (Fin.last w) = 0 := by
  have h1 : (X' * mulMat w q) 0 (Fin.last w) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = Fin.last w
    · subst hc; rw [hX, zero_mul]
    · have : c < Fin.last w := lt_of_le_of_ne (Fin.le_last c) hc
      rw [mulMat_lower_entry q this, mul_zero]
  have h2 : (mulMat w q * X') 0 (Fin.last w) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = 0
    · subst hc; rw [hX, mul_zero]
    · have : (0 : Fin (w + 1)) < c := Fin.pos_iff_ne_zero.mpr hc
      rw [mulMat_lower_entry q this, zero_mul]
  rw [Matrix.sub_apply, h1, h2, sub_zero]

/-- The part of `Φ(u)_{0,w}` that survives the zero corner: for every `u`,
`Φ(u)_{0,w} = (X M_u D + D M_u X + 2 X M_u X)_{0,w}`. -/
theorem entry_eq_of_corner {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hcorner : Q 0 (Fin.last w) = 0) (u : K⟦X⟧) :
    (Q * S.U u + S.V u * Q + (2 : K) • (Q * mulMat w u * Q)) 0 (Fin.last w) =
      (Q * mulMat w u * S.D + S.D * mulMat w u * Q + (2 : K) • (Q * mulMat w u * Q)) 0
        (Fin.last w) := by
  have hcomm := comm_mulMat_corner Q hcorner (act S.D u)
  have hexp : Q * S.U u + S.V u * Q + (2 : K) • (Q * mulMat w u * Q) =
      (Q * mulMat w u * S.D + S.D * mulMat w u * Q + (2 : K) • (Q * mulMat w u * Q)) +
        (Q * mulMat w (act S.D u) - mulMat w (act S.D u) * Q) := by
    simp only [HeadSplit.U, HeadSplit.V, mul_add, sub_mul, mul_assoc]
    abel
  rw [hexp, Matrix.add_apply, hcomm, add_zero]

/-- **The trace formula.**  For every `u`, with `Φ(z^w)` the left side of the self identity at
`u = z^w`, `tr (Φ(z^w) M_u) = Φ(u)_{0,w}`. -/
theorem trace_Phi_top {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hcorner : Q 0 (Fin.last w) = 0) (u : K⟦X⟧) :
    Matrix.trace ((Q * S.U ((X : K⟦X⟧) ^ w) + S.V ((X : K⟦X⟧) ^ w) * Q +
        (2 : K) • (Q * mulMat w ((X : K⟦X⟧) ^ w) * Q)) * mulMat w u) =
      (Q * S.U u + S.V u * Q + (2 : K) • (Q * mulMat w u * Q)) 0 (Fin.last w) := by
  rw [entry_eq_of_corner S Q hcorner u]
  set Mw := mulMat w ((X : K⟦X⟧) ^ w) with hMw
  set Mq := mulMat w (act S.D ((X : K⟦X⟧) ^ w)) with hMq
  set Mu := mulMat w u with hMu
  have hcomm : Mq * Mu = Mu * Mq := by
    rw [hMq, hMu, ← mulMat_mul, ← mulMat_mul, mul_comm]
  have e : (Q * S.U ((X : K⟦X⟧) ^ w) + S.V ((X : K⟦X⟧) ^ w) * Q + (2 : K) • (Q * Mw * Q)) * Mu =
      (Q * Mw * S.D * Mu) + (Q * Mq * Mu) + (S.D * Mw * Q * Mu) - (Mq * Q * Mu) +
        (2 : K) • (Q * Mw * Q * Mu) := by
    simp only [HeadSplit.U, HeadSplit.V, mul_add, add_mul, sub_mul, Matrix.smul_mul,
      mul_assoc]
    abel
  have t1 : Matrix.trace (Q * Mw * S.D * Mu) = (S.D * Mu * Q) 0 (Fin.last w) := by
    calc Matrix.trace (Q * Mw * S.D * Mu) = Matrix.trace (Q * (Mw * (S.D * Mu))) := by
          simp only [mul_assoc]
      _ = Matrix.trace ((Mw * (S.D * Mu)) * Q) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Mw * (S.D * Mu * Q)) := by simp only [mul_assoc]
      _ = _ := mw_trace _
  have t2 : Matrix.trace (S.D * Mw * Q * Mu) = (Q * Mu * S.D) 0 (Fin.last w) := by
    calc Matrix.trace (S.D * Mw * Q * Mu) = Matrix.trace (S.D * (Mw * (Q * Mu))) := by
          simp only [mul_assoc]
      _ = Matrix.trace ((Mw * (Q * Mu)) * S.D) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Mw * (Q * Mu * S.D)) := by simp only [mul_assoc]
      _ = _ := mw_trace _
  have t3 : Matrix.trace (Q * Mw * Q * Mu) = (Q * Mu * Q) 0 (Fin.last w) := by
    calc Matrix.trace (Q * Mw * Q * Mu) = Matrix.trace (Q * (Mw * (Q * Mu))) := by
          simp only [mul_assoc]
      _ = Matrix.trace ((Mw * (Q * Mu)) * Q) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Mw * (Q * Mu * Q)) := by simp only [mul_assoc]
      _ = _ := mw_trace _
  have t4 : Matrix.trace (Q * Mq * Mu) = Matrix.trace (Mq * Q * Mu) := by
    calc Matrix.trace (Q * Mq * Mu) = Matrix.trace (Q * (Mq * Mu)) := by simp only [mul_assoc]
      _ = Matrix.trace (Q * (Mu * Mq)) := by rw [hcomm]
      _ = Matrix.trace ((Q * Mu) * Mq) := by simp only [mul_assoc]
      _ = Matrix.trace (Mq * (Q * Mu)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Mq * Q * Mu) := by simp only [mul_assoc]
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    t1, t2, t3, t4]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **`eq:real-self`.**  If the self identity holds modulo `K E_0` for every `u` and the corner of
`X` is zero, it holds exactly. -/
theorem real_self_exact {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hcorner : Q 0 (Fin.last w) = 0)
    (hmod : ∀ u : K⟦X⟧, ∃ c : K,
      Q * S.U u + S.V u * Q + (2 : K) • (Q * mulMat w u * Q) = c • E0 w W) (u : K⟦X⟧) :
    Q * S.U u + S.V u * Q + (2 : K) • (Q * mulMat w u * Q) = 0 := by
  have hE : (E0 w W) 0 (Fin.last w) = constantCoeff W := corner_E0 (w := w) W
  -- `Φ(z^w)_{0,w} = 0`
  obtain ⟨cw, hcw⟩ := hmod ((X : K⟦X⟧) ^ w)
  have hΦw : (Q * S.U ((X : K⟦X⟧) ^ w) + S.V ((X : K⟦X⟧) ^ w) * Q +
      (2 : K) • (Q * mulMat w ((X : K⟦X⟧) ^ w) * Q)) 0 (Fin.last w) = 0 := by
    rw [entry_eq_of_corner S Q hcorner]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_mw_mul_apply, hcorner,
      mul_zero, zero_mul, add_zero]
  have hcw0 : cw = 0 := by
    rw [hcw, Matrix.smul_apply, hE, smul_eq_mul] at hΦw
    exact (mul_eq_zero.mp hΦw).resolve_right hW
  rw [hcw0, zero_smul] at hcw
  obtain ⟨c, hc⟩ := hmod u
  have h1 := trace_Phi_top S Q hcorner u
  rw [hcw, Matrix.zero_mul, Matrix.trace_zero, hc, Matrix.smul_apply, hE, smul_eq_mul] at h1
  have hc0 : c = 0 := (mul_eq_zero.mp h1.symm).resolve_right hW
  rw [hc, hc0, zero_smul]

/-- **`eq:real-self` from `eq:self`.**  The hypothesis `H` is for every driver `u` in
`R = K[z]/z^{w+1}` with a derivation `D` chosen per `u` (the paper's `D_u`; see `SelfLowInputs`).
At a doubly nonspanning index `i` the hypotheses of `self_identity` (the low derivatives of the
actual and reference heads modulo `K E_0`, and the first row difference of `D u`), supplied for
every `u`, give the exact identity for `X_i` by the zero corner. -/
theorem real_self_of_hyps {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (i : ℕ) (hP0 : S.lamP i = 0) (hM0 : S.lamM i = 0)
    (H : ∀ u : K⟦X⟧, ∃ D : Derivation ℤ K K, ∃ Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      (∃ c : K, matD D (S.Bp i) = S.Bp i * mulMat w u * (1 - S.Bp i) +
        (mulMat w (act Ap u) * S.Bp i - S.Bp i * mulMat w (act Ap u)) + c • E0 w W) ∧
      (∃ c : K, matD D (S.Bm i) = S.Bm i * mulMat w u * (1 - S.Bm i) +
        (mulMat w (act Am u) * S.Bm i - S.Bm i * mulMat w (act Am u)) + c • E0 w W) ∧
      (∃ c : K, matD D S.A = S.A * mulMat w u * (1 - S.A) +
        (mulMat w (act Ap u) * S.A - S.A * mulMat w (act Ap u)) + c • E0 w W) ∧
      (∃ c : K, matD D S.B = S.B * mulMat w u * (1 - S.B) +
        (mulMat w (act Am u) * S.B - S.B * mulMat w (act Am u)) + c • E0 w W) ∧
      (∃ s : K, act S.D u = act Ap u - act Am u + s • (1 : K⟦X⟧)))
    (u : K⟦X⟧) :
    S.X i * S.U u + S.V u * S.X i + (2 : K) • (S.X i * mulMat w u * S.X i) = 0 := by
  refine real_self_exact hW S (S.X i) (S.corner_X i) (fun v => ?_) u
  obtain ⟨D, Ap, Am, h1, h2, h3, h4, h5⟩ := H v
  exact self_identity S D v Ap Am i hP0 hM0 h1 h2 h3 h4 h5

end SkewRestorationClock.Compensation
