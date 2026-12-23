/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Heads.lean (prime occurrences)
import SkewRestorationClock.Operators.Truncated
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The commutator identity of an internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:enter`, `eq:comm`).

On `R = K[z]/z^(w+1)` (vectors `Fin (w+1) → K` through `coeffVec`) a matrix `B` acts on a series
by `act B u` (the series with coefficient vector `B (coeffVec u)`).  For the two readings
`σ = ±` let `N^σ = B^σ - A^σ = e f_σ + σ X` (`e = 1`, `f_σ` a row vector).  The entering derivative
of the head in reading `σ` is
`Q^σ(u) = (B^σ M_u - M_{B^σ u}) N^σ - [B^σ, M_{N^σ u}]`.
If `Q^+(u) + Q^-(u) = 0` (the common value of the paired identity on the mate and the source, where
`X = 0`), then with `D = B^+ - B^-` the identity
`[D, M_{Xx}] u = [D, M_{Xu}] x` holds (`comm_identity`).  The paired identity itself is a hypothesis
here: it is the content of `lem:paired` and `eq:edge` for the mate and the source.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- The action of a matrix on a series modulo `z^(w+1)`. -/
noncomputable def act (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) : K⟦X⟧ :=
  ofVec w (B *ᵥ coeffVec w u)

@[simp]
theorem coeffVec_act (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    coeffVec w (act B u) = B *ᵥ coeffVec w u := by
  simp [act]

theorem act_add (B C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    act (B + C) u = act B u + act C u := by
  ext n
  by_cases h : n < w + 1
  · simp [act, coeff_ofVec_of_lt _ h, Matrix.add_mulVec]
  · simp [act, coeff_ofVec_of_not_lt _ h]

theorem act_sub (B C : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    act (B - C) u = act B u - act C u := by
  ext n
  by_cases h : n < w + 1
  · simp [act, coeff_ofVec_of_lt _ h, Matrix.sub_mulVec]
  · simp [act, coeff_ofVec_of_not_lt _ h]

/-- The entering derivative `(B M_u - M_{B u}) N - [B, M_{N u}]` of a head with difference
`N = B - A`. -/
noncomputable def entering (B N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  (B * mulMat w u - mulMat w (act B u)) * N - (B * mulMat w (act N u) - mulMat w (act N u) * B)

theorem mulMat_smul (c : K) (g : K⟦X⟧) : mulMat w (c • g) = c • mulMat w g := by
  ext i j
  simp only [mulMat_apply, Matrix.smul_apply, smul_eq_mul, map_smul]
  split_ifs <;> simp

theorem act_smul (c : K) (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    act (c • B) u = c • act B u := by
  ext n
  by_cases h : n < w + 1
  · simp [act, coeff_ofVec_of_lt _ h, Matrix.smul_mulVec]
  · simp [act, coeff_ofVec_of_not_lt _ h]

theorem act_vecMulVec_one (f : Fin (w + 1) → K) (u : K⟦X⟧) :
    mulMat w (act (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f) u) =
      (f ⬝ᵥ coeffVec w u) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
  have h1 : act (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f) u =
      (f ⬝ᵥ coeffVec w u) • (1 : K⟦X⟧) := by
    ext n
    by_cases h : n < w + 1
    · simp only [act, coeff_ofVec_of_lt _ h, Matrix.vecMulVec_mulVec, map_smul, coeff_one]
      simp [coeffVec, coeff_one]
    · have hn : n ≠ 0 := by omega
      simp [act, coeff_ofVec_of_not_lt _ h, coeff_one, hn]
  rw [h1, mulMat_smul, mulMat_one]

theorem mulMat_act_mulVec_one (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    (B * mulMat w u - mulMat w (act B u)) *ᵥ coeffVec w (1 : K⟦X⟧) = 0 := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec, mulMat_mulVec, mul_one, mul_one,
    coeffVec_act, sub_self]

/-- Removing the first-row part of `N`: `entering B (e f + σ X) u = σ · entering B X u`. -/
theorem entering_split (B X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (f : Fin (w + 1) → K) (σ : K)
    (u : K⟦X⟧) :
    entering B (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + σ • X) u = σ • entering B X u := by
  unfold entering
  rw [act_add, act_smul, mulMat_add, mulMat_smul, act_vecMulVec_one, Matrix.mul_add,
    Matrix.mul_vecMulVec, mulMat_act_mulVec_one]
  have h0 : Matrix.vecMulVec (0 : Fin (w + 1) → K) f = 0 := by ext; simp [Matrix.vecMulVec]
  rw [h0]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, smul_sub, zero_add]
  abel

/-- The entering derivative with the first-row part removed. -/
theorem entering_diff (Bp Bm X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧)
    (h : entering Bp X u - entering Bm X u = 0) :
    ((Bp - Bm) * mulMat w u - mulMat w (act (Bp - Bm) u)) * X =
      (Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm) := by
  unfold entering at h
  rw [sub_eq_zero] at h
  rw [act_sub, mulMat_sub]
  simp only [Matrix.sub_mul, Matrix.mul_sub] at h ⊢
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at h
  rw [← h]
  abel

/-- **`eq:comm`**: `[D, M_{Xx}] u = [D, M_{Xu}] x`, from the vanishing of the paired entering
derivative `Q^+ + Q^-`. -/
theorem comm_identity (Bp Bm Ap Am X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (fp fm : Fin (w + 1) → K)
    (hp : Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fp + (1 : K) • X)
    (hm : Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fm + (-1 : K) • X)
    (hpair : ∀ u : K⟦X⟧, entering Bp (Bp - Ap) u + entering Bm (Bm - Am) u = 0)
    (u x : K⟦X⟧) :
    ((Bp - Bm) * mulMat w (act X x) - mulMat w (act X x) * (Bp - Bm)) *ᵥ coeffVec w u =
      ((Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm)) *ᵥ coeffVec w x := by
  have key : ∀ u : K⟦X⟧, ((Bp - Bm) * mulMat w u - mulMat w (act (Bp - Bm) u)) * X =
      (Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm) := by
    intro u
    apply entering_diff
    have h := hpair u
    rw [hp, hm, entering_split, entering_split] at h
    simpa [sub_eq_add_neg] using h
  rw [← key x, ← Matrix.mulVec_mulVec, ← coeffVec_act X u, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← coeffVec_act (Bp - Bm) x, mulMat_mulVec, mulMat_mulVec, mulMat_mulVec, mulMat_mulVec,
    mul_comm x (act X u), mul_comm (act (Bp - Bm) x) (act X u)]

end SkewRestorationClock.Operators
