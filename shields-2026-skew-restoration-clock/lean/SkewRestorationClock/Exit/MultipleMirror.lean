/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The mirror of a run: the entering equation gives the exit equation

On a low--low run the normalized differences `X_j` satisfy the adjacent equation
`X_{j+1} U + V_0 X_j + 2 X_{j+1} T X_j = 0` with `U = T D_0 + Ω`, `V_0 = D_0 T - Ω`.  The weighted
transpose `Ψ(V) = (G C)^{-1} 𝒥 Vᵀ 𝒥 (G C)` is an anti-automorphism that fixes the shifts and `Ω`,
negates `D_0`, and sends `X_j` to `-X_{n-j}`.  Applying it to the adjacent equation at `j` gives the
adjacent equation at `n - 1 - j`: the entering equation of the mirrored run is the outgoing equation
of the run.  This is the algebra of the mirror; the weighted transpose itself is an input.
-/

open scoped Matrix

namespace SkewRestorationClock

section Mirror

variable {R : Type*} [CommRing R] {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) R

/-- The adjacent equation of a run. -/
def runEdge (T D₀ Ω A B : Mat) : Mat :=
  A * (T * D₀ + Ω) + (D₀ * T - Ω) * B + 2 • (A * T * B)

/-- **The mirror of the adjacent equation.**  An additive anti-multiplicative map fixing `T` and
`Ω`, negating `D₀`, and sending `X j` to `-X (n - j)` turns the adjacent equation at `j` into the
adjacent equation at `n - 1 - j`. -/
theorem mirror_run_edge (ψ : Mat →+ Mat) (hmul : ∀ A B, ψ (A * B) = ψ B * ψ A)
    (T D₀ Ω : Mat) (hT : ψ T = T) (hD : ψ D₀ = -D₀) (hΩ : ψ Ω = Ω)
    (X : ℕ → Mat) (n : ℕ) (hX : ∀ j ≤ n, ψ (X j) = -X (n - j)) {j : ℕ} (hj : j < n)
    (h : runEdge T D₀ Ω (X (j + 1)) (X j) = 0) :
    runEdge T D₀ Ω (X (n - j)) (X (n - j - 1)) = 0 := by
  have h1 := congrArg ψ h
  simp only [runEdge, map_add, map_sub, map_nsmul, map_zero, hmul, hT, hD, hΩ] at h1
  have e1 : ψ (X (j + 1)) = -X (n - j - 1) := by
    rw [hX (j + 1) (by omega)]
    have : n - (j + 1) = n - j - 1 := by omega
    rw [this]
  have e2 : ψ (X j) = -X (n - j) := hX j hj.le
  rw [e1, e2] at h1
  have key : runEdge T D₀ Ω (X (n - j)) (X (n - j - 1)) =
      (-D₀ * T + Ω) * -X (n - j - 1) + -X (n - j) * (T * -D₀ - Ω) +
        2 • (-X (n - j) * (T * -X (n - j - 1))) := by
    unfold runEdge
    noncomm_ring
  rw [key]
  exact h1

/-- The weighted transpose `Ψ(V) = M⁻¹ 𝒥 Vᵀ 𝒥 M` for an invertible `M` and a reversal `𝒥` with
`𝒥 𝒥 = 1`, as an additive map. -/
def weightedTranspose (M : Matˣ) (J : Mat) : Mat →+ Mat where
  toFun V := (↑M⁻¹ : Mat) * J * V.transpose * J * (M : Mat)
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.transpose_add]; noncomm_ring

/-- The weighted transpose reverses products. -/
theorem weightedTranspose_mul (M : Matˣ) (J : Mat) (hJ : J * J = 1) (A B : Mat) :
    weightedTranspose M J (A * B) = weightedTranspose M J B * weightedTranspose M J A := by
  change (↑M⁻¹ : Mat) * J * (A * B).transpose * J * (M : Mat) =
    ((↑M⁻¹ : Mat) * J * B.transpose * J * (M : Mat)) *
      ((↑M⁻¹ : Mat) * J * A.transpose * J * (M : Mat))
  have hMM : (M : Mat) * (↑M⁻¹ : Mat) = 1 := M.mul_inv
  rw [Matrix.transpose_mul]
  calc (↑M⁻¹ : Mat) * J * (B.transpose * A.transpose) * J * (M : Mat)
      = (↑M⁻¹ : Mat) * J * B.transpose * (J * J) * A.transpose * J * (M : Mat) := by
        rw [hJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [show ((↑M⁻¹ : Mat) * J * B.transpose * J * (M : Mat)) *
          ((↑M⁻¹ : Mat) * J * A.transpose * J * (M : Mat)) =
          (↑M⁻¹ : Mat) * J * B.transpose * J * ((M : Mat) * (↑M⁻¹ : Mat)) * J * A.transpose * J *
            (M : Mat) by simp only [Matrix.mul_assoc], hMM]
        simp only [Matrix.mul_one, Matrix.mul_assoc]

end Mirror

end SkewRestorationClock
