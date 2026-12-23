/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Completion.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadAlgebra

/-!
# Completion of a restricted bilinear identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, the paragraph "We use the following completion of a restricted bilinear identity
several times"): a self-adjoint endomorphism `E` of `R` whose form `(x, y) ↦ ρ(y · E x)` vanishes
on `R_0 × R_0` has the form `e a^♭ + a ρ`; if `E = [M_f, D]` with `D^* = -D`, its trace against
every `M_b` vanishes by cyclicity while the trace of `e a^♭ + a ρ` is `2 ρ(a b)`, so `a = 0` and
`E = 0` (`commutator_eq_zero`).

The form of `R` is `gram w W`, `ρ = rhoRow w W`, and `e = e0 w`.  The characteristic of the field
is not 2 (`[CharZero K]`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

omit [CharZero K] in
theorem gram_mulVec_e0 (W : K⟦X⟧) : gram w W *ᵥ e0 w = rhoRow w W := by
  ext i
  rw [e0, Matrix.mulVec_single_one, rhoRow_eq_gram]
  simpa using congrFun (congrFun (gram_symm (w := w) W) 0) i

/-- A matrix `E` with symmetric `G E` whose form vanishes on `R_0 × R_0` is
`E x = ρ(x) a + ⟨β, x⟩ e` for `a = G⁻¹ β`; this form is determined by one vector `β`. -/
theorem restricted_form {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hs : (gram w W * E).transpose = gram w W * E)
    (hform : ∀ x y : Fin (w + 1) → K, rhoRow w W ⬝ᵥ x = 0 → rhoRow w W ⬝ᵥ y = 0 →
      y ⬝ᵥ (gram w W * E) *ᵥ x = 0) :
    ∃ β : Fin (w + 1) → K, ∀ x : Fin (w + 1) → K,
      E *ᵥ x = (rhoRow w W ⬝ᵥ x) • ((gram w W)⁻¹ *ᵥ β) + (β ⬝ᵥ x) • e0 w := by
  set G := gram w W with hG
  set r := rhoRow w W with hr
  set Q := G * E with hQ
  have hGu : IsUnit G.det := isUnit_det_gram hW
  have hc : constantCoeff W ≠ 0 := hW
  set v : Fin (w + 1) → K := (constantCoeff W)⁻¹ • Pi.single (Fin.last w) 1 with hv
  have hρv : r ⬝ᵥ v = 1 := by
    simp [hv, hr, rhoRow, dotProduct_smul, dotProduct_single, hc]
  have hsym : ∀ x y : Fin (w + 1) → K, y ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ y := by
    intro x y
    calc y ⬝ᵥ Q *ᵥ x = (Q *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
      _ = (x ᵥ* Qᵀ) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ Qᵀ *ᵥ y := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x ⬝ᵥ Q *ᵥ y := by rw [hs]
  set s : K := v ⬝ᵥ Q *ᵥ v with hs'
  set β : Fin (w + 1) → K := Q *ᵥ v - (s / 2) • r with hβ
  have key : ∀ x y : Fin (w + 1) → K,
      y ⬝ᵥ Q *ᵥ x = (r ⬝ᵥ x) * (y ⬝ᵥ β) + (r ⬝ᵥ y) * (β ⬝ᵥ x) := by
    intro x y
    have h0 := hform (x - (r ⬝ᵥ x) • v) (y - (r ⬝ᵥ y) • v)
      (by simp [dotProduct_sub, dotProduct_smul, hρv]) (by simp [dotProduct_sub, dotProduct_smul, hρv])
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at h0
    have e1 : (Q *ᵥ v) ⬝ᵥ x = v ⬝ᵥ Q *ᵥ x := by
      rw [dotProduct_comm]; exact hsym v x
    simp only [hβ, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have e2 : y ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ y := hsym v y
    have e3 : v ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ v := (hsym v x).symm
    rw [e1, dotProduct_comm r y, dotProduct_comm r x] at *
    linear_combination h0
  refine ⟨β, fun x => ?_⟩
  have hvec : Q *ᵥ x = (r ⬝ᵥ x) • β + (β ⬝ᵥ x) • r := by
    funext i
    have := key x (Pi.single i 1)
    simpa [dotProduct_single, mul_comm] using this
  have hr' : G⁻¹ *ᵥ r = e0 w := by
    have hre : r = G *ᵥ e0 w := (gram_mulVec_e0 W).symm
    rw [hre, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec]
  have h2 : E *ᵥ x = G⁻¹ *ᵥ (Q *ᵥ x) := by
    have hi : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hGu
    rw [hQ, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  rw [h2, hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hr']

/-- **Completion**: if a matrix `E` with symmetric `G E` has form vanishing on `R_0 × R_0` and
`tr(M_b E) = 0` for every `b`, then `E = 0`. -/
theorem eq_zero_of_restricted {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hs : (gram w W * E).transpose = gram w W * E)
    (hform : ∀ x y : Fin (w + 1) → K, rhoRow w W ⬝ᵥ x = 0 → rhoRow w W ⬝ᵥ y = 0 →
      y ⬝ᵥ (gram w W * E) *ᵥ x = 0)
    (htr : ∀ b : K⟦X⟧, (mulMat w b * E).trace = 0) : E = 0 := by
  obtain ⟨β, hβ⟩ := restricted_form hW E hs hform
  set G := gram w W with hG
  set r := rhoRow w W with hr
  have hGu : IsUnit G.det := isUnit_det_gram hW
  have hEm : E = Matrix.vecMulVec (G⁻¹ *ᵥ β) r + Matrix.vecMulVec (e0 w) β := by
    ext i j
    have := congrFun (hβ (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, dotProduct_single, mul_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [this]
    ring
  have hb : ∀ b : K⟦X⟧, 2 * (coeffVec w b ⬝ᵥ β) = 0 := by
    intro b
    have h := htr b
    rw [hEm, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_add,
      Matrix.trace_vecMulVec, Matrix.trace_vecMulVec] at h
    have e0b : mulMat w b *ᵥ e0 w = coeffVec w b := by
      ext i; rw [e0, Matrix.mulVec_single_one]; exact mulMat_apply_zero b i
    have t1 : (mulMat w b *ᵥ (G⁻¹ *ᵥ β)) ⬝ᵥ r = coeffVec w b ⬝ᵥ β := by
      set M := mulMat w b with hM
      set a := G⁻¹ *ᵥ β with ha
      have hβa : G *ᵥ a = β := by
        rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
      have hGM := gram_mul_mulMat_symm (w := w) W b
      rw [← hG, ← hM] at hGM
      have hMG : Mᵀ * G = G * M := by
        have hGs : Gᵀ = G := gram_symm W
        have := hGM
        rw [Matrix.transpose_mul, hGs] at this
        exact this
      have hre : r = G *ᵥ e0 w := (gram_mulVec_e0 W).symm
      have dm : ∀ (N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a z : Fin (w + 1) → K),
          (N *ᵥ a) ⬝ᵥ z = a ⬝ᵥ (Nᵀ *ᵥ z) := by
        intro N a z
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      have sy : ∀ (S : Matrix (Fin (w + 1)) (Fin (w + 1)) K), Sᵀ = S → ∀ x y : Fin (w + 1) → K,
          y ⬝ᵥ S *ᵥ x = x ⬝ᵥ S *ᵥ y := by
        intro S hS x y
        calc y ⬝ᵥ S *ᵥ x = (S *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
          _ = (x ᵥ* Sᵀ) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
          _ = x ⬝ᵥ Sᵀ *ᵥ y := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = x ⬝ᵥ S *ᵥ y := by rw [hS]
      have L1 : (M *ᵥ a) ⬝ᵥ r = a ⬝ᵥ ((G * M) *ᵥ e0 w) := by
        rw [dm, hre, Matrix.mulVec_mulVec, hMG]
      have L2 : (M *ᵥ e0 w) ⬝ᵥ β = e0 w ⬝ᵥ ((G * M) *ᵥ a) := by
        rw [dm, ← hβa, Matrix.mulVec_mulVec, hMG]
      rw [← e0b]
      exact (L1.trans (sy _ hGM _ _)).trans L2.symm
    rw [e0b, t1] at h
    linear_combination h
  have hβ0 : β = 0 := by
    funext i
    have := hb (ofVec w (Pi.single i 1))
    have hc : coeffVec w (ofVec w (Pi.single i 1 : Fin (w + 1) → K)) = Pi.single i 1 := by
      ext j; simp [coeffVec, coeff_ofVec_fin, Pi.single_apply]
    rw [hc, dotProduct_comm, dotProduct_single, mul_one] at this
    simpa using this
  rw [hEm, hβ0]
  simp

/-- **A commutator `[M_f, D]` with `D^* = -D` whose form vanishes on `R_0 × R_0` is zero.** -/
theorem commutator_eq_zero {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hD : adj (gram w W) D = -D) (f : K⟦X⟧)
    (hform : ∀ x y : Fin (w + 1) → K, rhoRow w W ⬝ᵥ x = 0 → rhoRow w W ⬝ᵥ y = 0 →
      y ⬝ᵥ (gram w W * (mulMat w f * D - D * mulMat w f)) *ᵥ x = 0) :
    mulMat w f * D - D * mulMat w f = 0 := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  have hGs : (gram w W)ᵀ = gram w W := gram_symm W
  have hi : (gram w W)⁻¹ * (gram w W) = 1 := Matrix.nonsing_inv_mul _ hGu
  have h1 : Dᵀ * gram w W = -(gram w W * D) := by
    have := congrArg (fun N => gram w W * N) hD
    simp only [adj, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul,
      Matrix.mul_neg] at this
    exact this
  have h2 : (mulMat w f)ᵀ * gram w W = gram w W * mulMat w f := by
    have := gram_mul_mulMat_symm (w := w) W f
    rw [Matrix.transpose_mul, hGs] at this
    exact this
  refine eq_zero_of_restricted hW _ ?_ hform ?_
  · rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, hGs, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have a1 : Dᵀ * ((mulMat w f)ᵀ * gram w W) = -(gram w W * (D * mulMat w f)) := by
      rw [h2, ← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.mul_assoc]
    have a2 : (mulMat w f)ᵀ * (Dᵀ * gram w W) = -(gram w W * (mulMat w f * D)) := by
      rw [h1, Matrix.mul_neg, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
    rw [a1, a2]
    abel
  · intro b
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc (mulMat w b) D, Matrix.trace_mul_comm
      (mulMat w b * D), ← Matrix.mul_assoc, ← Matrix.mul_assoc, mulMat_comm b f, sub_self]

end SkewRestorationClock.Operators
