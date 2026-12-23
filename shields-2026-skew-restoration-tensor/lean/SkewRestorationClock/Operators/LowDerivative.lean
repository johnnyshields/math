/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/LowDerivative.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.RhoMotion
import SkewRestorationClock.Operators.Completion

/-!
# The low derivative of a head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "In the plus direction every `L = A + λE_0` satisfies
`∂_u L ≡ L T (1 - L) + [M_{A^+ u}, L]` modulo `K E_0`.  For the actual `C` this is the low
derivative".

Readings.  The low derivative of the actual head block `P` is `eq:motion`,
`∂_u P = [M_{P u}, P] + P M_u (1 - P)`, taken as the hypothesis `hP`.  `A⁺`, `A⁻` are the initial
projections; "differ only in the first row" is `P = A⁺ + e φ` and `P^* = A⁻ + e ψ` for first-row
vectors `φ, ψ` (`e = e0 w`).  The derivative of `ρ` is `eq:rho-motion` (`RhoMotion.rho_motion`),
taken as `hρ`.  The references are `L = P + μ E_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem vecMul_mulMat_eq (W a : K⟦X⟧) :
    rhoRow w W ᵥ* mulMat w a = gram w W *ᵥ coeffVec w a := by
  ext j
  rw [rhoRow_mulMat]
  have h1 : gram w W *ᵥ coeffVec w a = (gram w W * mulMat w a) *ᵥ e0 w := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext i; rw [e0, Matrix.mulVec_single_one]; exact (mulMat_apply_zero a i).symm
  rw [h1, e0, Matrix.mulVec_single_one, Matrix.col_apply, gram_mul_mulMat]
  have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  simp [hj]

theorem mulMat_mulVec_e0 (a : K⟦X⟧) : mulMat w a *ᵥ e0 w = coeffVec w a := by
  ext i; rw [e0, Matrix.mulVec_single_one]; exact mulMat_apply_zero a i

/-- `ρ T P = (P^* u)^♭`. -/
theorem flat_vecMul_adj {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (x : Fin (w + 1) → K) :
    (gram w W *ᵥ x) ᵥ* P = gram w W *ᵥ (adj (gram w W) P *ᵥ x) := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  rw [← Matrix.mulVec_transpose]
  unfold adj
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul]

theorem e0_eq_coeffVec : e0 w = coeffVec w (1 : K⟦X⟧) := by
  ext i
  rw [e0, coeffVec_apply, coeff_one]
  by_cases h : i = 0
  · subst h; simp
  · have : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [Pi.single_apply, h, this]

theorem D_e0 (D : Derivation ℤ K K) (i : Fin (w + 1)) : D (e0 w i) = 0 := by
  by_cases h : i = 0
  · subst h; simp [e0]
  · simp [e0, Pi.single_apply, h]

/-- A matrix whose value on `u` is a constant multiple of `e` acts on `u` as that constant. -/
theorem act_eq_smul_one (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) (c : K)
    (h : B *ᵥ coeffVec w u = c • e0 w) : act B u = c • (1 : K⟦X⟧) := by
  ext n
  unfold act
  by_cases hn : n < w + 1
  · rw [coeff_ofVec_of_lt _ hn, h, coeff_smul, coeff_one]
    by_cases h0 : n = 0
    · subst h0; simp [e0]
    · simp [e0, Pi.single_apply, Fin.ext_iff, h0]
  · rw [coeff_ofVec_of_not_lt _ hn, coeff_smul, coeff_one]
    have : n ≠ 0 := by omega
    simp [this]

/-- **The low derivative of a reference `L = P + μ E_0`**: with `eq:motion` for `P`, `eq:rho-motion`
for `ρ`, and `P`, `P^*` differing from the initial projections `A⁺`, `A⁻` in the first row only,
`∂_u L ≡ L T (1 - L) + [M_{A⁺u}, L]` modulo `K E_0`.  Only the values on `u` of `P - A⁺` and
`P^* - A⁻` enter, as constant multiples `φ e`, `ψ e` (true for a first-row difference). -/
theorem low_derivative {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (D : Derivation ℤ K K)
    (P Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) (μ : K)
    (hP : matD D P = mulMat w (act P u) * P - P * mulMat w (act P u) +
      P * mulMat w u * (1 - P))
    (hρ : ∀ j, D (rhoRow w W j) = (rhoRow w W ᵥ* mulMat w (u - act Ap u - act Am u)) j)
    (φ ψ : K) (hφ : (P - Ap) *ᵥ coeffVec w u = φ • e0 w)
    (hψ : (adj (gram w W) P - Am) *ᵥ coeffVec w u = ψ • e0 w) :
    ∃ c : K, matD D (P + μ • E0 w W) =
      (P + μ • E0 w W) * mulMat w u * (1 - (P + μ • E0 w W)) +
        (mulMat w (act Ap u) * (P + μ • E0 w W) - (P + μ • E0 w W) * mulMat w (act Ap u)) +
        c • E0 w W := by
  set e : Fin (w + 1) → K := e0 w with he
  set ρ := rhoRow w W with hρdef
  set cu : Fin (w + 1) → K := coeffVec w u with hcu
  set T := mulMat w u with hT
  set G := gram w W with hG
  set a := act Ap u with ha
  set a' := act Am u with ha'
  have hGe : G *ᵥ e = ρ := gram_mulVec_e0 W
  have hDE : matD D (E0 w W) = Matrix.vecMulVec e (ρ ᵥ* (T - mulMat w a - mulMat w a')) := by
    ext i j
    have h := hρ j
    rw [mulMat_sub, mulMat_sub] at h
    simp only [matD_apply, E0, Matrix.vecMulVec_apply, Derivation.leibniz, D_e0, smul_eq_mul,
      smul_zero, add_zero]
    rw [h]
    simp [he, hT]
  have hDmu : matD D (μ • E0 w W) = D μ • E0 w W + μ • matD D (E0 w W) := by
    ext i j
    simp only [matD_apply, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul, Matrix.add_apply]
    ring
  have hact : mulMat w (act P u) = mulMat w a + φ • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    have : act P u = a + φ • (1 : K⟦X⟧) := by
      rw [← act_eq_smul_one _ u φ hφ, act_sub, ha]; ring
    rw [this, mulMat_add]
    congr 1
    ext a b
    simp only [mulMat_apply, Matrix.smul_apply, Matrix.one_apply, coeff_smul, coeff_one,
      smul_eq_mul]
    by_cases h : a = b
    · subst h; simp
    · have h1 : ¬ ((a : ℕ) - b = 0 ∧ (b : ℕ) ≤ a) := fun ⟨h2, h3⟩ => h (Fin.ext (by omega))
      split_ifs <;> simp_all
  have hca : coeffVec w a = Ap *ᵥ cu := coeffVec_act Ap u
  have hca' : coeffVec w a' = Am *ᵥ cu := coeffVec_act Am u
  have fEM : ∀ M : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      E0 w W * M = Matrix.vecMulVec e (ρ ᵥ* M) := fun M => Matrix.vecMulVec_mul _ _ _
  have fME : ∀ M : Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      M * E0 w W = Matrix.vecMulVec (M *ᵥ e) ρ := fun M => Matrix.mul_vecMulVec _ _ _
  have vT : ρ ᵥ* T = G *ᵥ cu := vecMul_mulMat_eq W u
  have vMa : ρ ᵥ* mulMat w a = G *ᵥ (Ap *ᵥ cu) := by rw [vecMul_mulMat_eq W a, hca]
  have vMa' : ρ ᵥ* mulMat w a' = G *ᵥ (Am *ᵥ cu) := by rw [vecMul_mulMat_eq W a', hca']
  have eTe : T *ᵥ e = cu := mulMat_mulVec_e0 u
  have eMa : mulMat w a *ᵥ e = Ap *ᵥ cu := by rw [mulMat_mulVec_e0 a, hca]
  have ePT : ∀ N : Matrix (Fin (w + 1)) (Fin (w + 1)) K, (N * T) *ᵥ e = N *ᵥ cu := by
    intro N; rw [← Matrix.mulVec_mulVec, eTe]
  have ePcu : P *ᵥ cu = Ap *ᵥ cu + φ • e := by
    rw [Matrix.sub_mulVec] at hφ
    rw [← hφ]; abel
  have eAdj : adj G P *ᵥ cu = Am *ᵥ cu + ψ • e := by
    rw [Matrix.sub_mulVec] at hψ
    rw [← hψ]; abel
  have fF : (G *ᵥ cu) ᵥ* P = G *ᵥ (Am *ᵥ cu) + ψ • ρ := by
    rw [flat_vecMul_adj hW, eAdj, Matrix.mulVec_add, Matrix.mulVec_smul, hGe]
  have hρcu : (G *ᵥ cu) ⬝ᵥ e = ρ ⬝ᵥ cu := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gram_symm W, hGe]
  refine ⟨D μ + μ ^ 2 * (ρ ⬝ᵥ cu) + μ * (φ + ψ), ?_⟩
  rw [matD_add, hDmu, hP, hact, hDE]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, Matrix.mul_one,
    Matrix.one_mul, fEM, fME, vT, vMa, vMa', ePT, eTe, eMa, ePcu, fF, Matrix.vecMul_sub,
    Matrix.smul_mulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, hρcu]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E0]
  ring

end SkewRestorationClock.Operators
