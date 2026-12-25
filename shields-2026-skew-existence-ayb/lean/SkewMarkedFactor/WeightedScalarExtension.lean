/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewMarkedFactor/WeightedScalarExtension.lean (cited tensor)
import SkewMarkedFactor.DiscreteWeighted
import SkewMarkedFactor.DiscreteSpecialization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension of the mode-one identities

«Discrete interiors at a common period» (`sec:discrete`, `prop:weighted-activity`).
The mode-one identities have polynomial dependence on the normalized phase. They lift
from rational specializations to the universal parameter, then specialize over the reals.
-/

noncomputable section
namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

/-- Complete generators in the polynomial model of scalar extension of `Λ`. -/
def completeOver (K : Type*) [CommRing K] (j : ℕ) : MvPolynomial ℕ+ K :=
  if h : 0 < j then X ⟨j, h⟩ else 1

theorem map_completeOver {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (j : ℕ) :
    MvPolynomial.map f (completeOver K j) = completeOver L j := by
  by_cases hj : 0 < j
  · simp only [completeOver, dite_eq_left hj]
    exact MvPolynomial.map_X f (⟨j, hj⟩ : ℕ+)
  · simp only [completeOver, dite_eq_right hj, map_one]

/-- The extension of `p V₁ + ρ δ₁`: its action on `h_j` is
`(p (j - 1) + ρ) h_{j-1}`, where the formula includes `j = 1`. -/
def mixedOneOver {K : Type*} [CommRing K] (p ρ : K) :
    Derivation K (MvPolynomial ℕ+ K) (MvPolynomial ℕ+ K) :=
  mkDerivation K fun j : ℕ+ => C (p * (((j : ℕ) : K) - 1) + ρ) *
    completeOver K ((j : ℕ) - 1)

theorem mixedOneOver_X {K : Type*} [CommRing K] (p ρ : K) (j : ℕ+) :
    mixedOneOver p ρ (X j) = C (p * (((j : ℕ) : K) - 1) + ρ) *
      completeOver K ((j : ℕ) - 1) := by
  exact mkDerivation_X K _ j

/-- Scalar change commutes with the actual derivation. -/
theorem map_mixedOneOver {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (p ρ : K) (q : MvPolynomial ℕ+ K) :
    MvPolynomial.map f (mixedOneOver p ρ q) = mixedOneOver (f p) (f ρ) (MvPolynomial.map f q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_X, ha, mixedOneOver_X,
      map_C, map_completeOver, map_sub, map_one, map_natCast]

theorem map_mixedOneOver_iterate {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (p ρ : K) (q : MvPolynomial ℕ+ K) (n : ℕ) :
    MvPolynomial.map f ((mixedOneOver p ρ)^[n] q) =
      (mixedOneOver (f p) (f ρ))^[n] (MvPolynomial.map f q) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', map_mixedOneOver, ih]

/-- The scalar extension agrees with the existing rational operator. -/
theorem mixedOneOver_rat (p ρ : ℚ) : mixedOneOver p ρ = mixedOp p ρ 1 := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [mixedOneOver_X, mixedOp_X]
  have he : (j : ℤ) - 1 = ((↑j - 1 : ℕ) : ℤ) := by have := j.pos; omega
  rw [he, hh_natCast]
  have hj : (1 : ℕ) ≤ j := j.pos
  simp [aB, completeOver, hPos]

private theorem mixedOneOver_rescale {K : Type*} [Field K] (p ρ : K) (hp : p ≠ 0) :
    mixedOneOver p ρ = p • mixedOneOver 1 (ρ / p) := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [mixedOneOver_X, Derivation.smul_apply, mixedOneOver_X, MvPolynomial.smul_eq_C_mul,
    ← mul_assoc, ← map_mul]
  congr 2
  field_simp

/-- Renormalizing the phase multiplies the `n`th iterate by `p^n`. -/
theorem mixedOneOver_iterate_rescale {K : Type*} [Field K] (p ρ : K) (hp : p ≠ 0)
    (q : MvPolynomial ℕ+ K) (n : ℕ) :
    (mixedOneOver p ρ)^[n] q = p ^ n • (mixedOneOver 1 (ρ / p))^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    rw [mixedOneOver_rescale p ρ hp, Derivation.smul_apply, Derivation.map_smul, smul_smul,
      pow_succ']

/-- Evaluation of the fixed rational symmetric function at a formal alphabet size. -/
def alphabetPolynomial (q : Lambda) : Polynomial ℚ :=
  MvPolynomial.aeval (fun _ : ℕ+ => (Polynomial.X : Polynomial ℚ)) (powerSumEquiv.symm q)

private theorem eval_comp_C (x : ℚ) :
    (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℚ := by
  apply RingHom.ext
  intro r
  simp

theorem eval_alphabetPolynomial (x : ℚ) (q : Lambda) :
    (alphabetPolynomial q).eval x = powerSumSpecialize x q := by
  unfold alphabetPolynomial powerSumSpecialize
  change Polynomial.evalRingHom x (MvPolynomial.aeval _ _) = _
  rw [MvPolynomial.map_aeval]
  simp [eval_comp_C, MvPolynomial.eval₂_id]

/-- The iterated normalized mode-one operator with the phase as a universal parameter. -/
def parameterIterate (q : Lambda) (n : ℕ) : MvPolynomial ℕ+ (Polynomial ℚ) :=
  (mixedOneOver 1 Polynomial.X)^[n] (MvPolynomial.map Polynomial.C q)

theorem eval_parameterIterate (x : ℚ) (q : Lambda) (n : ℕ) :
    MvPolynomial.map (Polynomial.evalRingHom x) (parameterIterate q n) = (mixedOp 1 x 1)^[n] q := by
  rw [parameterIterate, map_mixedOneOver_iterate, MvPolynomial.map_map]
  simp [mixedOneOver_rat, eval_comp_C, MvPolynomial.map_id]

private theorem parameter_polynomial_ext {P Q : Polynomial ℚ}
    (h : ∀ x : ℚ, P.eval x = Q.eval x) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have he : {x : ℚ | P.eval x = Q.eval x} = Set.univ := Set.eq_univ_of_forall h
  rw [he]
  exact Set.infinite_univ

private theorem parameter_ext {P Q : MvPolynomial ℕ+ (Polynomial ℚ)}
    (h : ∀ x : ℚ, MvPolynomial.map (Polynomial.evalRingHom x) P =
      MvPolynomial.map (Polynomial.evalRingHom x) Q) : P = Q := by
  apply MvPolynomial.ext
  intro d
  apply parameter_polynomial_ext
  intro x
  have he := congrArg (fun f : Lambda => f.coeff d) (h x)
  simpa [MvPolynomial.coeff_map] using he

/-- The terminal evaluation identity at the universal phase. -/
theorem parameter_terminal {q : Lambda} {n : ℕ} (hq : IsWeightedHomogeneous degWeight q n) :
    parameterIterate q n = C (Polynomial.C (n.factorial : ℚ) * alphabetPolynomial q) := by
  apply parameter_ext
  intro x
  rw [eval_parameterIterate, mixedOp_iterate_terminal one_ne_zero hq]
  simp [MvPolynomial.map_C, eval_alphabetPolynomial]

private def alphaParameter (q : Lambda) (n : ℕ) : Polynomial ℚ :=
  (parameterIterate q n).coeff (Finsupp.single 2 1)

private def betaParameter (q : Lambda) (n : ℕ) : Polynomial ℚ :=
  (parameterIterate q n).coeff (Finsupp.single 1 2)

private theorem coeff_two_form {K : Type*} [CommRing K] (a b : K) :
    (C a * X 2 + C b * X 1 ^ 2 : MvPolynomial ℕ+ K).coeff (Finsupp.single 2 1) = a ∧
      (C a * X 2 + C b * X 1 ^ 2 : MvPolynomial ℕ+ K).coeff (Finsupp.single 1 2) = b := by
  have hn : (Finsupp.single (2 : ℕ+) 1 : ℕ+ →₀ ℕ) ≠ Finsupp.single 1 2 := by
    intro h
    have := congrArg (fun d : ℕ+ →₀ ℕ => d 2) h
    simp at this
  constructor <;> simp [AddMonoidAlgebra.coeff_add, coeff_X, coeff_X_pow, hn, Ne.symm hn]

/-- Weight two has exactly the two complete-coordinate monomials at the universal phase. -/
theorem parameter_weight_two {q : Lambda} {n : ℕ} (hq : IsWeightedHomogeneous degWeight q (n + 2)) :
    parameterIterate q n = C (alphaParameter q n) * X 2 + C (betaParameter q n) * X 1 ^ 2 := by
  apply parameter_ext
  intro x
  have h := iter_homogeneous 1 x n (n + 2) hq
  rw [show n + 2 - n = 2 by omega] at h
  obtain ⟨a, b, he⟩ := homogeneous_two h
  have hα := congrArg (fun f : Lambda => f.coeff (Finsupp.single 2 1))
    ((eval_parameterIterate x q n).trans he)
  have hβ := congrArg (fun f : Lambda => f.coeff (Finsupp.single 1 2))
    ((eval_parameterIterate x q n).trans he)
  rw [MvPolynomial.coeff_map, (coeff_two_form a b).1] at hα
  rw [MvPolynomial.coeff_map, (coeff_two_form a b).2] at hβ
  rw [eval_parameterIterate, he]
  simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_pow]
  simp only [alphaParameter, betaParameter, hα, hβ]

/-- The signed weight-two coefficient identity is polynomial, even at `x = 0, 1`. -/
theorem parameter_alpha_involution {q : Lambda} {n : ℕ}
    (hq : IsWeightedHomogeneous degWeight q (n + 2)) :
    alphaParameter (schurInvolution q) n * Polynomial.C (((n + 2) * (n + 1) : ℕ) : ℚ) *
        (Polynomial.X * (1 - Polynomial.X)) =
      Polynomial.C (((-1 : ℚ) ^ n) * ((n + 2).factorial : ℚ)) *
        (alphabetPolynomial (Edd q)).comp (-Polynomial.X) := by
  apply parameter_polynomial_ext
  intro x
  obtain ⟨a, b, he, hrel⟩ := h2_extraction 1 (-x) one_ne_zero hq
  have hω := iter_mixedOp_omega 1 x n q
  rw [he] at hω
  have hx₂ : schurInvolution (X 2 : Lambda) = X 1 ^ 2 - X 2 := by
    rw [schurInvolution_X, show ((2 : ℕ+) : ℕ) = 2 from rfl, elem_two]
  have hx₁ : schurInvolution (X 1 : Lambda) = X 1 := by
    rw [schurInvolution_X, show ((1 : ℕ+) : ℕ) = 1 from rfl, elem_one]
  rw [show (C ((-1 : ℚ) ^ n) : Lambda) * schurInvolution (C a * X 2 + C b * X 1 ^ 2) =
    C (-((-1 : ℚ) ^ n * a)) * X 2 + C ((-1 : ℚ) ^ n * (a + b)) * X 1 ^ 2 from by
      simp only [map_add, map_mul, omega_C, map_pow, hx₁, hx₂, map_neg]
      ring] at hω
  have hα := congrArg (fun f : Lambda => f.coeff (Finsupp.single 2 1))
    ((eval_parameterIterate x (schurInvolution q) n).trans hω)
  rw [MvPolynomial.coeff_map, (coeff_two_form _ _).1] at hα
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_neg, eval_alphabetPolynomial]
  change (Polynomial.evalRingHom x ((parameterIterate (schurInvolution q) n).coeff
    (Finsupp.single 2 1))) * _ * _ = _
  rw [hα]
  simp only [one_pow, div_one, mul_one] at hrel
  linear_combination ((-1 : ℚ) ^ n) * hrel

/-- The corresponding terminal identity on a transposed Schur polynomial. -/
theorem parameter_terminal_involution {q : Lambda} {n : ℕ}
    (hq : IsWeightedHomogeneous degWeight q n) :
    parameterIterate (schurInvolution q) n = C (Polynomial.C (((-1 : ℚ) ^ n) * (n.factorial : ℚ)) *
      (alphabetPolynomial q).comp (-Polynomial.X)) := by
  apply parameter_ext
  intro x
  rw [eval_parameterIterate, iter_mixedOp_omega, mixedOp_iterate_terminal one_ne_zero hq, omega_C,
    ← map_mul, MvPolynomial.map_C]
  simp [Polynomial.eval_mul, Polynomial.eval_comp, eval_alphabetPolynomial, mul_assoc]

open scoped TensorProduct in
/-- The real complete-coordinate model is canonically the scalar extension `ℝ ⊗[ℚ] Λ`. -/
def realLambdaEquiv : ℝ ⊗[ℚ] Lambda ≃ₐ[ℝ] MvPolynomial ℕ+ ℝ :=
  MvPolynomial.algebraTensorAlgEquiv ℚ ℝ

open scoped TensorProduct in
theorem realLambdaEquiv_one_tmul (q : Lambda) :
    realLambdaEquiv (1 ⊗ₜ[ℚ] q) = MvPolynomial.map (algebraMap ℚ ℝ) q := by
  simp [realLambdaEquiv]

/-- The two separately extended operators assemble with the stated real coefficients. -/
theorem mixedOneOver_linear {K : Type*} [CommRing K] (p ρ : K) :
    mixedOneOver p ρ = p • mixedOneOver 1 0 + ρ • mixedOneOver 0 1 := by
  apply MvPolynomial.derivation_ext
  intro j
  simp only [Derivation.add_apply, Derivation.smul_apply, mixedOneOver_X,
    MvPolynomial.smul_eq_C_mul, one_mul, zero_mul, add_zero, zero_add, map_add, map_mul, map_one]
  ring

private def phaseEvalReal (x : ℝ) : Polynomial ℚ →+* ℝ :=
  Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x

private theorem phaseEvalReal_C (x : ℝ) (q : ℚ) : phaseEvalReal x (Polynomial.C q) = (q : ℝ) :=
  Polynomial.eval₂_C _ _

private theorem phaseEvalReal_X (x : ℝ) : phaseEvalReal x Polynomial.X = x :=
  Polynomial.eval₂_X _ _

private theorem phaseEvalReal_comp_C (x : ℝ) :
    (phaseEvalReal x).comp Polynomial.C = algebraMap ℚ ℝ := by
  apply RingHom.ext
  intro q
  exact Polynomial.eval₂_C _ _

private theorem phaseEvalReal_comp_neg (x : ℝ) (F : Polynomial ℚ) :
    phaseEvalReal x (F.comp (-Polynomial.X)) = phaseEvalReal (-x) F := by
  change Polynomial.eval₂ (algebraMap ℚ ℝ) x (F.comp (-Polynomial.X)) = _
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rfl

private theorem phaseEvalReal_alphabetPolynomial (x : ℝ) (q : Lambda) :
    phaseEvalReal x (alphabetPolynomial q) = specAlgReal x q := by
  unfold alphabetPolynomial
  rw [MvPolynomial.map_aeval]
  simp only [phaseEvalReal_X, show algebraMap ℚ (Polynomial ℚ) = Polynomial.C from rfl,
    phaseEvalReal_comp_C]
  rfl

private theorem eval_parameterIterate_real (x : ℝ) (q : Lambda) (n : ℕ) :
    MvPolynomial.map (phaseEvalReal x) (parameterIterate q n) =
      (mixedOneOver 1 x)^[n] (MvPolynomial.map (algebraMap ℚ ℝ) q) := by
  rw [parameterIterate, map_mixedOneOver_iterate, MvPolynomial.map_map, phaseEvalReal_comp_C,
    map_one, phaseEvalReal_X]

/-- Negative-alphabet nonvanishing implies the two mode-one activity conclusions over `ℝ`.
Both identities are evaluated on the real scalar extension of the same rational function. -/
theorem real_mixed_activity_from_negative {q : Lambda} {n : ℕ} {p ρ : ℝ} (hp : p ≠ 0)
    (hq : IsWeightedHomogeneous degWeight q (n + 2))
    (hω : IsWeightedHomogeneous degWeight (schurInvolution q) (n + 2))
    (h₁ : specAlgReal (-(ρ / p)) q ≠ 0)
    (h₂ : specAlgReal (-(ρ / p)) (Edd q) ≠ 0) :
    (mixedOneOver p ρ)^[n + 2]
        (MvPolynomial.map (algebraMap ℚ ℝ) (schurInvolution q)) ≠ 0 ∧
      ∃ a b : ℝ, a ≠ 0 ∧
        (mixedOneOver p ρ)^[n]
          (MvPolynomial.map (algebraMap ℚ ℝ) (schurInvolution q)) =
            C a * X 2 + C b * X 1 ^ 2 := by
  let x := ρ / p
  let A := alphaParameter (schurInvolution q) n
  let B := betaParameter (schurInvolution q) n
  have hfact : ((n + 2).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + 2)
  have hc : ((((-1 : ℚ) ^ n) * ((n + 2).factorial : ℚ) : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0)) hfact
  constructor
  · rw [mixedOneOver_iterate_rescale p ρ hp, ← eval_parameterIterate_real,
      parameter_terminal_involution hq, MvPolynomial.map_C, map_mul, phaseEvalReal_C,
      phaseEvalReal_comp_neg, phaseEvalReal_alphabetPolynomial]
    have hcn : ((((-1 : ℚ) ^ (n + 2)) * ((n + 2).factorial : ℚ) : ℚ) : ℝ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (pow_ne_zero (n + 2) (by norm_num : (-1 : ℚ) ≠ 0)) hfact
    exact smul_ne_zero (pow_ne_zero _ hp) (C_ne_zero.mpr (mul_ne_zero hcn h₁))
  · have hidentity := congrArg (phaseEvalReal x) (parameter_alpha_involution hq)
    simp only [map_mul, phaseEvalReal_C, phaseEvalReal_X, map_sub, map_one, phaseEvalReal_comp_neg,
      phaseEvalReal_alphabetPolynomial] at hidentity
    have hA : phaseEvalReal x A ≠ 0 := by
      intro h0
      change phaseEvalReal x (alphaParameter (schurInvolution q) n) = 0 at h0
      rw [h0, zero_mul, zero_mul] at hidentity
      exact mul_ne_zero hc h₂ (by simpa only [Rat.cast_mul] using hidentity.symm)
    refine ⟨p ^ n * phaseEvalReal x A, p ^ n * phaseEvalReal x B,
      mul_ne_zero (pow_ne_zero _ hp) hA, ?_⟩
    rw [mixedOneOver_iterate_rescale p ρ hp, ← eval_parameterIterate_real, parameter_weight_two hω]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_pow,
      MvPolynomial.smul_eq_C_mul]
    dsimp only [A, B, x]
    ring

end SkewMarkedFactor
