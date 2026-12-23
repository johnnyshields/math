import EdreiRecon.Core
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The fractional Cayley germ

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A
(`app:spectral-tests`, `prop:app-no-finite`) and §6.1
(`subsec:maximality-fractional`).

The germ is `D_a(z) = ((1+z)/(1-z))^a`, carried here by the coefficient sequence
`cayleyCoeff` of its defining ODE `(1 - z²) D_a' = 2a D_a` (`cayleySeries_ode`).
Four groups of results:

* the failure of mixed Toeplitz positivity at `a = 11/10`: the six exact
  coefficients `d_0, …, d_5`, the closed form
  `det([d_{2+j-i}]_{i,j=0}^3 + q S_4²) = 847(10847q² - 23318q + 10847)/125000000`,
  and its negativity at `q = 1`;
* the normalized germ `D̂_a(z) = ((1+z/(2a))/(1-z/(2a)))^a`, whose coefficients
  are the rational reconstruction `d̂` the Schur tests are formed from: `d̂_1 = 1`,
  and `d̂_n` is a polynomial in `s = 1/(4a²)` (`cayleyHatOf`, `cayleyHatOf_eq`),
  which is what makes the family continuous through the integral points;
* the persistence half of `prop:app-no-finite`: for a finite family of partitions
  whose Jacobi--Trudi determinants are positive at an integer `M ≥ 1`, positivity
  persists to a noninteger `a > 1` (`exists_noninteger_of_jacobiTrudi_pos`).  The
  supersymmetric hook criterion that supplies the positivity at `M` is a
  hypothesis, not a conclusion; `exists_noninteger_jacobiTrudi_pos_singleBox`
  discharges it for one partition, so the statement is not vacuous;
* the germ is not a rational function at a noninteger `a`
  (`cayleySeries_not_rational`), and the density of `eq:app-fractional-density`
  is strictly positive on `(0,1)` for `a > 1` (`cayleyDensity_pos`).

Two things the paper's proof of `prop:app-no-finite` uses are *not* formalized
here, and the statements below are correspondingly narrower.  The paper excludes
`μ_a` from the spectral image through the branch points of `D̂_a` at `z = ±2a`,
i.e. through non-*meromorphy*; what is proved here is non-*rationality*, which is
strictly weaker (the Schoenberg--Edrei class contains non-rational entire
symbols).  And the Stieltjes inversion identifying `μ_a` from
`eq:app-fractional-density` is not attempted; only the strict positivity of the
displayed density is.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

section Germ

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients of `D_a(z) = ((1+z)/(1-z))^a`, defined by the recurrence
`n d_n = 2a d_{n-1} + (n-2) d_{n-2}` that `(1 - z²) D_a' = 2a D_a` is equivalent
to, with `d_0 = 1` and `d_j = 0` for `j < 0`. -/
def cayleyCoeff (a : K) : ℕ → K
  | 0 => 1
  | 1 => 2 * a
  | (n + 2) => (2 * a * cayleyCoeff a (n + 1) + n * cayleyCoeff a n) / (n + 2)

theorem cayleyCoeff_rec (a : K) (n : ℕ) :
    ((n : K) + 2) * cayleyCoeff a (n + 2)
      = 2 * a * cayleyCoeff a (n + 1) + n * cayleyCoeff a n := by
  have h : ((n : K) + 2) ≠ 0 := by
    have : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  rw [cayleyCoeff]
  field_simp

/-- The germ `D_a` as a formal power series. -/
def cayleySeries (a : K) : K⟦X⟧ := PowerSeries.mk (cayleyCoeff a)

omit [CharZero K] in
@[simp] theorem coeff_cayleySeries (a : K) (n : ℕ) :
    coeff n (cayleySeries a) = cayleyCoeff a n := coeff_mk _ _

/-- The defining ODE `(1 - z²) D_a' = 2a D_a`. -/
theorem cayleySeries_ode (a : K) :
    (1 - X ^ 2) * d⁄dX (cayleySeries a) = C (2 * a) * cayleySeries a := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_cayleySeries,
      PowerSeries.coeff_C_mul, coeff_cayleySeries, PowerSeries.coeff_X_pow_mul']
  match n with
  | 0 => norm_num [cayleyCoeff]
  | 1 =>
      have hr := cayleyCoeff_rec a 0
      norm_num at hr ⊢
      linear_combination hr
  | (m + 2) =>
      have hr := cayleyCoeff_rec a (m + 1)
      simp only [show m + 1 + 2 = m + 2 + 1 from by omega,
        show m + 1 + 1 = m + 2 from by omega] at hr
      rw [ite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel, coeff_derivative, coeff_cayleySeries]
      push_cast at hr ⊢
      linear_combination hr

/-- At `a = 1` every coefficient past the constant term is `2`. -/
theorem cayleyCoeff_one (n : ℕ) : cayleyCoeff (1 : K) (n + 1) = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [cayleyCoeff]
    | 1 => norm_num [cayleyCoeff]
    | (m + 2) =>
      have hr := cayleyCoeff_rec (1 : K) (m + 1)
      rw [ih (m + 1) (by omega), ih m (by omega),
        show m + 1 + 2 = m + 2 + 1 from by omega] at hr
      have h3 : ((m : K) + 3) ≠ 0 := by
        have hn : ((m + 3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hn; exact hn
      refine mul_left_cancel₀ h3 ?_
      push_cast at hr
      linear_combination hr

/-- The sanity check at `a = 1`: `(1 - z) D_1(z) = 1 + z`, i.e. `D_1` is the
Cayley transform itself. -/
theorem cayleySeries_one : (1 - X) * cayleySeries (1 : K) = 1 + X := by
  ext n
  match n with
  | 0 => simp [cayleySeries, PowerSeries.constantCoeff_mk, cayleyCoeff]
  | 1 => simp [sub_mul, cayleyCoeff]; norm_num
  | (m + 2) =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    simp only [coeff_cayleySeries, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_X, ite_eq_right (by omega : ¬(m + 2 = 0)),
      ite_eq_right (by omega : ¬(m + 2 = 1))]
    rw [cayleyCoeff_one (m + 1), cayleyCoeff_one m]
    ring

end Germ

section Counterexample

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient sequence of `D_a` extended by zero to negative indices. -/
def cayleyCoeffZ (a : K) : ℤ → K := fun j => if 0 ≤ j then cayleyCoeff a j.toNat else 0

/-- The nilpotent lower shift `S_n`. -/
def shiftMat (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- The mixed block `T_{n,2}^{(a)} + q S_n²` of `subsec:maximality-fractional`. -/
def cayleyBlock (a q : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j : Fin n => cayleyCoeffZ a (2 + (j : ℕ) - (i : ℕ))) + q • (shiftMat K n) ^ 2

/-- Laplace expansion of a `4 × 4` determinant along the first row. -/
theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
             - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
             + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
    - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
             - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
             + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
    + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
             - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
             + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
    - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)
             - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
             + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique,
    Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_apply,
    Fin.default_eq_zero, Fin.val_zero, Fin.val_succ, Fin.zero_succAbove,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_one, Finset.univ_unique, Finset.sum_singleton, Fin.val_eq_zero,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from by decide,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from by decide,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) from by decide,
    show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) from by decide]
  ring

omit [CharZero K] in
theorem cayleyBlock_four (a q : K) :
    cayleyBlock a q 4 =
      !![cayleyCoeff a 2, cayleyCoeff a 3, cayleyCoeff a 4, cayleyCoeff a 5;
         cayleyCoeff a 1, cayleyCoeff a 2, cayleyCoeff a 3, cayleyCoeff a 4;
         cayleyCoeff a 0 + q, cayleyCoeff a 1, cayleyCoeff a 2, cayleyCoeff a 3;
         0, cayleyCoeff a 0 + q, cayleyCoeff a 1, cayleyCoeff a 2] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cayleyBlock, cayleyCoeffZ, shiftMat, pow_two, Matrix.mul_apply, Fin.sum_univ_four]

/-! The six exact coefficients at `a = 11/10`. -/

theorem cayleyCoeff_eleven_tenths_zero : cayleyCoeff (11/10 : ℚ) 0 = 1 := by
  norm_num [cayleyCoeff]

theorem cayleyCoeff_eleven_tenths_one : cayleyCoeff (11/10 : ℚ) 1 = 11/5 := by
  norm_num [cayleyCoeff]

theorem cayleyCoeff_eleven_tenths_two : cayleyCoeff (11/10 : ℚ) 2 = 121/50 := by
  norm_num [cayleyCoeff]

theorem cayleyCoeff_eleven_tenths_three : cayleyCoeff (11/10 : ℚ) 3 = 627/250 := by
  norm_num [cayleyCoeff]

theorem cayleyCoeff_eleven_tenths_four : cayleyCoeff (11/10 : ℚ) 4 = 12947/5000 := by
  norm_num [cayleyCoeff]

theorem cayleyCoeff_eleven_tenths_five : cayleyCoeff (11/10 : ℚ) 5 = 330517/125000 := by
  norm_num [cayleyCoeff]

/-- The closed form of `subsec:maximality-fractional` at `a = 11/10`. -/
theorem det_cayleyBlock_four (q : ℚ) :
    (cayleyBlock (11/10 : ℚ) q 4).det
      = 847 * (10847 * q ^ 2 - 23318 * q + 10847) / 125000000 := by
  rw [cayleyBlock_four, det_fin_four]
  norm_num [cayleyCoeff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
  ring

/-- Mixed Toeplitz positivity fails at `a = 11/10`, `q = 1`. -/
theorem det_cayleyBlock_four_neg : (cayleyBlock (11/10 : ℚ) 1 4).det < 0 := by
  rw [det_cayleyBlock_four]; norm_num

end Counterexample

section NotRational

variable {K : Type*} [Field K] [CharZero K]

/-- A power series is rational when some nonzero polynomial clears its
denominator. -/
def IsRationalSeries (F : K⟦X⟧) : Prop :=
  ∃ P Q : Polynomial K, Q ≠ 0 ∧ (Q : K⟦X⟧) * F = (P : K⟦X⟧)

/-- The ODE `(1 - z²) D_a' = 2a D_a`, transported to a rational representation
`D_a = P/Q`, becomes a polynomial identity in the Wronskian of `P` and `Q`. -/
theorem wronskian_ode (a : K) {P Q : Polynomial K}
    (hPQ : (Q : K⟦X⟧) * cayleySeries a = (P : K⟦X⟧)) :
    (1 - Polynomial.X ^ 2) * (Polynomial.derivative P * Q - P * Polynomial.derivative Q)
      = Polynomial.C (2 * a) * (P * Q) := by
  have key : (1 - X ^ 2 : K⟦X⟧) *
      (d⁄dX (P : K⟦X⟧) * (Q : K⟦X⟧) - (P : K⟦X⟧) * d⁄dX (Q : K⟦X⟧))
      = PowerSeries.C (2 * a) * ((P : K⟦X⟧) * (Q : K⟦X⟧)) := by
    have h1 : d⁄dX (P : K⟦X⟧) = d⁄dX ((Q : K⟦X⟧) * cayleySeries a) := by rw [hPQ]
    rw [h1, ← hPQ, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination ((Q : K⟦X⟧)) ^ 2 * cayleySeries_ode a
  have hcoe : (((1 - Polynomial.X ^ 2) *
      (Polynomial.derivative P * Q - P * Polynomial.derivative Q) : Polynomial K) : K⟦X⟧)
      = ((Polynomial.C (2 * a) * (P * Q) : Polynomial K) : K⟦X⟧) := by
    push_cast [← PowerSeries.derivative_coe]
    exact key
  exact Polynomial.coe_inj.mp hcoe

/-- Factoring `(X - c)^m` out of `P` and `(X - c)^k` out of `Q` in the
Wronskian: the whole factor `(X - c)^{m+k}` comes out, and what is left has the
multiplicity difference `m - k` as its value at `c`. -/
theorem wronskian_shift (c : K) (m k : ℕ) (P₁ Q₁ : Polynomial K) :
    (Polynomial.X - Polynomial.C c) *
        (Polynomial.derivative ((Polynomial.X - Polynomial.C c) ^ m * P₁)
              * ((Polynomial.X - Polynomial.C c) ^ k * Q₁)
          - ((Polynomial.X - Polynomial.C c) ^ m * P₁)
              * Polynomial.derivative ((Polynomial.X - Polynomial.C c) ^ k * Q₁))
      = (Polynomial.X - Polynomial.C c) ^ (m + k) *
          ((Polynomial.C (m : K) - Polynomial.C (k : K)) * (P₁ * Q₁)
            + (Polynomial.X - Polynomial.C c)
                * (Polynomial.derivative P₁ * Q₁ - P₁ * Polynomial.derivative Q₁)) := by
  have hu : Polynomial.derivative (Polynomial.X - Polynomial.C c : Polynomial K) = 1 := by simp
  have hm : Polynomial.C (m : K) * (Polynomial.X - Polynomial.C c) ^ (m - 1)
        * (Polynomial.X - Polynomial.C c)
      = Polynomial.C (m : K) * (Polynomial.X - Polynomial.C c) ^ m := by
    cases m with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  have hk : Polynomial.C (k : K) * (Polynomial.X - Polynomial.C c) ^ (k - 1)
        * (Polynomial.X - Polynomial.C c)
      = Polynomial.C (k : K) * (Polynomial.X - Polynomial.C c) ^ k := by
    cases k with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_pow, hu]
  linear_combination ((Polynomial.X - Polynomial.C c) ^ k * P₁ * Q₁) * hm
    - ((Polynomial.X - Polynomial.C c) ^ m * P₁ * Q₁) * hk

/-- `D_a` is not a rational function when `a` is not an integer.

Unconditional.  This is weaker than the non-meromorphy the paper's
`prop:app-no-finite` invokes: a Schoenberg--Edrei symbol need not be rational,
so non-rationality alone does not place `D_a` outside the spectral image. -/
theorem cayleySeries_not_rational (a : K) (ha : ∀ n : ℤ, (n : K) ≠ a) :
    ¬ IsRationalSeries (cayleySeries a) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  have hser : cayleySeries a ≠ 0 := by
    intro h
    have h0 : coeff 0 (cayleySeries a) = 1 := by simp [cayleyCoeff]
    rw [h] at h0
    simp at h0
  have hP : P ≠ 0 := by
    intro h
    rw [h] at hPQ
    simp only [Polynomial.coe_zero] at hPQ
    rcases mul_eq_zero.mp hPQ with h1 | h2
    · exact hQ (Polynomial.coe_eq_zero_iff.mp h1)
    · exact hser h2
  have hw := wronskian_ode a hPQ
  obtain ⟨m, P₁, hPfac, hP1⟩ :
      ∃ (m : ℕ) (P₁ : Polynomial K),
        (Polynomial.X - Polynomial.C (1 : K)) ^ m * P₁ = P ∧ Polynomial.eval 1 P₁ ≠ 0 :=
    ⟨P.rootMultiplicity 1, _, Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P 1,
      Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hP⟩
  obtain ⟨k, Q₁, hQfac, hQ1⟩ :
      ∃ (k : ℕ) (Q₁ : Polynomial K),
        (Polynomial.X - Polynomial.C (1 : K)) ^ k * Q₁ = Q ∧ Polynomial.eval 1 Q₁ ≠ 0 :=
    ⟨Q.rootMultiplicity 1, _, Polynomial.pow_mul_divByMonic_rootMultiplicity_eq Q 1,
      Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hQ⟩
  subst hPfac
  subst hQfac
  have hshift := wronskian_shift (1 : K) m k P₁ Q₁
  have h1x : (1 - Polynomial.X ^ 2 : Polynomial K)
      = -(Polynomial.X + Polynomial.C (1 : K)) * (Polynomial.X - Polynomial.C (1 : K)) := by
    rw [Polynomial.C_1]; ring
  have hune : (Polynomial.X - Polynomial.C (1 : K)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have key : (Polynomial.X - Polynomial.C (1 : K)) ^ (m + k) *
        (-(Polynomial.X + Polynomial.C (1 : K)) *
          ((Polynomial.C (m : K) - Polynomial.C (k : K)) * (P₁ * Q₁)
            + (Polynomial.X - Polynomial.C (1 : K)) *
              (Polynomial.derivative P₁ * Q₁ - P₁ * Polynomial.derivative Q₁)))
      = (Polynomial.X - Polynomial.C (1 : K)) ^ (m + k) *
          (Polynomial.C (2 * a) * (P₁ * Q₁)) := by
    linear_combination hw + (Polynomial.X + Polynomial.C (1 : K)) * hshift
      - (Polynomial.derivative ((Polynomial.X - Polynomial.C (1 : K)) ^ m * P₁)
            * ((Polynomial.X - Polynomial.C (1 : K)) ^ k * Q₁)
          - ((Polynomial.X - Polynomial.C (1 : K)) ^ m * P₁)
            * Polynomial.derivative ((Polynomial.X - Polynomial.C (1 : K)) ^ k * Q₁)) * h1x
  have key2 := mul_left_cancel₀ (pow_ne_zero (m + k) hune) key
  have heval := congrArg (Polynomial.eval (1 : K)) key2
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at heval
  have hne : Polynomial.eval 1 P₁ * Polynomial.eval 1 Q₁ ≠ 0 := mul_ne_zero hP1 hQ1
  have h2 : (-(2 : K) * ((m : K) - (k : K)) - 2 * a)
      * (Polynomial.eval 1 P₁ * Polynomial.eval 1 Q₁) = 0 := by linear_combination heval
  rcases mul_eq_zero.mp h2 with h | h
  · have hak : a = (k : K) - (m : K) := by linear_combination -h / 2
    exact ha ((k : ℤ) - (m : ℤ)) (by push_cast; exact hak.symm)
  · exact hne h

end NotRational

section Normalized

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients `d̂_n` of the normalized germ
`D̂_a(z) = ((1 + z/(2a))/(1 - z/(2a)))^a`, reparametrized by `s = 1/(4a²)`.

`d̂_n = d_n/(2a)^n` satisfies `n d̂_n = d̂_{n-1} + (n-2) d̂_{n-2}/(4a²)`, so in the
variable `s` it is a polynomial: the entire family is regular at every `a`, which
is what `prop:app-no-finite` perturbs through. -/
def cayleyHatOf (s : K) : ℕ → K
  | 0 => 1
  | 1 => 1
  | (n + 2) => (cayleyHatOf s (n + 1) + n * s * cayleyHatOf s n) / (n + 2)

omit [CharZero K] in
@[simp] theorem cayleyHatOf_zero (s : K) : cayleyHatOf s 0 = 1 := rfl

omit [CharZero K] in
/-- `d̂_1 = 1`: the normalization the reconstruction of `eq:dhat-mu` requires. -/
@[simp] theorem cayleyHatOf_one (s : K) : cayleyHatOf s 1 = 1 := rfl

theorem cayleyHatOf_rec (s : K) (n : ℕ) :
    ((n : K) + 2) * cayleyHatOf s (n + 2)
      = cayleyHatOf s (n + 1) + n * s * cayleyHatOf s n := by
  have h : ((n : K) + 2) ≠ 0 := by
    have : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  rw [cayleyHatOf]
  field_simp

/-- The reparametrization is the normalization: `d_n = (2a)^n d̂_n` whenever the
parameter `s` is the reciprocal `1/(4a²)`. -/
theorem cayleyCoeff_eq_hat {a s : K} (hs : 4 * a ^ 2 * s = 1) (n : ℕ) :
    cayleyCoeff a n = (2 * a) ^ n * cayleyHatOf s n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [cayleyCoeff]
    | 1 => simp [cayleyCoeff]
    | (m + 2) =>
      have hrec := cayleyHatOf_rec s m
      have hcrec := cayleyCoeff_rec a m
      have h : ((m : K) + 2) ≠ 0 := by
        have hn : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hn; exact hn
      refine mul_left_cancel₀ h ?_
      rw [hcrec, ih (m + 1) (by omega), ih m (by omega)]
      linear_combination (-(2 * a) ^ (m + 2)) * hrec
        - ((m : K) * (2 * a) ^ m * cayleyHatOf s m) * hs

/-- The reparametrization is the normalization: `d̂_n = d_n/(2a)^n`. -/
theorem cayleyHatOf_eq {a : K} (ha : a ≠ 0) (n : ℕ) :
    cayleyHatOf (1 / (4 * a ^ 2)) n = cayleyCoeff a n / (2 * a) ^ n := by
  have h2a : (2 * a) ≠ 0 := by simpa using ha
  have hp : ((2 * a) ^ n) ≠ 0 := pow_ne_zero _ h2a
  have hs : 4 * a ^ 2 * (1 / (4 * a ^ 2)) = 1 := by
    field_simp
  rw [cayleyCoeff_eq_hat hs n]
  exact (mul_div_cancel_left₀ _ hp).symm

/-- The normalized coefficient sequence extended by zero to negative indices:
the sequence `d̂(μ_a)` that `eq:Schur-mu` forms its Jacobi--Trudi determinants
from. -/
def cayleyHatOfZ (s : K) : ℤ → K := fun j => if 0 ≤ j then cayleyHatOf s j.toNat else 0

omit [CharZero K] in
theorem isCoeffSeq_cayleyHatOfZ (s : K) : IsCoeffSeq (cayleyHatOfZ s) where
  neg j hj := by simp [cayleyHatOfZ, not_le.mpr hj]
  zero := by simp [cayleyHatOfZ]

end Normalized

section Persistence

open Filter Topology

/-- `d̂_n` is a polynomial in `s`, hence continuous in `s` on all of `ℝ`. -/
theorem continuous_cayleyHatOf_aux (n : ℕ) :
    Continuous (fun s : ℝ => cayleyHatOf s n) ∧
      Continuous (fun s : ℝ => cayleyHatOf s (n + 1)) := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cayleyHatOf]
    exact (ih.2.add ((continuous_const.mul continuous_id).mul ih.1)).div_const _

theorem continuous_cayleyHatOf (n : ℕ) : Continuous (fun s : ℝ => cayleyHatOf s n) :=
  (continuous_cayleyHatOf_aux n).1

theorem continuous_cayleyHatOfZ (j : ℤ) : Continuous (fun s : ℝ => cayleyHatOfZ s j) := by
  unfold cayleyHatOfZ
  split_ifs
  · exact continuous_cayleyHatOf _
  · exact continuous_const

/-- Every Jacobi--Trudi determinant `𝒮_λ(μ_a)` of `eq:Schur-mu` is continuous in
the parameter `s = 1/(4a²)`. -/
theorem continuous_jacobiTrudi_cayleyHatOfZ {r : ℕ} (lam : Fin r → ℤ) :
    Continuous (fun s : ℝ => jacobiTrudi (cayleyHatOfZ s) lam) := by
  unfold jacobiTrudi
  exact Continuous.matrix_det (continuous_matrix fun i j => continuous_cayleyHatOfZ _)

/-- The parameter map `a ↦ 1/(4a²)` is continuous away from the origin. -/
theorem continuousAt_param {M : ℝ} (hM : M ≠ 0) :
    ContinuousAt (fun a : ℝ => 1 / (4 * a ^ 2)) M := by
  refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
  positivity

/-- Persistence: finitely many strict inequalities, each continuous at `M`,
survive on a neighborhood of `M`. -/
theorem eventually_forall_pos {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ} {M : ℝ}
    (hc : ∀ i, ContinuousAt (F i) M) (hp : ∀ i, 0 < F i M) :
    ∀ᶠ a in 𝓝 M, ∀ i, 0 < F i a := by
  rw [eventually_all]
  exact fun i => (hc i).preimage_mem_nhds (Ioi_mem_nhds (hp i))

/-- Every neighborhood of a positive integer contains a noninteger point above
it. -/
theorem exists_noninteger_mem {M : ℕ} (hM : 1 ≤ M) {p : ℝ → Prop}
    (hp : ∀ᶠ a in 𝓝 (M : ℝ), p a) :
    ∃ a : ℝ, 1 < a ∧ (∀ n : ℤ, (n : ℝ) ≠ a) ∧ p a := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨(M : ℝ) + min (ε / 2) (1 / 2), ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    linarith
  · intro n hn
    have hδ0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hδ1 : min (ε / 2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hcast : ((n - (M : ℤ) : ℤ) : ℝ) = min (ε / 2) (1 / 2) := by push_cast; linarith [hn]
    have hpos : (0 : ℤ) < n - (M : ℤ) := by
      have : (0 : ℝ) < ((n - (M : ℤ) : ℤ) : ℝ) := by rw [hcast]; exact hδ0
      exact_mod_cast this
    have hlt : (n - (M : ℤ) : ℤ) < 1 := by
      have : ((n - (M : ℤ) : ℤ) : ℝ) < 1 := by rw [hcast]; exact hδ1
      exact_mod_cast this
    omega
  · refine hball ?_
    have hδ0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hδε : min (ε / 2) (1 / 2) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    rw [Real.dist_eq]
    rw [show (M : ℝ) + min (ε / 2) (1 / 2) - (M : ℝ) = min (ε / 2) (1 / 2) by ring,
      abs_of_pos hδ0]
    exact hδε

/-- The persistence half of `prop:app-no-finite`.

The supersymmetric hook criterion is the hypothesis `hhook`: at the integer `M`
the germ `D̂_M` is the rational Schoenberg--Edrei product with `M` numerator and
`M` denominator factors, and every partition of the finite family lies strictly
inside the `(M,M)` hook, so its Jacobi--Trudi determinant is positive.  What is
proved here is that those finitely many strict inequalities persist to a
noninteger `a > 1`, at which the germ `D_a` is not rational.

The paper's remaining step, that `μ_a` is outside the spectral image, needs the
branch points of `D̂_a` at `z = ±2a` and hence non-meromorphy, which is not
formalized; `cayleySeries_not_rational` supplies only the weaker exclusion. -/
theorem exists_noninteger_of_jacobiTrudi_pos
    {ι : Type*} [Finite ι] {r : ι → ℕ} (lam : ∀ i, Fin (r i) → ℤ) {M : ℕ} (hM : 1 ≤ M)
    (hhook : ∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * (M : ℝ) ^ 2))) (lam i)) :
    ∃ a : ℝ, 1 < a ∧ (∀ n : ℤ, (n : ℝ) ≠ a) ∧
      (∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * a ^ 2))) (lam i)) ∧
      ¬ IsRationalSeries (cayleySeries a) := by
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hc : ∀ i, ContinuousAt
      (fun a : ℝ => jacobiTrudi (cayleyHatOfZ (1 / (4 * a ^ 2))) (lam i)) (M : ℝ) := fun i =>
    ((continuous_jacobiTrudi_cayleyHatOfZ (lam i)).continuousAt).comp (continuousAt_param hM0)
  obtain ⟨a, ha1, hanint, hapos⟩ :=
    exists_noninteger_mem hM (eventually_forall_pos hc hhook)
  exact ⟨a, ha1, hanint, hapos, cayleySeries_not_rational a hanint⟩

/-- The single-box partition has Jacobi--Trudi determinant `d̂_1 = 1` at every
parameter. -/
theorem jacobiTrudi_singleBox (s : ℝ) : jacobiTrudi (cayleyHatOfZ s) ![(1 : ℤ)] = 1 := by
  simp [jacobiTrudi, cayleyHatOfZ, Matrix.det_unique]

/-- The hypothesis of `exists_noninteger_of_jacobiTrudi_pos` is satisfiable, so
the conclusion is not vacuous. -/
theorem exists_noninteger_jacobiTrudi_pos_singleBox :
    ∃ a : ℝ, 1 < a ∧ (∀ n : ℤ, (n : ℝ) ≠ a) ∧
      0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * a ^ 2))) ![(1 : ℤ)] ∧
      ¬ IsRationalSeries (cayleySeries a) := by
  obtain ⟨a, h1, h2, h3, h4⟩ :=
    exists_noninteger_of_jacobiTrudi_pos (ι := Unit) (r := fun _ => 1)
      (fun _ => ![(1 : ℤ)]) (M := 1) le_rfl
      (fun _ => by rw [jacobiTrudi_singleBox]; norm_num)
  exact ⟨a, h1, h2, h3 (), h4⟩

end Persistence

section Density

open Real

/-- `1 - 2r²cos 2θ + r⁴` is a sum of two squares. -/
theorem cayley_denom_eq (r θ : ℝ) :
    1 - 2 * r ^ 2 * Real.cos (2 * θ) + r ^ 4
      = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']
  ring

/-- The denominator of `eq:app-fractional-density` is `|1 - r²e^{2iθ}|²`. -/
theorem cayley_denom_normSq (r θ : ℝ) :
    1 - 2 * r ^ 2 * Real.cos (2 * θ) + r ^ 4
      = Complex.normSq (1 - (r : ℂ) ^ 2 * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination (-(r ^ 4)) * Real.sin_sq_add_cos_sq (2 * θ)

/-- The denominator vanishes only at `r = 1`, `sin θ = 0`. -/
theorem cayley_denom_eq_zero_iff {r θ : ℝ} (hr : 0 < r) :
    1 - 2 * r ^ 2 * Real.cos (2 * θ) + r ^ 4 = 0 ↔ r = 1 ∧ Real.sin θ = 0 := by
  rw [cayley_denom_eq]
  constructor
  · intro h
    have h1 : (1 - r ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - r ^ 2), sq_nonneg (Real.sin θ)]
    have h2 : Real.sin θ ^ 2 = 0 := by nlinarith [sq_nonneg (1 - r ^ 2), sq_nonneg (Real.sin θ)]
    refine ⟨?_, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2⟩
    have : r ^ 2 = 1 := by nlinarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1]
    nlinarith
  · rintro ⟨hr1, hs⟩
    rw [hr1, hs]; ring

/-- Strict positivity of the denominator on the open angular range. -/
theorem cayley_denom_pos {r θ : ℝ} (hr : 0 < r) (h0 : 0 < θ) (hpi : θ < π) :
    0 < 1 - 2 * r ^ 2 * Real.cos (2 * θ) + r ^ 4 := by
  rw [cayley_denom_eq]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have h2 : 0 < 4 * r ^ 2 * Real.sin θ ^ 2 := by positivity
  nlinarith [sq_nonneg (1 - r ^ 2)]

/-- `θ_a = π/a` lies strictly inside `(0, π)` for `a > 1`. -/
theorem cayley_angle_mem {a : ℝ} (ha : 1 < a) : 0 < π / a ∧ π / a < π := by
  have ha0 : 0 < a := by linarith
  exact ⟨div_pos Real.pi_pos ha0, div_lt_self Real.pi_pos ha⟩

/-- `r_a(x) = ((1-x)/x)^{1/a}`. -/
noncomputable def cayleyRadius (a x : ℝ) : ℝ := ((1 - x) / x) ^ (1 / a)

theorem cayleyRadius_pos {a x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < cayleyRadius a x :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hx0) _

/-- The density of `eq:app-fractional-density`. -/
noncomputable def cayleyDensity (a x : ℝ) : ℝ :=
  2 * cayleyRadius a x * (1 + cayleyRadius a x ^ 2) * Real.sin (π / a) /
    (π * a * x * (1 - x) *
      (1 - 2 * cayleyRadius a x ^ 2 * Real.cos (2 * (π / a)) + cayleyRadius a x ^ 4))

/-- `eq:app-fractional-density` is strictly positive on `(0,1)` for `a > 1`. -/
theorem cayleyDensity_pos {a x : ℝ} (ha : 1 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < cayleyDensity a x := by
  obtain ⟨hθ0, hθπ⟩ := cayley_angle_mem ha
  have hr : 0 < cayleyRadius a x := cayleyRadius_pos hx0 hx1
  have hs : 0 < Real.sin (π / a) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hden : 0 < 1 - 2 * cayleyRadius a x ^ 2 * Real.cos (2 * (π / a))
      + cayleyRadius a x ^ 4 := cayley_denom_pos hr hθ0 hθπ
  have ha0 : 0 < a := by linarith
  have hx1' : 0 < 1 - x := by linarith
  unfold cayleyDensity
  have hnum : 0 < 2 * cayleyRadius a x * (1 + cayleyRadius a x ^ 2) * Real.sin (π / a) := by
    positivity
  have hd : 0 < π * a * x * (1 - x) * (1 - 2 * cayleyRadius a x ^ 2 * Real.cos (2 * (π / a))
      + cayleyRadius a x ^ 4) := by
    have := Real.pi_pos
    positivity
  exact div_pos hnum hd

end Density

end EdreiRecon
