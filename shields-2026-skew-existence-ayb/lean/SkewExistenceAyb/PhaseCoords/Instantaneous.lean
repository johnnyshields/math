/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Instantaneous functions of static coordinates

The part of `subsec:phase-coordinates` around `eq:instantaneous` that is pure algebra.  The static
coefficients are variables of a coefficient ring `A`, with a derivation `δ l` for the coefficient of
age `l` of one static series.  A series `φ` in the period variable is *retimed* with partial
derivative `ψ` if `δ l φ = T ^ l * ψ` for every `l`: a derivative at age `l` contributes the factor
`T ^ l` times the instantaneous derivative.

Retimed series are closed under sums, products, inverses and the solution of linear systems whose
matrix is invertible at `T = 0`, so the solution of such a system is regular at `T = 0` and retimed.
The opposed phase equations of a strip are not set up here.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset Matrix

variable {A : Type*} [CommRing A]

/-- The coefficientwise action of a derivation on power series. -/
noncomputable def D (d : Derivation ℤ A A) (φ : PowerSeries A) : PowerSeries A :=
  mk fun n => d (coeff n φ)

@[simp]
theorem coeff_D (d : Derivation ℤ A A) (φ : PowerSeries A) (n : ℕ) :
    coeff n (D d φ) = d (coeff n φ) := coeff_mk _ _

variable (d : Derivation ℤ A A)

@[simp]
theorem D_zero : D d 0 = 0 := by
  ext n
  simp

theorem D_add (φ ψ : PowerSeries A) : D d (φ + ψ) = D d φ + D d ψ := by
  ext n
  simp

theorem D_sub (φ ψ : PowerSeries A) : D d (φ - ψ) = D d φ - D d ψ := by
  ext n
  simp

theorem D_sum {ι : Type*} (s : Finset ι) (φ : ι → PowerSeries A) :
    D d (∑ i ∈ s, φ i) = ∑ i ∈ s, D d (φ i) := by
  ext n
  simp [map_sum]

theorem D_mul (φ ψ : PowerSeries A) : D d (φ * ψ) = φ * D d ψ + D d φ * ψ := by
  ext n
  simp only [coeff_D, map_add, coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p _ => mul_comm _ _

@[simp]
theorem D_one : D d 1 = 0 := by
  ext n
  rw [coeff_D, coeff_one]
  split_ifs <;> simp

@[simp]
theorem D_X_pow (a : ℕ) : D d (X ^ a) = 0 := by
  ext n
  rw [coeff_D, coeff_X_pow]
  split_ifs <;> simp

/-- A series whose coefficients the derivation kills is a constant for `D`. -/
theorem D_mul_of_const {b : PowerSeries A} (hb : ∀ i, d (coeff i b) = 0) (φ : PowerSeries A) :
    D d (b * φ) = b * D d φ := by
  have : D d b = 0 := by
    ext n
    rw [coeff_D, hb, map_zero]
  rw [D_mul, this, zero_mul, add_zero]

/-- **The differentiation rule of `eq:instantaneous`** for ages below `n`: a derivative at age `l`
contributes `T ^ l` times the instantaneous derivative `ψ`.  The bound is the horizon: a word has
static coefficients at finitely many ages only. -/
def Retimed (n : ℕ) (δ : ℕ → Derivation ℤ A A) (φ ψ : PowerSeries A) : Prop :=
  ∀ l < n, D (δ l) φ = X ^ l * ψ

variable {N : ℕ} {δ : ℕ → Derivation ℤ A A} {φ φ' ψ ψ' : PowerSeries A}

theorem Retimed.const (h : ∀ l i, δ l (coeff i φ) = 0) : Retimed N δ φ 0 := fun l _ => by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_D, h, mul_zero, map_zero]

theorem Retimed.add (h : Retimed N δ φ ψ) (h' : Retimed N δ φ' ψ') :
    Retimed N δ (φ + φ') (ψ + ψ') := fun l hl => by
  rw [D_add, h l hl, h' l hl, mul_add]

theorem Retimed.sub (h : Retimed N δ φ ψ) (h' : Retimed N δ φ' ψ') :
    Retimed N δ (φ - φ') (ψ - ψ') := fun l hl => by
  rw [D_sub, h l hl, h' l hl, mul_sub]

theorem Retimed.mul (h : Retimed N δ φ ψ) (h' : Retimed N δ φ' ψ') :
    Retimed N δ (φ * φ') (φ * ψ' + ψ * φ') := fun l hl => by
  rw [D_mul, h l hl, h' l hl]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Regularity at `T = 0`**: a linear system over power series whose matrix is invertible at
`T = 0` has exactly one solution among power series. -/
theorem existsUnique_solution (M : Matrix n n (PowerSeries A))
    (h0 : IsUnit (M.map (constantCoeff (R := A))).det) (y : n → PowerSeries A) :
    ∃! x : n → PowerSeries A, M *ᵥ x = y := by
  have hM : IsUnit M.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    exact h0
  refine ⟨M⁻¹ *ᵥ y, ?_, fun x hx => ?_⟩
  · change M *ᵥ (M⁻¹ *ᵥ y) = y
    rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  · rw [← hx, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

/-- **The solution of a retimed system is retimed.**  Its instantaneous derivative is obtained by
differentiating the system. -/
theorem retimed_solution {M Mψ : Matrix n n (PowerSeries A)} {x y yψ : n → PowerSeries A}
    (h0 : IsUnit (M.map (constantCoeff (R := A))).det) (hx : M *ᵥ x = y)
    (hM : ∀ i j, Retimed N δ (M i j) (Mψ i j)) (hy : ∀ i, Retimed N δ (y i) (yψ i)) :
    ∀ i, Retimed N δ (x i) ((M⁻¹ *ᵥ (yψ - Mψ *ᵥ x)) i) := by
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    exact h0
  intro i l hl
  have key : M *ᵥ (fun j => D (δ l) (x j)) = (X ^ l : PowerSeries A) • (yψ - Mψ *ᵥ x) := by
    funext k
    have h1 : D (δ l) ((M *ᵥ x) k) = D (δ l) (y k) := by rw [hx]
    rw [hy k l hl] at h1
    simp only [mulVec, dotProduct] at h1 ⊢
    rw [D_sum] at h1
    simp only [D_mul, hM _ _ l hl] at h1
    rw [sum_add_distrib] at h1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, ← h1]
    simp only [mulVec, dotProduct, mul_sum, mul_assoc]
    ring
  have h2 := congrArg (fun v => (M⁻¹ *ᵥ v) i) key
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul, Pi.smul_apply,
    smul_eq_mul] using h2

/-! ### The polynomial model -/

section Model

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The static series of the argument `i`, with independent coefficients. -/
noncomputable def staticSeries (i : ι) : PowerSeries (MvPolynomial (ι × ℕ) R) :=
  mk fun a => MvPolynomial.X (i, a)

/-- The derivatives in the coefficients of the static argument `j`. -/
noncomputable def staticDeriv (j : ι) (l : ℕ) :
    Derivation ℤ (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) where
  toFun x := MvPolynomial.pderiv (j, l) x
  map_add' := map_add _
  map_smul' n x := map_zsmul (MvPolynomial.pderiv (j, l)) n x
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' a b := (MvPolynomial.pderiv (j, l)).leibniz a b

omit [DecidableEq ι] in
@[simp]
theorem staticDeriv_apply (j : ι) (l : ℕ) (x : MvPolynomial (ι × ℕ) R) :
    staticDeriv j l x = MvPolynomial.pderiv (j, l) x := rfl

/-- A static series is retimed: its instantaneous derivative in its own argument is one. -/
theorem retimed_staticSeries (i j : ι) :
    Retimed N (staticDeriv j) (staticSeries (R := R) i) (if i = j then 1 else 0) := fun l _ => by
  refine PowerSeries.ext fun n => ?_
  refine (coeff_D (staticDeriv j l) (staticSeries (R := R) i) n).trans ?_
  have : staticDeriv j l (coeff n (staticSeries (R := R) i)) =
      MvPolynomial.pderiv (j, l) (MvPolynomial.X (i, n) : MvPolynomial (ι × ℕ) R) := by
    rw [staticSeries, coeff_mk]
    rfl
  refine this.trans ?_
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp [coeff_X_pow]
  · rw [ite_eq_right h, ite_eq_right (by simp [h]), mul_zero, map_zero]

end Model

end SkewExistenceAyb.PhaseCoords
