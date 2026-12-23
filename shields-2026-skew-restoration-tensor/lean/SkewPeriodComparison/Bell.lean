-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/Bell.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/Bell.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/Bell.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.PNat.Basic

/-!
# Frobenius iterates of a derivation

Formalizes `shields-2026-skew-period-comparison.tex`, «Hall tails and cross-type comparison»
(`sec:cross`, `lem:bell`).
In characteristic `ℓ`, the `ℓ ^ e`-th iterate of a derivation `D` is a derivation, and for a unit
`x` with `G = D x / x` one has `D^[ℓ ^ e] x / x = ∑_{i ≤ e} (D^[ℓ ^ i - 1] G) ^ (ℓ ^ (e - i))`;
the Hall derivations `δ_s : h_j ↦ h_{j-s}` on `MvPolynomial ℕ+ R` satisfy
`δ_s^[ℓ ^ e] = δ_{ℓ ^ e s}`.

Sorry-free.
-/

namespace SkewPeriodComparison

open Finset

section Leibniz

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (D : Derivation A R R)

/-- General Leibniz formula for the iterates of a derivation. -/
theorem iterate_leibniz (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : R) * ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_antidiagonal_choose_succ_mul (fun i j => (⇑D)^[i] a * (⇑D)^[j] b),
      ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add (n := n) (a := ij.2) (b := ij.1) (by omega)]
    simp only [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul, mul_zero, add_zero,
      Function.iterate_succ_apply']
    ring

theorem iterate_eq_pow_apply (n : ℕ) (a : R) :
    (⇑D)^[n] a = ((D : Module.End A R) ^ n) a := by
  rw [Module.End.pow_apply]
  rfl

theorem iterate_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → R) :
    (⇑D)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (⇑D)^[n] (f i) := by
  simp only [iterate_eq_pow_apply, map_sum]

end Leibniz

section Frobenius

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
  [CharP R ℓ]

/-- In characteristic `ℓ`, the `ℓ ^ e`-th iterate of a derivation satisfies the Leibniz rule:
the middle binomial coefficients of the general Leibniz formula vanish. -/
theorem iterate_pow_char_leibniz (D : Derivation A R R) (e : ℕ) (a b : R) :
    (⇑D)^[ℓ ^ e] (a * b) = a * (⇑D)^[ℓ ^ e] b + b * (⇑D)^[ℓ ^ e] a := by
  have hp : ℓ.Prime := hℓ.out
  have hpe : ℓ ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [iterate_leibniz, Finset.sum_eq_add_of_mem (0, ℓ ^ e) (ℓ ^ e, 0)
    (by simp) (by simp) (by simp [hpe.symm])]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
      Nat.choose_self]
    ring
  · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
    rw [mem_antidiagonal] at hij
    have hi0 : i ≠ 0 := by rintro rfl; simp_all
    have hie : i ≠ ℓ ^ e := by rintro rfl; simp_all
    rw [(CharP.cast_eq_zero_iff R ℓ _).2 (hp.dvd_choose_pow hi0 hie), zero_mul]

/-- The `ℓ ^ e`-th iterate of a derivation in characteristic `ℓ`, as a derivation. -/
noncomputable def frobeniusIterate (D : Derivation A R R) (e : ℕ) : Derivation A R R :=
  Derivation.mk' ((D : Module.End A R) ^ (ℓ ^ e)) fun a b => by
    rw [← iterate_eq_pow_apply, ← iterate_eq_pow_apply, ← iterate_eq_pow_apply]
    exact iterate_pow_char_leibniz ℓ D e a b

theorem coe_frobeniusIterate (D : Derivation A R R) (e : ℕ) :
    ⇑(frobeniusIterate ℓ D e) = (⇑D)^[ℓ ^ e] := by
  funext a
  exact (iterate_eq_pow_apply D _ a).symm

omit hℓ in
/-- A derivation kills every `ℓ`-th power, and so does each of its positive iterates. -/
theorem iterate_pow_char_eq_zero (D : Derivation A R R) {n : ℕ} (hn : 1 ≤ n) (y : R) :
    (⇑D)^[n] (y ^ ℓ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero,
    zero_mul]
  exact Function.iterate_fixed (map_zero D) m

end Frobenius

section Bell

open Polynomial

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R)

/-- The derivation `D` applied coefficientwise to `R[X]`. -/
noncomputable def liftPoly : Derivation ℤ R[X] R[X] :=
  letI : Differential R := ⟨D⟩
  Differential.mapCoeffs

theorem coeff_liftPoly (p : R[X]) (n : ℕ) : (liftPoly D p).coeff n = D (p.coeff n) := rfl

theorem liftPoly_C (a : R) : liftPoly D (C a) = C (D a) := by
  ext n
  rw [coeff_liftPoly, coeff_C, coeff_C]
  split_ifs <;> simp

theorem derivative_liftPoly (p : R[X]) :
    derivative (liftPoly D p) = liftPoly D (derivative p) := by
  ext n
  rw [coeff_derivative, coeff_liftPoly, coeff_liftPoly, coeff_derivative, Derivation.leibniz]
  have : D ((n : R) + 1) = 0 := by
    rw [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
  rw [this, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem natDegree_liftPoly_le (p : R[X]) : (liftPoly D p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_liftPoly, coeff_eq_zero_of_natDegree_lt hN, map_zero]

theorem eval_one_liftPoly (p : R[X]) : (liftPoly D p).eval 1 = D (p.eval 1) := by
  rw [eval_eq_sum_range' (n := p.natDegree + 1)
      (lt_of_le_of_lt (natDegree_liftPoly_le D p) (Nat.lt_succ_self _)),
    eval_eq_sum_range' (n := p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  simp [coeff_liftPoly]

/-- The deformed Bell polynomials: `bellPoly D G n` evaluated at `1` is `D^[n] x / x` when
`D x = G x`, and the variable `X` scales `G`. -/
noncomputable def bellPoly (G : R) : ℕ → R[X]
  | 0 => 1
  | n + 1 => liftPoly D (bellPoly G n) + C G * X * bellPoly G n

variable (G : R)

theorem coeff_bellPoly_succ_zero (n : ℕ) :
    (bellPoly D G (n + 1)).coeff 0 = D ((bellPoly D G n).coeff 0) := by
  simp [bellPoly, coeff_liftPoly, mul_assoc]

theorem coeff_bellPoly_succ_succ (n k : ℕ) :
    (bellPoly D G (n + 1)).coeff (k + 1) =
      D ((bellPoly D G n).coeff (k + 1)) + G * (bellPoly D G n).coeff k := by
  simp [bellPoly, coeff_liftPoly, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem coeff_bellPoly_of_lt {n k : ℕ} (h : n < k) : (bellPoly D G n).coeff k = 0 := by
  induction n generalizing k with
  | zero => simp [bellPoly, coeff_one, Nat.pos_iff_ne_zero.1 h]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [coeff_bellPoly_succ_succ, ih (by omega), ih (by omega), map_zero, mul_zero, add_zero]

theorem coeff_bellPoly_self (n : ℕ) : (bellPoly D G n).coeff n = G ^ n := by
  induction n with
  | zero => simp [bellPoly]
  | succ n ih =>
    rw [coeff_bellPoly_succ_succ, coeff_bellPoly_of_lt D G (Nat.lt_succ_self n), ih, map_zero,
      zero_add, pow_succ, mul_comm]

theorem coeff_bellPoly_succ_zero_eq (n : ℕ) : (bellPoly D G (n + 1)).coeff 0 = 0 := by
  induction n with
  | zero => simp [bellPoly]
  | succ n ih => rw [coeff_bellPoly_succ_zero, ih, map_zero]

theorem natDegree_bellPoly_le (n : ℕ) : (bellPoly D G n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hN => coeff_bellPoly_of_lt D G hN

theorem iterate_eq_eval_bellPoly {x : R} (hG : D x = G * x) (n : ℕ) :
    (⇑D)^[n] x = (bellPoly D G n).eval 1 * x := by
  induction n with
  | zero => simp [bellPoly]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hG]
    simp only [bellPoly, eval_add, eval_mul, eval_C, eval_X, eval_one_liftPoly]
    ring

private theorem derivative_C_mul_X_mul (a : R) (p : R[X]) :
    derivative (C a * X * p) = C a * p + C a * X * derivative p := by
  simp [derivative_mul]

/-- Differentiating in the deformation variable gives a binomial Bell-type recursion. -/
theorem derivative_bellPoly_succ (n : ℕ) :
    derivative (bellPoly D G (n + 1)) =
      ∑ ij ∈ antidiagonal n,
        ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2) := by
  induction n with
  | zero => simp [bellPoly, derivative_mul]
  | succ n ih =>
    set S := ∑ ij ∈ antidiagonal n,
        ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2) with hS
    have hlhs : derivative (bellPoly D G (n + 1 + 1)) =
        liftPoly D S + (C G * bellPoly D G (n + 1) + C G * X * S) := by
      rw [show bellPoly D G (n + 1 + 1) =
          liftPoly D (bellPoly D G (n + 1)) + C G * X * bellPoly D G (n + 1) from rfl,
        derivative_add, derivative_liftPoly, derivative_C_mul_X_mul, ih]
    have hsplit : ∑ ij ∈ antidiagonal (n + 1),
        ((n + 1 + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2) =
        (∑ ij ∈ antidiagonal (n + 1),
          ((n + 1).choose ij.1 : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2)) +
        ∑ ij ∈ antidiagonal (n + 1),
          ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ij _ => ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
    have hA : ∑ ij ∈ antidiagonal (n + 1),
        ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2) =
        ∑ ij ∈ antidiagonal n,
          ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G (ij.2 + 1)) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp [Nat.choose_succ_self]
    have hB : ∑ ij ∈ antidiagonal (n + 1),
        ((n + 1).choose ij.1 : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G ij.2) =
        C G * bellPoly D G (n + 1) + ∑ ij ∈ antidiagonal n,
          ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1 + 1] G) * bellPoly D G ij.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp
    have key : liftPoly D S + C G * X * S =
        (∑ ij ∈ antidiagonal n,
          ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1 + 1] G) * bellPoly D G ij.2)) +
        ∑ ij ∈ antidiagonal n,
          ((n + 1).choose (ij.1 + 1) : R[X]) * (C ((⇑D)^[ij.1] G) * bellPoly D G (ij.2 + 1)) := by
      rw [hS, map_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ij _ => ?_
      simp only [Derivation.leibniz, Derivation.map_natCast, liftPoly_C, smul_eq_mul,
        Function.iterate_succ_apply', bellPoly]
      ring
    rw [hlhs, hsplit, hA, hB]
    linear_combination key

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [CharP R ℓ]

theorem derivative_bellPoly_char :
    derivative (bellPoly D G ℓ) = C ((⇑D)^[ℓ - 1] G) := by
  have hp : ℓ.Prime := hℓ.out
  obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by have := hp.pos; omega⟩
  rw [hn, derivative_bellPoly_succ, Finset.sum_eq_single (n, 0)]
  · simp [bellPoly]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hi : i < n := by
      rcases Nat.lt_or_ge i n with h | h
      · exact h
      · exact absurd (by ext <;> simp <;> omega) hne
    have : ((n + 1).choose (i + 1) : R[X]) = 0 := by
      rw [CharP.cast_eq_zero_iff R[X] ℓ, hn]
      exact (hn ▸ hp).dvd_choose_self (by omega) (by omega)
    simp [this]
  · simp

theorem coeff_bellPoly_char_of_lt {k : ℕ} (hk1 : 2 ≤ k) (hk : k < ℓ) :
    (bellPoly D G ℓ).coeff k = 0 := by
  have hp : ℓ.Prime := hℓ.out
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have h := congrArg (coeff · k) (derivative_bellPoly_char D G ℓ)
  simp only [coeff_derivative, coeff_C, ite_eq_right (by omega : k ≠ 0)] at h
  have hu : IsUnit ((k : R) + 1) := by
    rw [← Nat.cast_succ, CharP.isUnit_natCast_iff hp]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hk
  exact (hu.mul_left_eq_zero).1 h

theorem coeff_one_bellPoly_char : (bellPoly D G ℓ).coeff 1 = (⇑D)^[ℓ - 1] G := by
  have h := congrArg (coeff · 0) (derivative_bellPoly_char D G ℓ)
  simpa [coeff_derivative] using h

/-- The two-term Bell identity in characteristic `ℓ`:
`(bellPoly D G ℓ)(1) = D^[ℓ - 1] G + G ^ ℓ`.

**Differs from the paper's route.** The paper reads the two surviving terms off the Bell
expansion, whose intermediate set-partition coefficients are divisible by `ℓ`; here the
coefficients of `X ^ k`, `2 ≤ k < ℓ`, are killed instead by `derivative_bellPoly_succ`, whose
binomials `ℓ.choose (i + 1)`, `i + 1 < ℓ`, vanish, leaving `k · c_k = 0` with `k` a unit. -/
theorem eval_one_bellPoly_char :
    (bellPoly D G ℓ).eval 1 = (⇑D)^[ℓ - 1] G + G ^ ℓ := by
  have hp : ℓ.Prime := hℓ.out
  have h2 := hp.two_le
  rw [eval_eq_sum_range' (n := ℓ + 1)
      (lt_of_le_of_lt (natDegree_bellPoly_le D G ℓ) (Nat.lt_succ_self _)),
    Finset.sum_eq_add_of_mem 1 ℓ (by simp; omega) (by simp) (by omega)]
  · simp [coeff_one_bellPoly_char, coeff_bellPoly_self]
  · intro k hk ⟨hk1, hkl⟩
    rw [Finset.mem_range] at hk
    rcases Nat.lt_or_ge k 2 with h | h
    · have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      rw [hn, coeff_bellPoly_succ_zero_eq, zero_mul]
    · rw [coeff_bellPoly_char_of_lt D G ℓ h (by omega), zero_mul]

/-- `D^[ℓ] x / x = D^[ℓ - 1] G + G ^ ℓ` for `G = D x / x`. -/
theorem iterate_char_div (x : Rˣ) :
    (⇑D)^[ℓ] x * ↑x⁻¹ = (⇑D)^[ℓ - 1] (D x * ↑x⁻¹) + (D x * ↑x⁻¹) ^ ℓ := by
  have hG : D x = (D x * ↑x⁻¹) * x := by rw [mul_assoc, Units.inv_mul, mul_one]
  rw [iterate_eq_eval_bellPoly D _ hG, mul_assoc, Units.mul_inv, mul_one,
    eval_one_bellPoly_char]

/-- Frobenius iterates of a derivation at a unit: for `G = D x / x`,
`D^[ℓ ^ e] x / x = ∑_{i ≤ e} (D^[ℓ ^ i - 1] G) ^ (ℓ ^ (e - i))`. -/
theorem iterate_pow_char_div (x : Rˣ) (e : ℕ) :
    (⇑D)^[ℓ ^ e] x * ↑x⁻¹ =
      ∑ i ∈ range (e + 1), ((⇑D)^[ℓ ^ i - 1] (D x * ↑x⁻¹)) ^ (ℓ ^ (e - i)) := by
  have hp : ℓ.Prime := hℓ.out
  induction e with
  | zero => simp
  | succ e ih =>
    set G := D x * ↑x⁻¹
    have h := iterate_char_div (frobeniusIterate ℓ D e) ℓ x
    rw [coe_frobeniusIterate, ih, ← Function.iterate_mul, ← Function.iterate_mul,
      ← pow_succ] at h
    have hN : 1 ≤ ℓ ^ e * (ℓ - 1) :=
      Nat.one_le_iff_ne_zero.2
        (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by have := hp.one_lt; omega))
    have hidx : ℓ ^ e * (ℓ - 1) + (ℓ ^ e - 1) = ℓ ^ (e + 1) - 1 := by
      have hq : 1 ≤ ℓ ^ e := Nat.one_le_pow _ _ hp.pos
      have h1 : 1 ≤ ℓ := hp.one_lt.le
      have h3 : 1 ≤ ℓ ^ e * ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [pow_succ]
      zify [h1, hq, h3]
      ring
    have hfirst : (⇑D)^[ℓ ^ e * (ℓ - 1)]
        (∑ i ∈ range (e + 1), ((⇑D)^[ℓ ^ i - 1] G) ^ (ℓ ^ (e - i))) =
        (⇑D)^[ℓ ^ (e + 1) - 1] G := by
      rw [iterate_sum, sum_range_succ, Nat.sub_self, pow_zero, pow_one,
        ← Function.iterate_add_apply, hidx, add_eq_right]
      refine sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      obtain ⟨m, hm⟩ : ∃ m, e - i = m + 1 := ⟨e - i - 1, by omega⟩
      rw [hm, pow_succ, pow_mul]
      exact iterate_pow_char_eq_zero ℓ D hN _
    have hsecond : (∑ i ∈ range (e + 1), ((⇑D)^[ℓ ^ i - 1] G) ^ (ℓ ^ (e - i))) ^ ℓ =
        ∑ i ∈ range (e + 1), ((⇑D)^[ℓ ^ i - 1] G) ^ (ℓ ^ (e + 1 - i)) := by
      rw [sum_pow_char]
      refine sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [← pow_mul, ← pow_succ, show e - i + 1 = e + 1 - i by omega]
    rw [h, hfirst, hsecond, sum_range_succ _ (e + 1), Nat.sub_self, pow_zero, pow_one, add_comm]

end Bell

section Hall

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Complete homogeneous generators `h_k`: `h_0 = 1`, `h_k = X k` for `k > 0`, `h_k = 0` for
`k < 0`. -/
noncomputable def hallGen (k : ℤ) : MvPolynomial ℕ+ R :=
  if hk : 0 < k then X ⟨k.toNat, by omega⟩ else if k = 0 then 1 else 0

theorem hallGen_coe (j : ℕ+) : hallGen (R := R) ((j : ℕ) : ℤ) = X j := by
  have hj : (0 : ℤ) < ((j : ℕ) : ℤ) := by exact_mod_cast j.pos
  rw [hallGen, dite_eq_left hj]
  congr 1

theorem hallGen_of_neg {k : ℤ} (hk : k < 0) : hallGen (R := R) k = 0 := by
  rw [hallGen, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- The Hall derivation `X j ↦ h (j - s)` over a coefficient ring `R`. -/
noncomputable def hallDerivationR (s : ℕ) :
    Derivation R (MvPolynomial ℕ+ R) (MvPolynomial ℕ+ R) :=
  mkDerivation R fun j => hallGen ((j : ℕ) - (s : ℤ))

theorem hallDerivationR_X (s : ℕ) (j : ℕ+) :
    hallDerivationR (R := R) s (X j) = hallGen ((j : ℕ) - (s : ℤ)) :=
  mkDerivation_X _ _ _

theorem hallDerivationR_hallGen {s : ℕ} (hs : 0 < s) (m : ℤ) :
    hallDerivationR (R := R) s (hallGen m) = hallGen (m - s) := by
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [hallGen_of_neg h, map_zero, hallGen_of_neg (by omega)]
  · rw [hallGen, dite_eq_right (lt_irrefl 0), ite_eq_left_iff.2 (fun h => absurd rfl h),
      Derivation.map_one_eq_zero, hallGen_of_neg (by omega)]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have hn : 0 < n := by omega
    have hX : hallGen (R := R) (n : ℤ) = X (⟨n, hn⟩ : ℕ+) := hallGen_coe ⟨n, hn⟩
    rw [hX]
    exact hallDerivationR_X s ⟨n, hn⟩

theorem iterate_hallDerivationR_X (s n : ℕ) (j : ℕ+) :
    (⇑(hallDerivationR (R := R) s))^[n] (X j) = hallGen ((j : ℕ) - ((n * s : ℕ) : ℤ)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hfix : hallDerivationR (R := R) 0 (X j) = X j := by
      rw [hallDerivationR_X, Nat.cast_zero, sub_zero, hallGen_coe]
    rw [Function.iterate_fixed hfix, mul_zero, Nat.cast_zero, sub_zero, hallGen_coe]
  · induction n with
    | zero => simp [hallGen_coe]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hallDerivationR_hallGen hs]
      congr 1
      push_cast
      ring

variable (ℓ : ℕ) [Fact ℓ.Prime] [CharP R ℓ]

/-- `δ_s^[ℓ ^ e] = δ_{ℓ ^ e s}` on `MvPolynomial ℕ+ R` in characteristic `ℓ`: both sides are
derivations (`frobeniusIterate`) and they agree on every generator. -/
theorem iterate_hallDerivationR (s e : ℕ) :
    (⇑(hallDerivationR (R := R) s))^[ℓ ^ e] = ⇑(hallDerivationR (R := R) (ℓ ^ e * s)) := by
  rw [← coe_frobeniusIterate ℓ]
  congr 1
  apply MvPolynomial.derivation_ext
  intro j
  rw [coe_frobeniusIterate, iterate_hallDerivationR_X, hallDerivationR_X]

end Hall

end SkewPeriodComparison
