-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/MarkPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Algebra.Basic

/-!
# The unique-factorization core of the mark pair

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`).

`unordered_pair`: in a unique factorization domain, if `A_s B_s Θ_f = A_f B_f Θ_s` with
`A_*, B_*` irreducible of span at least `u` (the predicate `big`) and
no irreducible factor of `Θ_s, Θ_f` of span at least `u`, then the unordered pairs
`{A_s, B_s}` and `{A_f, B_f}` agree up to associates, and `Θ_s, Θ_f` are associates.

`not_algebraic_of_prime`: an element `a / b` with a prime dividing `a` and not `b` (a nonzero
valuation) satisfies no nonzero polynomial relation over a field `F` contained in the ring; this
is the transcendence of the ratio `q_A / q_B` over `ℚ`.

Sorry-free.
-/

namespace SkewRibbonPeriod

section Pair

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]

theorem pair_step (big : R → Prop) {As Bs Af Bf Ts Tf : R} (hAs : Irreducible As) (hAf : Irreducible Af) (hBf : Irreducible Bf)
    (hbA : big As) (hTs : ∀ p, Irreducible p → p ∣ Ts → ¬ big p)
    (heq : As * Bs * Tf = Af * Bf * Ts) : Associated As Af ∨ Associated As Bf := by
  have hp : Prime As := UniqueFactorizationMonoid.irreducible_iff_prime.mp hAs
  have hd : As ∣ Af * Bf * Ts := ⟨Bs * Tf, by rw [← heq]; ring⟩
  rcases hp.dvd_or_dvd hd with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · exact Or.inl (hAs.associated_of_dvd hAf h)
    · exact Or.inr (hAs.associated_of_dvd hBf h)
  · exact absurd hbA (hTs As hAs h)

theorem pair_case (big : R → Prop) {As Bs Af Bf Ts Tf : R} (hBs : Irreducible Bs)
    (hBf : Irreducible Bf) (hbB : big Bs) (hTs : ∀ p, Irreducible p → p ∣ Ts → ¬ big p)
    (hAs0 : As ≠ 0) (heq : As * Bs * Tf = Af * Bf * Ts) (hA : Associated As Af) :
    Associated Bs Bf ∧ Associated Tf Ts := by
  have hpB : Prime Bs := UniqueFactorizationMonoid.irreducible_iff_prime.mp hBs
  have h1 : Associated (As * (Bs * Tf)) (Af * (Bf * Ts)) := by
    rw [← mul_assoc, ← mul_assoc, heq]
  have h2 : Associated (Bs * Tf) (Bf * Ts) := h1.of_mul_left hA hAs0
  have hd : Bs ∣ Bf * Ts := (dvd_mul_right Bs Tf).trans h2.dvd
  rcases hpB.dvd_or_dvd hd with h | h
  · have hBB : Associated Bs Bf := hBs.associated_of_dvd hBf h
    exact ⟨hBB, (Associated.of_mul_left h2 hBB hBs.ne_zero)⟩
  · exact absurd hbB (hTs Bs hBs h)

/-- The unordered pairs agree, and so do the cofactors, up to associates. -/
theorem unordered_pair (big : R → Prop)
    {As Bs Af Bf Ts Tf : R} (hAs : Irreducible As) (hBs : Irreducible Bs) (hAf : Irreducible Af)
    (hBf : Irreducible Bf) (hbA : big As) (hbB : big Bs)
    (hTs : ∀ p, Irreducible p → p ∣ Ts → ¬ big p)
    (heq : As * Bs * Tf = Af * Bf * Ts) :
    ((Associated As Af ∧ Associated Bs Bf) ∨ (Associated As Bf ∧ Associated Bs Af)) ∧
      Associated Tf Ts := by
  rcases pair_step big hAs hAf hBf hbA hTs heq with h | h
  · have := pair_case big hBs hBf hbB hTs hAs.ne_zero heq h
    exact ⟨Or.inl ⟨h, this.1⟩, this.2⟩
  · have heq' : As * Bs * Tf = Bf * Af * Ts := by rw [heq]; ring
    have := pair_case big hBs hAf hbB hTs hAs.ne_zero heq' h
    exact ⟨Or.inr ⟨h, this.1⟩, this.2⟩

end Pair

section Transcendence

open Finset

variable {F R : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]

/-- A nonzero relation `∑ c_i a^i b^{N-i} = 0` over `F` is impossible when a prime divides `a`
and not `b`. -/
theorem homogeneous_relation_ne {f a b : R} (hf : Prime f) (ha0 : a ≠ 0) (hfa : f ∣ a)
    (hfb : ¬ f ∣ b) (P : Polynomial F) (N : ℕ) (hN : P.natDegree ≤ N) (hP : P ≠ 0) :
    ∑ i ∈ range (N + 1), algebraMap F R (P.coeff i) * a ^ i * b ^ (N - i) ≠ 0 := by
  intro hsum
  set i0 := P.natTrailingDegree with hi0
  have hle : i0 ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
  have hc : P.coeff i0 ≠ 0 := by
    have := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
    exact this
  obtain ⟨m, hm⟩ : ∃ m, N + 1 = i0 + (m + 1) := ⟨N - i0, by omega⟩
  rw [hm, Finset.sum_range_add] at hsum
  have h0 : ∑ i ∈ range i0, algebraMap F R (P.coeff i) * a ^ i * b ^ (N - i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hi)]; simp
  rw [h0, zero_add, Finset.sum_range_succ'] at hsum
  -- factor out `a ^ i0`
  have hfac : ∀ j, algebraMap F R (P.coeff (i0 + j)) * a ^ (i0 + j) * b ^ (N - (i0 + j)) =
      a ^ i0 * (algebraMap F R (P.coeff (i0 + j)) * a ^ j * b ^ (N - (i0 + j))) := by
    intro j; rw [pow_add]; ring
  simp only [hfac, ← Finset.mul_sum, ← mul_add] at hsum
  have hT : (∑ j ∈ range m, algebraMap F R (P.coeff (i0 + (j + 1))) * a ^ (j + 1) *
      b ^ (N - (i0 + (j + 1)))) + algebraMap F R (P.coeff (i0 + 0)) * a ^ 0 *
        b ^ (N - (i0 + 0)) = 0 := by
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd (pow_eq_zero_iff'.mp h).1 ha0
    · exact h
  have hdiv : f ∣ ∑ j ∈ range m, algebraMap F R (P.coeff (i0 + (j + 1))) * a ^ (j + 1) *
      b ^ (N - (i0 + (j + 1))) :=
    Finset.dvd_sum fun j _ => Dvd.dvd.mul_right
      (Dvd.dvd.mul_left (dvd_pow hfa (Nat.succ_ne_zero j)) _) _
  have hd2 : f ∣ algebraMap F R (P.coeff i0) * b ^ (N - i0) := by
    have : algebraMap F R (P.coeff (i0 + 0)) * a ^ 0 * b ^ (N - (i0 + 0)) =
        -(∑ j ∈ range m, algebraMap F R (P.coeff (i0 + (j + 1))) * a ^ (j + 1) *
          b ^ (N - (i0 + (j + 1)))) := eq_neg_of_add_eq_zero_right hT
    simp only [add_zero, pow_zero, mul_one] at this
    rw [this]; exact (dvd_neg).mpr hdiv
  rcases hf.dvd_or_dvd hd2 with h | h
  · have hu : IsUnit (algebraMap F R (P.coeff i0)) :=
      (isUnit_iff_ne_zero.mpr hc).map (algebraMap F R)
    exact hf.not_isUnit (isUnit_of_dvd_unit h hu)
  · exact hfb (hf.dvd_of_dvd_pow h)

/-- Two homogeneous forms of degree `N` in two symbols with coefficients in `F` that agree at the
pair `(a, b)` are the same form: the ratio `a / b` satisfies no nonzero relation over `F`. -/
theorem homogeneous_coeff_eq {f a b : R} (hf : Prime f) (ha0 : a ≠ 0) (hfa : f ∣ a)
    (hfb : ¬ f ∣ b) (N : ℕ) (c c' : ℕ → F)
    (h : ∑ i ∈ range (N + 1), algebraMap F R (c i) * a ^ i * b ^ (N - i) =
      ∑ i ∈ range (N + 1), algebraMap F R (c' i) * a ^ i * b ^ (N - i)) :
    ∀ i ≤ N, c i = c' i := by
  set P : Polynomial F := ∑ i ∈ range (N + 1), Polynomial.C (c i - c' i) * Polynomial.X ^ i
    with hP
  have hcoeff : ∀ i, P.coeff i = if i ≤ N then c i - c' i else 0 := by
    intro i
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp
  have hdeg : P.natDegree ≤ N := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [hcoeff]; simp [not_le.mpr hi]
  by_contra hne
  push Not at hne
  obtain ⟨i, hiN, hci⟩ := hne
  have hP0 : P ≠ 0 := by
    intro h0
    have := hcoeff i
    rw [h0, Polynomial.coeff_zero] at this
    simp only [hiN, ite_true] at this
    exact hci (sub_eq_zero.mp this.symm)
  refine homogeneous_relation_ne hf ha0 hfa hfb P N hdeg hP0 ?_
  have : ∑ i ∈ range (N + 1), algebraMap F R (P.coeff i) * a ^ i * b ^ (N - i) =
      ∑ i ∈ range (N + 1), algebraMap F R (c i) * a ^ i * b ^ (N - i) -
        ∑ i ∈ range (N + 1), algebraMap F R (c' i) * a ^ i * b ^ (N - i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hcoeff]
    simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), ite_true]
    simp only [map_sub]; ring
  rw [this, h, sub_self]

end Transcendence

end SkewRibbonPeriod
