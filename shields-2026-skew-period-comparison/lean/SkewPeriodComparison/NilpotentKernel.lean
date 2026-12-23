/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.Basic
import SkewPeriodComparison.Bell

/-!
# Factorial closure of a locally nilpotent kernel

Formalizes `shields-2026-skew-period-comparison.tex`, «Hall tails and cross-type comparison»
(`sec:cross`, `lem:active-descent`, the kernel step).
The kernel of a locally nilpotent derivation of a characteristic-zero domain is factorially
closed, by the general Leibniz formula; the Hall derivations `X j ↦ h_{j-s}` (`s > 0`) on
`MvPolynomial ℕ+ ℚ` are locally nilpotent, so their kernels are factorially closed.

Sorry-free.
-/

namespace SkewPeriodComparison

open Finset

section Abstract

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

theorem iterate_eq_zero_of_le {x : A} {k l : ℕ} (hk : (⇑D)^[k] x = 0) (hkl : k ≤ l) :
    (⇑D)^[l] x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [add_comm, Function.iterate_add_apply, hk]
  exact Function.iterate_fixed (map_zero D) r

theorem iterate_mul_eq_zero {a b : A} {m n : ℕ} (ha : (⇑D)^[m] a = 0) (hb : (⇑D)^[n] b = 0) :
    (⇑D)^[m + n] (a * b) = 0 := by
  rw [iterate_leibniz]
  refine sum_eq_zero fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  rcases le_or_gt m ij.1 with h | h
  · rw [iterate_eq_zero_of_le D ha h]; simp
  · rw [iterate_eq_zero_of_le D hb (by omega : n ≤ ij.2)]; simp

/-- Local nilpotence of `D`. -/
def IsLocallyNilpotent : Prop := ∀ a : A, ∃ n, (⇑D)^[n] a = 0

theorem exists_exact_degree (hD : IsLocallyNilpotent D) {a : A} (ha : a ≠ 0) :
    ∃ m, (⇑D)^[m] a ≠ 0 ∧ (⇑D)^[m + 1] a = 0 := by
  classical
  have hex : ∃ n, (⇑D)^[n + 1] a = 0 := by
    obtain ⟨n, hn⟩ := hD a
    exact ⟨n, iterate_eq_zero_of_le D hn (Nat.le_succ n)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | k
  · simpa using ha
  · exact Nat.find_min hex (by omega : k < Nat.find hex)

/-- A derivation of a polynomial ring is locally nilpotent once it is nilpotent on each
variable. -/
theorem isLocallyNilpotent_of_mvPolynomial {σ : Type*}
    {D' : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hX : ∀ i, ∃ n, (⇑D')^[n] (MvPolynomial.X i) = 0) : IsLocallyNilpotent D' := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨1, by simp [MvPolynomial.C_eq_smul_one]⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n, ?_⟩
    rw [iterate_eq_pow_apply, map_add, ← iterate_eq_pow_apply, ← iterate_eq_pow_apply,
      iterate_eq_zero_of_le D' hm (le_max_left _ _),
      iterate_eq_zero_of_le D' hn (le_max_right _ _), add_zero]
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hX i
    exact ⟨m + n, iterate_mul_eq_zero D' hm hn⟩

variable [IsDomain A] [CharZero A]

/-- The top term of the Leibniz expansion: if `m`, `n` are the exact nilpotency degrees of
`a`, `b`, then `D^[m+n] (a*b) ≠ 0`. -/
theorem iterate_mul_top_ne_zero {a b : A} {m n : ℕ}
    (ha : (⇑D)^[m] a ≠ 0) (ha' : (⇑D)^[m + 1] a = 0)
    (hb : (⇑D)^[n] b ≠ 0) (hb' : (⇑D)^[n + 1] b = 0) :
    (⇑D)^[m + n] (a * b) ≠ 0 := by
  rw [iterate_leibniz, sum_eq_single (m, n)]
  · refine mul_ne_zero ?_ (mul_ne_zero ha hb)
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right m n)).ne'
  · intro ij hij hne
    rw [mem_antidiagonal] at hij
    rcases lt_trichotomy ij.1 m with h | h | h
    · rw [iterate_eq_zero_of_le D hb' (by omega : n + 1 ≤ ij.2)]; simp
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [iterate_eq_zero_of_le D ha' (by omega : m + 1 ≤ ij.1)]; simp
  · intro h; exact absurd (mem_antidiagonal.mpr (rfl : m + n = m + n)) h

/-- The kernel of a locally nilpotent derivation of a characteristic-zero domain is
factorially closed. -/
theorem ker_factorially_closed (hD : IsLocallyNilpotent D) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : D (a * b) = 0) : D a = 0 ∧ D b = 0 := by
  obtain ⟨m, hm, hm'⟩ := exists_exact_degree D hD ha
  obtain ⟨n, hn, hn'⟩ := exists_exact_degree D hD hb
  have htop := iterate_mul_top_ne_zero D hm hm' hn hn'
  have h1 : (⇑D)^[1] (a * b) = 0 := by simpa using hab
  have h0 : m + n = 0 := by
    by_contra h
    exact htop (iterate_eq_zero_of_le D h1 (by omega))
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
  exact ⟨by simpa using hm', by simpa using hn'⟩

end Abstract

section Hall

open MvPolynomial

theorem hallDerivationR_isLocallyNilpotent {s : ℕ} (hs : 0 < s) :
    IsLocallyNilpotent (hallDerivationR (R := ℚ) s) := by
  refine isLocallyNilpotent_of_mvPolynomial fun j => ⟨(j : ℕ) + 1, ?_⟩
  rw [iterate_hallDerivationR_X, hallGen_of_neg]
  have : (j : ℕ) + 1 ≤ ((j : ℕ) + 1) * s := Nat.le_mul_of_pos_right _ hs
  omega

theorem hall_ker_factorially_closed {s : ℕ} (hs : 0 < s) {a b : MvPolynomial ℕ+ ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : hallDerivationR (R := ℚ) s (a * b) = 0) :
    hallDerivationR (R := ℚ) s a = 0 ∧ hallDerivationR (R := ℚ) s b = 0 :=
  ker_factorially_closed _ (hallDerivationR_isLocallyNilpotent hs) ha hb hab

end Hall

end SkewPeriodComparison
