/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Weighted degree under substitution

If `f` has weighted degree at most `n` in the variables `i` of weight `w i`, and each `σ i` has
weighted degree at most `w i` for a second weighting, then `bind₁ σ f` has weighted degree at
most `n` for the second weighting.  The statement uses the support form of the bound, which is
`MvPolynomial.weightedTotalDegree` for natural weights.
-/

namespace SkewRestorationBash

namespace WDeg

open MvPolynomial

variable {σ τ R : Type*} [CommSemiring R]

/-- Every monomial of `P` has weight at most `n`. -/
def LE (w : σ → ℕ) (n : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ d ∈ P.support, Finsupp.weight w d ≤ n

theorem le_iff_weightedTotalDegree (w : σ → ℕ) (n : ℕ) (P : MvPolynomial σ R) :
    LE w n P ↔ P.weightedTotalDegree w ≤ n := by
  unfold LE weightedTotalDegree
  rw [Finset.sup_le_iff]

theorem mono {w : σ → ℕ} {m n : ℕ} (h : m ≤ n) {P : MvPolynomial σ R} (hP : LE w m P) :
    LE w n P := fun d hd => (hP d hd).trans h

theorem add {w : σ → ℕ} {n : ℕ} {P Q : MvPolynomial σ R} (hP : LE w n P) (hQ : LE w n Q) :
    LE w n (P + Q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hP d h
  · exact hQ d h

theorem zero {w : σ → ℕ} {n : ℕ} : LE w n (0 : MvPolynomial σ R) := by
  intro d hd
  simp at hd

theorem sum {ι : Type*} {w : σ → ℕ} {n : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, LE w n (f i)) : LE w n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : LE w n (0 : MvPolynomial σ R))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul {w : σ → ℕ} {m n : ℕ} {P Q : MvPolynomial σ R} (hP : LE w m P) (hQ : LE w n Q) :
    LE w (m + n) (P * Q) := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

theorem C {w : σ → ℕ} (a : R) : LE w 0 (MvPolynomial.C a : MvPolynomial σ R) := by
  intro d hd
  rw [MvPolynomial.C_apply] at hd
  have := MvPolynomial.support_monomial_subset hd
  simp only [Finset.mem_singleton] at this
  subst this
  simp

theorem X {w : σ → ℕ} [Nontrivial R] (i : σ) : LE w (w i) (MvPolynomial.X i : MvPolynomial σ R) := by
  intro d hd
  rw [MvPolynomial.support_X] at hd
  simp only [Finset.mem_singleton] at hd
  subst hd
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem pow {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ R} (hP : LE w m P) (k : ℕ) :
    LE w (k * m) (P ^ k) := by
  induction k with
  | zero =>
    simpa using (C (w := w) (1 : R) : LE w 0 (MvPolynomial.C 1 : MvPolynomial σ R))
  | succ k ih =>
    rw [pow_succ]
    have := mul ih hP
    exact mono (by nlinarith) this

theorem prod {ι : Type*} {w : σ → ℕ} (s : Finset ι) (f : ι → MvPolynomial σ R) (b : ι → ℕ)
    (h : ∀ i ∈ s, LE w (b i) (f i)) : LE w (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (C (w := w) (1 : R) : LE w 0 (MvPolynomial.C 1 : MvPolynomial σ R))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Substitution does not raise weighted degree when each variable is replaced by a polynomial
of at most its own weight. -/
theorem bind₁ {w : σ → ℕ} {w' : τ → ℕ} {n : ℕ} {f : MvPolynomial σ R}
    (hf : LE w n f) (g : σ → MvPolynomial τ R) (hg : ∀ i, LE w' (w i) (g i)) :
    LE w' n (MvPolynomial.bind₁ g f) := by
  classical
  rw [f.as_sum, map_sum]
  refine sum _ _ fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  have h1 := mul (C (w := w') (f.coeff d)) (prod (R := R) d.support (fun i => g i ^ d i)
    (fun i => d i * w i) (fun i _ => pow (hg i) (d i)))
  have h2 : Finsupp.weight w d = ∑ i ∈ d.support, d i * w i := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp
  exact mono (by rw [zero_add, ← h2]; exact hf d hd) h1

theorem neg {R' : Type*} [CommRing R'] {w : σ → ℕ} {n : ℕ} {P : MvPolynomial σ R'}
    (hP : LE w n P) : LE w n (-P) := by
  intro d hd
  rw [MvPolynomial.support_neg] at hd
  exact hP d hd

theorem sub {R' : Type*} [CommRing R'] {w : σ → ℕ} {n : ℕ} {P Q : MvPolynomial σ R'}
    (hP : LE w n P) (hQ : LE w n Q) : LE w n (P - Q) := by
  rw [sub_eq_add_neg]
  exact add hP (neg hQ)

end WDeg

end SkewRestorationBash
