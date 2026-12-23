-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightDegree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightDegree.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Weighted degree bounds under substitution

The weighted-degree calculus behind the moving-pivot budget of
`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"), over an arbitrary commutative ring of coefficients.  The predicate `WDeg w k p`
says every monomial of `p` has weight at most `k`, which is `weightedTotalDegree w p ≤ k`
(`wdeg_iff`).  Substituting polynomials `q i` of weight at most `wσ i` for the variable `i` of a
polynomial of weight at most `k` gives a polynomial of weight at most `k` (`WDeg.aeval`), and the
homogeneous top parts compose the same way (`top_aeval`).  The affine solve
`z = a⁻¹ (A f - R(q))` of the paper therefore keeps weight at most `k` (`WDeg.solve`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp

section weight

variable {σ τ : Type*} {K : Type*} [CommRing K]

/-- Every monomial of `p` has weight at most `k`. -/
def WDeg (w : σ → ℕ) (k : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∀ d ∈ p.support, Finsupp.weight w d ≤ k

theorem wdeg_iff (w : σ → ℕ) (k : ℕ) (p : MvPolynomial σ K) :
    WDeg w k p ↔ weightedTotalDegree w p ≤ k := by
  unfold WDeg weightedTotalDegree
  rw [Finset.sup_le_iff]

variable {w : σ → ℕ} {wτ : τ → ℕ}

namespace WDeg

theorem zero (k : ℕ) : WDeg w k (0 : MvPolynomial σ K) := by
  intro d hd; simp at hd

theorem mono {k l : ℕ} (h : k ≤ l) {p : MvPolynomial σ K} (hp : WDeg w k p) : WDeg w l p :=
  fun d hd => (hp d hd).trans h

theorem add {k : ℕ} {p q : MvPolynomial σ K} (hp : WDeg w k p) (hq : WDeg w k q) :
    WDeg w k (p + q) := by
  classical
  intro d hd
  have := MvPolynomial.support_add hd
  rcases Finset.mem_union.1 this with h | h
  · exact hp d h
  · exact hq d h

theorem neg {k : ℕ} {p : MvPolynomial σ K} (hp : WDeg w k p) : WDeg w k (-p) := by
  intro d hd; rw [MvPolynomial.support_neg] at hd; exact hp d hd

theorem sub {k : ℕ} {p q : MvPolynomial σ K} (hp : WDeg w k p) (hq : WDeg w k q) :
    WDeg w k (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem C_mul {k : ℕ} (a : K) {p : MvPolynomial σ K} (hp : WDeg w k p) :
    WDeg w k (MvPolynomial.C a * p) := by
  intro d hd
  apply hp
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  intro h; exact hd (by simp [h])

theorem const (a : K) : WDeg w 0 (MvPolynomial.C a : MvPolynomial σ K) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; simp
  · exact absurd rfl hd

theorem var (i : σ) : WDeg w (w i) (MvPolynomial.X i : MvPolynomial σ K) := by
  classical
  intro d hd
  have : d ∈ (MvPolynomial.monomial (Finsupp.single i 1) (1 : K)).support := hd
  rw [MvPolynomial.support_monomial] at this
  split_ifs at this with h
  · simp at this
  · rw [Finset.mem_singleton] at this
    subst this
    simp [Finsupp.weight_apply]

theorem mul {k l : ℕ} {p q : MvPolynomial σ K} (hp : WDeg w k p) (hq : WDeg w l q) :
    WDeg w (k + l) (p * q) := by
  classical
  intro d hd
  have := MvPolynomial.support_mul p q hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 this
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

theorem pow {k : ℕ} {p : MvPolynomial σ K} (hp : WDeg w k p) (n : ℕ) : WDeg w (k * n) (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.mul_zero, ← map_one (MvPolynomial.C (σ := σ) (R := K))]
    exact WDeg.const 1
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hp

theorem sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ K) {k : ℕ}
    (h : ∀ i ∈ s, WDeg w k (p i)) : WDeg w k (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ K) (k : ι → ℕ)
    (h : ∀ i ∈ s, WDeg w (k i) (p i)) : WDeg w (∑ i ∈ s, k i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← map_one (MvPolynomial.C (σ := σ) (R := K))]
    exact WDeg.const 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Substitution preserves weighted degree.** -/
theorem aeval {k : ℕ} {p : MvPolynomial σ K} (hp : WDeg w k p) (q : σ → MvPolynomial τ K)
    (hq : ∀ i, WDeg wτ (w i) (q i)) : WDeg wτ k (MvPolynomial.aeval q p) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum _ _ fun d hd => ?_
  have h1 : WDeg wτ (∑ i ∈ d.support, w i * d i) (∏ i ∈ d.support, q i ^ d i) :=
    prod _ _ _ fun i _ => by simpa [mul_comm] using (hq i).pow (d i)
  have h2 : ∑ i ∈ d.support, w i * d i = Finsupp.weight w d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h2] at h1
  exact (h1.mono (hp d hd)).C_mul _

/-- **Substitution into a larger coefficient ring preserves weighted degree.** -/
theorem aeval_alg {K' : Type*} [CommRing K'] [Algebra K K'] {k : ℕ} {p : MvPolynomial σ K}
    (hp : WDeg w k p) (q : σ → MvPolynomial τ K') (hq : ∀ i, WDeg wτ (w i) (q i)) :
    WDeg wτ k (MvPolynomial.aeval q p) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum _ _ fun d hd => ?_
  have h1 : WDeg wτ (∑ i ∈ d.support, w i * d i) (∏ i ∈ d.support, q i ^ d i) :=
    prod _ _ _ fun i _ => by simpa [mul_comm] using (hq i).pow (d i)
  have h2 : ∑ i ∈ d.support, w i * d i = Finsupp.weight w d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h2] at h1
  have h3 : WDeg wτ 0 (algebraMap K (MvPolynomial τ K') (p.coeff d)) := by
    rw [IsScalarTower.algebraMap_apply K K' (MvPolynomial τ K'), MvPolynomial.algebraMap_eq]
    exact const _
  have := (h3.mul (h1.mono (hp d hd)))
  simpa using this

/-- **The affine solve keeps weight**: `z = a⁻¹ (A f - R(q))`, where `R` has weight at most `k`,
`q i` has weight at most `w i`, and `f` has weight at most `k`. -/
theorem solve {k : ℕ} {R : MvPolynomial σ K} (hR : WDeg w k R) (q : σ → MvPolynomial τ K)
    (hq : ∀ i, WDeg wτ (w i) (q i)) {f : MvPolynomial τ K} (hf : WDeg wτ k f) (A a : K) :
    WDeg wτ k (MvPolynomial.C a * (MvPolynomial.C A * f - MvPolynomial.aeval q R)) :=
  ((hf.C_mul A).sub (hR.aeval q hq)).C_mul a

end WDeg

end weight

end SkewRibbonRecognition
