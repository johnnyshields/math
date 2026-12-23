-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightDegree

/-!
# The potential bound on a determinant

The potential argument of `shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`,
"Moving pivots and their weighted budget"): if the entry `(a, b)` of a square matrix over a
polynomial ring has weight at most `ρ a - γ b`, where `ρ` is the row potential and `γ` the column
potential, then its determinant has weight at most `∑ ρ - ∑ γ` (`ZDeg.det`).  The bound is stated
over `ℤ` with `ZDeg w k p`, meaning every monomial has weight at most `k`; the zero polynomial
satisfies every bound, so a vanishing entry never obstructs.  Half-integral potentials are handled
by doubling every weight and potential.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset

section zdeg

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}

/-- Every monomial of `p` has weight at most the integer `k`. -/
def ZDeg (w : σ → ℕ) (k : ℤ) (p : MvPolynomial σ K) : Prop :=
  ∀ d ∈ p.support, (Finsupp.weight w d : ℤ) ≤ k

namespace ZDeg

theorem zero (k : ℤ) : ZDeg w k (0 : MvPolynomial σ K) := by
  intro d hd; simp at hd

theorem of_wdeg {k : ℕ} {p : MvPolynomial σ K} (h : WDeg w k p) : ZDeg w k p :=
  fun d hd => by exact_mod_cast h d hd

theorem mono {k l : ℤ} (h : k ≤ l) {p : MvPolynomial σ K} (hp : ZDeg w k p) : ZDeg w l p :=
  fun d hd => (hp d hd).trans h

theorem add {k : ℤ} {p q : MvPolynomial σ K} (hp : ZDeg w k p) (hq : ZDeg w k q) :
    ZDeg w k (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  · exact hp d h
  · exact hq d h

theorem neg {k : ℤ} {p : MvPolynomial σ K} (hp : ZDeg w k p) : ZDeg w k (-p) := by
  intro d hd; rw [MvPolynomial.support_neg] at hd; exact hp d hd

theorem smul_int {k : ℤ} (n : ℤ) {p : MvPolynomial σ K} (hp : ZDeg w k p) :
    ZDeg w k ((n : MvPolynomial σ K) * p) := by
  have : (n : MvPolynomial σ K) = MvPolynomial.C (n : K) := by simp
  rw [this]
  intro d hd
  apply hp
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  intro h; exact hd (by simp [h])

theorem mul {k l : ℤ} {p q : MvPolynomial σ K} (hp : ZDeg w k p) (hq : ZDeg w l q) :
    ZDeg w (k + l) (p * q) := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hd)
  rw [map_add]
  push_cast
  exact add_le_add (hp a ha) (hq b hb)

theorem sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ K) {k : ℤ}
    (h : ∀ i ∈ s, ZDeg w k (p i)) : ZDeg w k (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ K) (k : ι → ℤ)
    (h : ∀ i ∈ s, ZDeg w (k i) (p i)) : ZDeg w (∑ i ∈ s, k i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact of_wdeg (by rw [← map_one (MvPolynomial.C (σ := σ) (R := K))]; exact WDeg.const 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The determinant bound.**  If entry `(a, b)` has weight at most `ρ a - γ b`, the determinant
has weight at most `∑ ρ - ∑ γ`. -/
theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ K))
    (ρ γ : n → ℤ) (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b)) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b) M.det := by
  rw [Matrix.det_apply]
  refine sum _ _ fun τ _ => ?_
  have hp : ZDeg w (∑ i, (ρ (τ i) - γ i)) (∏ i, M (τ i) i) :=
    prod _ _ _ fun i _ => hM (τ i) i
  have hs : ∑ i, (ρ (τ i) - γ i) = ∑ a, ρ a - ∑ b, γ b := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ ρ]
  rw [hs] at hp
  have hz : (Equiv.Perm.sign τ) • (∏ i, M (τ i) i) =
      (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ K) * ∏ i, M (τ i) i := by
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hz]
  exact smul_int _ hp

end ZDeg

end zdeg

end SkewRibbonRecognition
