-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightCoord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightCoord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightCoord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightSolve
import SkewRibbonRecognition.Completion.SourceReductionWeightRow

/-!
# The pivot coordinates

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): the ring `Λ` is split into `M` pivots `z_k = h_{π k}` against the remaining
letters, the spectators, which are carried as constants of the fraction field `K` of `Λ`.  The map
`coord : Λ → K[z_0, …, z_{M-1}]` sends the pivot letter `h_{π k}` to the variable `z_k` and every
other letter to itself, viewed as a constant.

* `coord_eq_cst`: a polynomial without pivot letters has constant image;
* `coord_varsLt`: a polynomial without the pivot letters of index at least `n` involves only the
  variables of index below `n`;
* `coord_wdeg`: weights are preserved, the pivot `k` having weight `wf k` and spectators weight zero;
* `vars_of_dh_zero`: a polynomial annihilated by `∂_{h_m}` does not involve the letter `h_m`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing Finsupp

/-! ### Closure of `VarsLt` -/

section varsLt

variable {K : Type*} [CommRing K] {M : ℕ}

theorem VarsLt.zero (n : ℕ) : VarsLt n (0 : MvPolynomial (Fin M) K) := by
  intro d hd; simp at hd

theorem VarsLt.add {n : ℕ} {p q : MvPolynomial (Fin M) K} (hp : VarsLt n p) (hq : VarsLt n q) :
    VarsLt n (p + q) := by
  classical
  intro d hd i hi
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  · exact hp d h i hi
  · exact hq d h i hi

theorem VarsLt.mul {n : ℕ} {p q : MvPolynomial (Fin M) K} (hp : VarsLt n p) (hq : VarsLt n q) :
    VarsLt n (p * q) := by
  classical
  intro d hd i hi
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hd)
  simp [hp a ha i hi, hq b hb i hi]

theorem VarsLt.C_mul {n : ℕ} (c : K) {p : MvPolynomial (Fin M) K} (hp : VarsLt n p) :
    VarsLt n (MvPolynomial.C c * p) := by
  intro d hd i hi
  apply hp d _ i hi
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  intro h; exact hd (by simp [h])

theorem VarsLt.one (n : ℕ) : VarsLt n (1 : MvPolynomial (Fin M) K) := by
  classical
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
  split_ifs at hd with h
  · subst h; simp
  · exact absurd rfl hd

theorem VarsLt.const (n : ℕ) (c : K) : VarsLt n (MvPolynomial.C c : MvPolynomial (Fin M) K) := by
  classical
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; simp
  · exact absurd rfl hd

theorem VarsLt.pow {n : ℕ} {p : MvPolynomial (Fin M) K} (hp : VarsLt n p) (m : ℕ) :
    VarsLt n (p ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact VarsLt.one n
  | succ m ih => rw [pow_succ]; exact ih.mul hp

theorem VarsLt.sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin M) K) {n : ℕ}
    (h : ∀ i ∈ s, VarsLt n (p i)) : VarsLt n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VarsLt.zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem VarsLt.prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin M) K) {n : ℕ}
    (h : ∀ i ∈ s, VarsLt n (p i)) : VarsLt n (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VarsLt.one n
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem VarsLt.X {n : ℕ} (k : Fin M) (hk : (k : ℕ) < n) :
    VarsLt n (MvPolynomial.X k : MvPolynomial (Fin M) K) := by
  classical
  intro d hd i hi
  have : d ∈ (MvPolynomial.monomial (Finsupp.single k 1) (1 : K)).support := hd
  rw [MvPolynomial.support_monomial] at this
  split_ifs at this with h
  · simp at this
  · rw [Finset.mem_singleton] at this
    subst this
    have : i ≠ k := fun h => by subst h; omega
    simp [Finsupp.single_apply, this.symm]

end varsLt

/-! ### A polynomial killed by `∂_{h_m}` does not involve `h_m` -/

theorem vars_of_dh_zero (m : ℕ+) {p : Lambda} (h : SkewRibbonRecognition.Comparison.dh m p = 0) :
    ∀ d ∈ p.support, d m = 0 := by
  classical
  intro d hd
  by_contra hne
  have hpos : 1 ≤ d m := Nat.one_le_iff_ne_zero.2 hne
  set e : ℕ+ →₀ ℕ := d - Finsupp.single m 1 with he
  have hde : e + Finsupp.single m 1 = d := by
    ext i
    by_cases hi : i = m
    · subst hi; simp [he]; omega
    · simp [he, Finsupp.single_apply, Ne.symm hi]
  have := MvPolynomial.coeff_pderiv (i := m) p e
  have h0 : (SkewRibbonRecognition.Comparison.dh m p).coeff e = 0 := by rw [h]; simp
  have hc : (MvPolynomial.pderiv m p).coeff e = 0 := h0
  rw [MvPolynomial.coeff_pderiv, hde] at hc
  have hne' : ((e m : ℚ) + 1) ≠ 0 := by positivity
  have : p.coeff d = 0 := by
    rcases mul_eq_zero.1 hc with h1 | h1
    · exact h1
    · exact absurd h1 hne'
  exact (MvPolynomial.mem_support_iff.1 hd) this

end SkewRibbonRecognition
