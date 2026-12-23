-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopGood.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopGood.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopGood.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The coefficient budget `A^{|ν|} C^{-k} O_A`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget", equation `rt:principal-pivot-budget`): in the weighted model the coordinates are
polynomials in `f_1, f_2, …` (weight `j` on `f_j`) over the fraction field `F` of the spectator ring,
`O` is the local ring at the prime `A`, and `Top_k z_k` has `[f^ν]`-coefficients in
`A^{|ν|} C^{-k} O`.

* `GoodAt O A C k p`: `p` is weighted homogeneous of weight `k` in the variables `f_j` and each of
  its coefficients at `ν` lies in `A^{|ν|} C^{-k} O`;
* `GoodAt.mul`: the budget is multiplicative, `GoodAt j p → GoodAt l q → GoodAt (j + l) (p q)`
  (the `C`-depths and the `A`-exponents add);
* `GoodAt.subst`: a polynomial of coordinate weight `K` evaluated at coordinates `g n` of budget
  `wt n` is of budget `K`;
* `good_of_homogeneous`: if `C^k (c_k Z_k + Ψ_k^<) = A f_k` with `c_k` a unit of `O` and `Ψ_k^<`
  of budget `k` whenever the earlier `Z_j` are good, then every `Z_k` is good.

No assumption relates `A` and `C`: the bound is coefficientwise and never calls an individual
pivot `A`-regular.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp

section good

variable {F : Type*} [Field F]

/-- Weighted homogeneous of weight `k` in the variables `f_j` (weight `j`), with the `ν`-coefficient
in `A^{|ν|} C^{-k} O`. -/
def GoodAt (O : Subring F) (A C : F) (k : ℕ) (p : MvPolynomial ℕ F) : Prop :=
  (∀ ν, p.coeff ν ≠ 0 → Finsupp.weight (fun j : ℕ => j) ν = k) ∧
    ∀ ν, ∃ y ∈ O, p.coeff ν = A ^ ν.degree * (C ^ k)⁻¹ * y

variable (O : Subring F) (A C : F)

namespace GoodAt

theorem zero (k : ℕ) : GoodAt O A C k 0 :=
  ⟨fun ν h => absurd (by simp) h, fun ν => ⟨0, O.zero_mem, by simp⟩⟩

variable {O A C}

theorem add {k : ℕ} {p q : MvPolynomial ℕ F} (hp : GoodAt O A C k p) (hq : GoodAt O A C k q) :
    GoodAt O A C k (p + q) := by
  refine ⟨fun ν h => ?_, fun ν => ?_⟩
  · rw [MvPolynomial.coeff_add] at h
    by_cases h1 : p.coeff ν = 0
    · rw [h1, zero_add] at h; exact hq.1 ν h
    · exact hp.1 ν h1
  · obtain ⟨y, hy, h1⟩ := hp.2 ν
    obtain ⟨z, hz, h2⟩ := hq.2 ν
    exact ⟨y + z, O.add_mem hy hz, by rw [MvPolynomial.coeff_add, h1, h2]; ring⟩

theorem neg {k : ℕ} {p : MvPolynomial ℕ F} (hp : GoodAt O A C k p) : GoodAt O A C k (-p) := by
  refine ⟨fun ν h => hp.1 ν (by simpa using h), fun ν => ?_⟩
  obtain ⟨y, hy, h1⟩ := hp.2 ν
  exact ⟨-y, O.neg_mem hy, by rw [MvPolynomial.coeff_neg, h1]; ring⟩

theorem sub {k : ℕ} {p q : MvPolynomial ℕ F} (hp : GoodAt O A C k p) (hq : GoodAt O A C k q) :
    GoodAt O A C k (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem const_mul {k : ℕ} {p : MvPolynomial ℕ F} (hp : GoodAt O A C k p) {c : F} (hc : c ∈ O) :
    GoodAt O A C k (MvPolynomial.C c * p) := by
  refine ⟨fun ν h => hp.1 ν ?_, fun ν => ?_⟩
  · rw [MvPolynomial.coeff_C_mul] at h
    exact right_ne_zero_of_mul h
  · obtain ⟨y, hy, h1⟩ := hp.2 ν
    exact ⟨c * y, O.mul_mem hc hy, by rw [MvPolynomial.coeff_C_mul, h1]; ring⟩

theorem const {c : F} (hc : c ∈ O) : GoodAt O A C 0 (MvPolynomial.C c) := by
  refine ⟨fun ν h => ?_, fun ν => ?_⟩
  · rw [MvPolynomial.coeff_C] at h
    split_ifs at h with h0
    · subst h0; simp
    · exact absurd rfl h
  · rw [MvPolynomial.coeff_C]
    split_ifs with h0
    · subst h0; exact ⟨c, hc, by simp⟩
    · exact ⟨0, O.zero_mem, by simp⟩

theorem mul {j l : ℕ} {p q : MvPolynomial ℕ F} (hp : GoodAt O A C j p) (hq : GoodAt O A C l q) :
    GoodAt O A C (j + l) (p * q) := by
  classical
  refine ⟨fun ν h => ?_, fun ν => ?_⟩
  · rw [MvPolynomial.coeff_mul] at h
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := hp.1 _ (left_ne_zero_of_mul hne)
    have h2 := hq.1 _ (right_ne_zero_of_mul hne)
    rw [← hx, map_add, h1, h2]
  · choose y hy hyc using hp.2
    choose z hz hzc using hq.2
    refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal ν, y x.1 * z x.2, O.sum_mem fun x _ => O.mul_mem (hy _) (hz _),
      ?_⟩
    rw [MvPolynomial.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hyc, hzc, ← hx, map_add, pow_add, pow_add, mul_inv]
    ring

theorem pow {k : ℕ} {p : MvPolynomial ℕ F} (hp : GoodAt O A C k p) (n : ℕ) :
    GoodAt O A C (n * k) (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← map_one (MvPolynomial.C (σ := ℕ) (R := F))]
    exact const (O.one_mem)
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact ih.mul hp

theorem sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial ℕ F) {k : ℕ}
    (h : ∀ i ∈ s, GoodAt O A C k (p i)) : GoodAt O A C k (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero O A C k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The direct term** `A f_k / C^k`. -/
theorem direct (k : ℕ) : GoodAt O A C k (MvPolynomial.C (A * (C ^ k)⁻¹) * MvPolynomial.X k) := by
  refine ⟨fun ν h => ?_, fun ν => ?_⟩
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X'] at h
    split_ifs at h with h0
    · subst h0; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    · simp at h
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    split_ifs with h0
    · subst h0; exact ⟨1, O.one_mem, by simp⟩
    · exact ⟨0, O.zero_mem, by simp⟩

end GoodAt

/-- **Products of coordinates.**  A product of coordinates `g n ^ e n` has the budget
`∑ e n * wt n`. -/
theorem GoodAt.prod {α : Type*} {O : Subring F} {A C : F} (wt : α → ℕ) (g : α → MvPolynomial ℕ F)
    (s : Finset α) (e : α → ℕ) (h : ∀ n ∈ s, GoodAt O A C (wt n) (g n)) :
    GoodAt O A C (∑ n ∈ s, e n * wt n) (∏ n ∈ s, g n ^ e n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    rw [← map_one (MvPolynomial.C (σ := ℕ) (R := F))]
    exact GoodAt.const O.one_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((h a (Finset.mem_insert_self _ _)).pow (e a)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [CharZero F]

/-- **Substitution of coordinates.**  A polynomial all of whose monomials have coordinate weight
`K`, evaluated at coordinates `g n` of budget `wt n` (for the letters that occur), has budget `K`.
-/
theorem GoodAt.subst {α : Type*} {O : Subring F} {A C : F} (hQ : ∀ q : ℚ, (q : F) ∈ O)
    (p : MvPolynomial α ℚ) (g : α → MvPolynomial ℕ F) (wt : α → ℕ) (K : ℕ)
    (hsup : ∀ d ∈ p.support, (d.sum fun n e => e * wt n) = K)
    (hg : ∀ d ∈ p.support, ∀ n ∈ d.support, GoodAt O A C (wt n) (g n)) :
    GoodAt O A C K (MvPolynomial.aeval g p) := by
  classical
  rw [show MvPolynomial.aeval g p =
    MvPolynomial.aeval g (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v)) from
      congrArg _ p.as_sum, map_sum]
  refine GoodAt.sum _ _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_apply]
  have hprod := GoodAt.prod (O := O) (A := A) (C := C) wt g d.support (fun n => d n) (hg d hd)
  have hK : ∑ n ∈ d.support, d n * wt n = K := hsup d hd
  rw [hK] at hprod
  have h1 : (MvPolynomial.C (algebraMap ℚ F (p.coeff d)) : MvPolynomial ℕ F) *
      d.prod (fun n e => g n ^ e) = MvPolynomial.C (p.coeff d : F) * ∏ n ∈ d.support, g n ^ d n := by
    rw [eq_ratCast]; rfl
  rw [h1]
  exact hprod.const_mul (hQ _)

omit [CharZero F] in
/-- **The induction of `rt:principal-pivot-budget`.**  If `C^k (c_k Z_k + Ψ_k^<) = A f_k`, with
`c_k` a unit of `O` and `Ψ_k^<` of budget `k` whenever `Z_1, …, Z_{k-1}` are good, then every `Z_k`
is good: the budget `A^{|ν|} C^{-k} O` is closed under the products of earlier `Z_j` (weights and
`C`-depths add, as do the `A`-exponents) and under division by the `O`-unit `c_k`. -/
theorem good_of_homogeneous {O : Subring F} {A C : F} (hC : C ≠ 0) (M : ℕ)
    (Z P : ℕ → MvPolynomial ℕ F) (c : ℕ → F) (hc0 : ∀ k, c k ≠ 0)
    (hc : ∀ k, c k ∈ O ∧ (c k)⁻¹ ∈ O)
    (hP : ∀ k, 1 ≤ k → k ≤ M → (∀ j, 1 ≤ j → j < k → GoodAt O A C j (Z j)) →
      GoodAt O A C k (P k))
    (hZ : ∀ k, 1 ≤ k → k ≤ M → MvPolynomial.C (C ^ k) *
      (MvPolynomial.C (c k) * Z k + P k) = MvPolynomial.C A * MvPolynomial.X k) :
    ∀ k, 1 ≤ k → k ≤ M → GoodAt O A C k (Z k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkM
    have hPk := hP k hk1 hkM fun j hj1 hjk => ih j hjk hj1 (by omega)
    have hCk : C ^ k ≠ 0 := pow_ne_zero k hC
    have h1 : ∀ Y : MvPolynomial ℕ F, MvPolynomial.C ((C ^ k)⁻¹) * (MvPolynomial.C (C ^ k) * Y) = Y := by
      intro Y
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hCk, map_one, one_mul]
    have e1 : MvPolynomial.C (c k) * Z k = MvPolynomial.C (A * (C ^ k)⁻¹) * MvPolynomial.X k - P k := by
      have := congrArg (fun Y => MvPolynomial.C ((C ^ k)⁻¹) * Y) (hZ k hk1 hkM)
      simp only [h1] at this
      rw [eq_sub_iff_add_eq, this, ← mul_assoc, ← map_mul, mul_comm ((C ^ k)⁻¹) A]
    have e2 : Z k = MvPolynomial.C ((c k)⁻¹) * (MvPolynomial.C (c k) * Z k) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc0 k), map_one, one_mul]
    rw [e2, e1]
    exact ((GoodAt.direct k).sub hPk).const_mul (hc k).2

end good

end SkewRibbonRecognition
