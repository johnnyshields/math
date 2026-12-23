-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/LeadingTerm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/LeadingTerm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/LeadingTerm.lean (dependency closure of the cell admission)
import SkewGluing.RowInvariants
import Mathlib.Algebra.Ring.GeomSum

/-!
# Powers with a unique lightest monomial are injective

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and
zero span remainder" (`app:empty`): from `κ(X)^μ = κ(Y)^μ` conclude `κ(X) = κ(Y)`, where each `κ`
is a Jacobi--Trudi determinant of the minor type.

A polynomial in the `h_k` has a *lightest monomial* `m` of coefficient `c` if every other monomial
of its support has strictly larger `sqWeight`.  The weight is additive, so lightest monomials
multiply, and a power with unit coefficient has the power of the monomial as lightest monomial.
If `a^μ = b^μ` with both lightest coefficients one, comparing lightest monomials gives equal
monomials, and the geometric sum in `a^μ - b^μ = (a - b) ∑ a^i b^{μ-1-i}` has lightest coefficient
`μ ≠ 0`, so `a = b`.

Sorry-free.

**Differs from the paper's route.**  The paper compares positive associates through positivity on
a positive alphabet; here the unique lightest monomial of each determinant (coefficient one, from
the extremal-monomial argument) does the same job directly in the `h`-variables.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial Finset

/-- `f` has lightest monomial `m` with coefficient `c`. -/
def LeadC (f : Lambda) (m : ℕ+ →₀ ℕ) (c : ℚ) : Prop :=
  f.coeff m = c ∧ ∀ m', f.coeff m' ≠ 0 → m' ≠ m → sqWeight m < sqWeight m'

theorem LeadC.mul {f g : Lambda} {m n : ℕ+ →₀ ℕ} {c c' : ℚ} (hf : LeadC f m c)
    (hg : LeadC g n c') : LeadC (f * g) (m + n) (c * c') := by
  have key : ∀ a b, f.coeff a ≠ 0 → g.coeff b ≠ 0 →
      sqWeight (m + n) ≤ sqWeight (a + b) ∧ (sqWeight (a + b) = sqWeight (m + n) → a = m ∧ b = n) := by
    intro a b ha hb
    have h1 : sqWeight m ≤ sqWeight a := by
      by_cases e : a = m
      · rw [e]
      · exact (hf.2 a ha e).le
    have h2 : sqWeight n ≤ sqWeight b := by
      by_cases e : b = n
      · rw [e]
      · exact (hg.2 b hb e).le
    refine ⟨by rw [map_add, map_add]; omega, fun hw => ?_⟩
    rw [map_add, map_add] at hw
    constructor
    · by_contra e
      have := hf.2 a ha e; omega
    · by_contra e
      have := hg.2 b hb e; omega
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (m, n)]
    · rw [hf.1, hg.1]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h0 : f.coeff p.1 * g.coeff p.2 = 0
      · exact h0
      · exfalso
        obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h0
        obtain ⟨-, h⟩ := key p.1 p.2 ha hb
        obtain ⟨e1, e2⟩ := h (by rw [hp])
        exact hne (Prod.ext e1 e2)
    · intro h
      exfalso; apply h
      rw [Finset.mem_antidiagonal]
  · intro s hs hne
    rw [coeff_mul] at hs
    obtain ⟨p, hp, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne0
    obtain ⟨hle, hiff⟩ := key p.1 p.2 ha hb
    rw [← hp] at hne ⊢
    refine lt_of_le_of_ne hle (fun e => hne ?_)
    obtain ⟨e1, e2⟩ := hiff e.symm
    rw [e1, e2]

theorem LeadC.add {f g : Lambda} {m : ℕ+ →₀ ℕ} {c c' : ℚ} (hf : LeadC f m c) (hg : LeadC g m c') :
    LeadC (f + g) m (c + c') := by
  refine ⟨by rw [MvPolynomial.coeff_add, hf.1, hg.1], fun m' h hne => ?_⟩
  rw [MvPolynomial.coeff_add] at h
  by_cases h1 : f.coeff m' = 0
  · rw [h1, zero_add] at h; exact hg.2 m' h hne
  · exact hf.2 m' h1 hne

theorem leadC_one : LeadC (1 : Lambda) 0 1 := by
  refine ⟨by simp, fun m' h hne => ?_⟩
  rw [coeff_one] at h
  exfalso; exact h (if_neg (Ne.symm hne))

theorem LeadC.pow {f : Lambda} {m : ℕ+ →₀ ℕ} (hf : LeadC f m 1) (k : ℕ) :
    LeadC (f ^ k) (k • m) 1 := by
  induction k with
  | zero => simpa using leadC_one
  | succ k ih =>
    have := ih.mul hf
    rw [pow_succ, succ_nsmul]
    simpa using this

theorem LeadC.coeff_ne_zero {f : Lambda} {m : ℕ+ →₀ ℕ} {c : ℚ} (h : LeadC f m c) (hc : c ≠ 0) :
    f ≠ 0 := fun e => by have h1 := h.1; rw [e] at h1; simp at h1; exact hc h1.symm

/-- If `a^μ = b^μ` and both have a lightest monomial of coefficient one, then `a = b`. -/
theorem eq_of_pow_eq_of_leadC {a b : Lambda} {mA mB : ℕ+ →₀ ℕ} (hA : LeadC a mA 1)
    (hB : LeadC b mB 1) {μ : ℕ} (hμ : 1 ≤ μ) (h : a ^ μ = b ^ μ) : a = b := by
  have hAp := hA.pow μ
  have hBp := hB.pow μ
  rw [h] at hAp
  have hm : μ • mA = μ • mB := by
    by_contra hne
    have h1 := hBp.2 (μ • mA) (by rw [hAp.1]; exact one_ne_zero) hne
    have h2 := hAp.2 (μ • mB) (by rw [hBp.1]; exact one_ne_zero) (Ne.symm hne)
    omega
  have hmm : mA = mB := by
    ext k
    have := congrArg (fun x => x k) hm
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  subst hmm
  have hgeom : LeadC (∑ i ∈ range μ, a ^ i * b ^ (μ - 1 - i)) ((μ - 1) • mA) (μ : ℚ) := by
    have hterm : ∀ i ∈ range μ, LeadC (a ^ i * b ^ (μ - 1 - i)) ((μ - 1) • mA) 1 := by
      intro i hi
      have := (hA.pow i).mul (hB.pow (μ - 1 - i))
      have e : i • mA + (μ - 1 - i) • mA = (μ - 1) • mA := by
        rw [← add_nsmul]; congr 1; have := Finset.mem_range.mp hi; omega
      rw [e] at this
      simpa using this
    have : ∀ s : Finset ℕ, s ⊆ range μ →
        LeadC (∑ i ∈ s, a ^ i * b ^ (μ - 1 - i)) ((μ - 1) • mA) (s.card : ℚ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨by simp, fun m' h _ => ?_⟩
        simp at h
      | insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
        have := (hterm x (hs (Finset.mem_insert_self _ _))).add
          (ih (fun y hy => hs (Finset.mem_insert_of_mem hy)))
        push_cast
        simpa [add_comm] using this
    simpa using this (range μ) subset_rfl
  have hne : (∑ i ∈ range μ, a ^ i * b ^ (μ - 1 - i)) ≠ 0 :=
    hgeom.coeff_ne_zero (by exact_mod_cast (by omega : μ ≠ 0))
  have := geom_sum₂_mul a b μ
  rw [h, sub_self] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)

end SkewRibbonPeriod
