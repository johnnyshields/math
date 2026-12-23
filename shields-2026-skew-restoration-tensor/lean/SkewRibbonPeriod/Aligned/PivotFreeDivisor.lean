-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/PivotFreeDivisor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/PivotFreeDivisor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/PivotFreeDivisor.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Specialize
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# A common divisor of two images of coprime polynomials is pivot-free

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

Let `y_j = c_j h_{jp+w} + d_j` with `c_j ≠ 0` a polynomial in the generators below `p` and `d_j` a
polynomial in the generators below `jp+w`.  If `P`, `G` are relatively prime and `f` divides both
`P(y)` and `G(y)`, then `f` does not involve any pivot `h_{jp+w}`.

The proof specializes the non-pivot generators at a rational point where the finitely many relevant
`c_j` are nonzero and the derivative of `f` in the pivot survives.  The specialization turns
`P ↦ P(y)` into a triangular affine automorphism, so the specialized `f` is a unit, hence constant,
and its derivative vanishes.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- Algebra maps agreeing on the generators of a set agree on its supported polynomials. -/
theorem aeval_congr_supported {g g' : ℕ+ → Lambda} {T : Set ℕ+} (h : ∀ k ∈ T, g k = g' k)
    {f : Lambda} (hf : f ∈ supported ℚ T) : aeval g f = aeval g' f := by
  have hle : Algebra.adjoin ℚ (X '' T) ≤ AlgHom.equalizer (aeval g) (aeval g') := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, hk, rfl⟩
    simp [h k hk]
  have := hle (supported_eq_adjoin_X (R := ℚ) (s := T) ▸ hf)
  simpa using this

/-- Evaluating the specialization at the pivot values of `z` is evaluating at `z`. -/
theorem eval_spec (p : ℕ+) (w : ℕ) (z : ℕ+ → ℚ) (h : Lambda) :
    eval (fun j => z (pv p w j)) (spec p w z h) = eval z h := by
  classical
  have : (eval (fun j => z (pv p w j))).comp (spec p w z).toRingHom = (eval z : Lambda →+* ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro k
      by_cases hk : ∃ j, pv p w j = k
      · obtain ⟨j, rfl⟩ := hk
        simp [spec_pv]
      · simp [spec_nonpivot p w z hk]
  exact DFunLike.congr_fun this h

/-- A nonzero polynomial specializes to a nonzero polynomial at a good point. -/
theorem spec_ne_zero_of_eval {g : Lambda} {z : ℕ+ → ℚ} (p : ℕ+) (w : ℕ)
    (hz : eval z g ≠ 0) (t : ℕ+ → ℚ) (ht : t = z) : spec p w t g ≠ 0 := by
  subst ht
  intro h0
  apply hz
  rw [← eval_spec p w t g, h0]
  simp

/-- **Lemma S.**  A common divisor of the images of two relatively prime polynomials under a
triangular pivot substitution with low coefficients is free of every pivot. -/
theorem pivot_free_of_common_divisor (p : ℕ+) (w : ℕ) (c d : ℕ+ → Lambda)
    (hc0 : ∀ j, c j ≠ 0) (hcl : ∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p})
    (hdl : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv p w j}) {P G f : Lambda}
    (hPG : IsRelPrime P G)
    (hfP : f ∣ aeval (fun j => c j * X (pv p w j) + d j) P)
    (hfG : f ∣ aeval (fun j => c j * X (pv p w j) + d j) G) (j₀ : ℕ+) :
    f.degreeOf (pv p w j₀) = 0 := by
  classical
  by_contra hne
  set g := pderiv (pv p w j₀) f with hg
  have hg0 : g ≠ 0 := fun h => hne (degreeOf_eq_zero_of_pderiv_eq_zero h)
  set N : ℕ+ := (insert j₀ (P.vars ∪ G.vars)).sup id with hN
  have hle : ∀ k ∈ insert j₀ (P.vars ∪ G.vars), k ≤ N := fun k hk =>
    Finset.le_sup (f := id) hk
  have hPN : P ∈ supported ℚ {j : ℕ+ | j ≤ N} := by
    rw [mem_supported]; intro k hk
    exact hle k (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_coe.1 hk)))
  have hGN : G ∈ supported ℚ {j : ℕ+ | j ≤ N} := by
    rw [mem_supported]; intro k hk
    exact hle k (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_coe.1 hk)))
  have hQ : g * ∏ n ∈ Finset.range ((N : ℕ) + 1), c (Nat.toPNat' n) ≠ 0 :=
    mul_ne_zero hg0 (Finset.prod_ne_zero_iff.2 fun n _ => hc0 _)
  obtain ⟨z, hz⟩ : ∃ z : ℕ+ → ℚ,
      eval z (g * ∏ n ∈ Finset.range ((N : ℕ) + 1), c (Nat.toPNat' n)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (MvPolynomial.funext fun z => by simpa using hall z)
  rw [map_mul] at hz
  have hzg : eval z g ≠ 0 := left_ne_zero_of_mul hz
  have hzc : ∀ j ≤ N, eval z (c j) ≠ 0 := by
    intro j hj
    have := right_ne_zero_of_mul hz
    rw [map_prod] at this
    have hj' : (j : ℕ) ∈ Finset.range ((N : ℕ) + 1) := by
      have := (PNat.coe_le_coe j N).2 hj
      exact Finset.mem_range.2 (by omega)
    have h2 := Finset.prod_ne_zero_iff.1 this (j : ℕ) hj'
    simpa using h2
  set a : ℕ+ → ℚ := fun j => if j ≤ N then eval z (c j) else 1 with ha
  set dd : ℕ+ → Lambda := fun j => if j ≤ N then spec p w z (d j) else 0 with hdd
  have ha0 : ∀ j, a j ≠ 0 := by
    intro j; simp only [ha]; split_ifs with h
    · exact hzc j h
    · exact one_ne_zero
  have hdds : ∀ j, dd j ∈ supported ℚ {k : ℕ+ | k < j} := by
    intro j; simp only [hdd]; split_ifs
    · exact spec_supported_lt p w z (hdl j)
    · exact Subalgebra.zero_mem _
  have hspec : ∀ F : Lambda, F ∈ supported ℚ {j : ℕ+ | j ≤ N} →
      spec p w z (aeval (fun j => c j * X (pv p w j) + d j) F) =
        aeval (fun j => C (a j) * X j + dd j) F := by
    intro F hF
    have h1 : spec p w z (aeval (fun j => c j * X (pv p w j) + d j) F) =
        aeval (fun j => spec p w z (c j * X (pv p w j) + d j)) F := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [h1]
    refine aeval_congr_supported (fun k hk => ?_) hF
    have hk' : k ≤ N := hk
    simp only [map_add, map_mul, spec_pv, spec_low p w z (hcl k), ha, hdd, hk', if_true]
  have hΓP := hspec P hPN
  have hΓG := hspec G hGN
  have hd1 : spec p w z f ∣ aeval (fun j => C (a j) * X j + dd j) P := by
    rw [← hΓP]; exact map_dvd _ hfP
  have hd2 : spec p w z f ∣ aeval (fun j => C (a j) * X j + dd j) G := by
    rw [← hΓG]; exact map_dvd _ hfG
  have hcop := (isRelPrime_triangular_iff ha0 hdds).2 hPG
  have hunit : IsUnit (spec p w z f) := hcop hd1 hd2
  obtain ⟨u, -, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hunit
  have hder : pderiv j₀ (spec p w z f) = 0 := by rw [hu]; simp
  rw [pderiv_spec] at hder
  exact spec_ne_zero_of_eval p w hzg z rfl hder

end SkewRibbonPeriod
