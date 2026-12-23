/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Degree/SortedMonomial.lean (parity-word converse `parity_converse`, equal word counts give equal skew determinants)
import SkewParityWord.Basic

/-!
# The sorted monomial of a Jacobi–Trudi determinant

Supports `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the determinant»
(`sec:equivalence`), the final paragraphs of the proof of `thm:parity`: for strictly increasing
row ends and row starts `x, y` with `y_i ≤ x_i`, the diagonal monomial of the determinant
`det (h_{x_i - y_j})` has coefficient `1`, because among all permutation terms the identity is
the only one with the same multiset of positive gaps (strict rearrangement of the sum of squared
gaps).  The statements are about the polynomial ring `Lam` alone and mention no flag pair.

The monomial is the exponent `gapMon g` of the positive gaps `g i`; `sqSum` and `degFun` are the
additive functionals on exponents that read off the sum of squares and the degree.  Variables
that occur in a polynomial are controlled through `MvPolynomial.supported`, and the determinant
of a matrix with entries in a subalgebra lies in it.

Sorry-free.
-/

namespace SkewParityWord

open MvPolynomial Finset

/-! ## The exponent of a product of generators -/

/-- The exponent monomial recording the positive gaps `g i`: the generator `h_{g i}` for each
`g i > 0`, and nothing for `g i ≤ 0` (`h₀ = 1`). -/
noncomputable def gapMon {k : ℕ} (g : Fin k → ℤ) : ℕ →₀ ℕ :=
  ∑ i, if 0 < g i then Finsupp.single (g i).toNat 1 else 0

/-- For a nonnegative index, `h_g` is the monomial recording it. -/
theorem hh_eq_monomial {g : ℤ} (hg : 0 ≤ g) :
    hh g = monomial (if 0 < g then Finsupp.single g.toNat 1 else 0) 1 := by
  unfold hh
  rcases hg.lt_or_eq with h | h
  · have h1 : ¬ g < 0 := by omega
    have h2 : g ≠ 0 := by omega
    simp [h1, h2, h, MvPolynomial.X]
  · subst h
    simp

/-- A product of generators is the monomial `gapMon g` if every index is nonnegative, and zero
otherwise. -/
theorem prod_hh {k : ℕ} (g : Fin k → ℤ) :
    ∏ i, hh (g i) = if (∀ i, 0 ≤ g i) then monomial (gapMon g) 1 else 0 := by
  split_ifs with h
  · rw [gapMon, monomial_sum_one]
    exact Finset.prod_congr rfl fun i _ ↦ hh_eq_monomial (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hh, hi])

/-- The functional `∑ d, m d * d ^ 2` on exponents: the sum of squares of the gaps. -/
noncomputable def sqSum : (ℕ →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom fun d ↦ AddMonoidHom.mulRight (d ^ 2)

/-- The functional `∑ d, m d` on exponents: the degree when each generator has degree one. -/
noncomputable def degFun : (ℕ →₀ ℕ) →+ ℕ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℕ

theorem sqSum_gapMon {k : ℕ} (g : Fin k → ℤ) (hg : ∀ i, 0 ≤ g i) :
    (sqSum (gapMon g) : ℤ) = ∑ i, g i ^ 2 := by
  rw [gapMon, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 0 < g i
  · simp [h, sqSum, max_eq_left h.le]
  · have : g i = 0 := by have := hg i; omega
    simp [this]

theorem degFun_gapMon_of_pos {k : ℕ} (g : Fin k → ℤ) (hg : ∀ i, 0 < g i) :
    degFun (gapMon g) = k := by
  rw [gapMon, map_sum]
  simp [hg, degFun]

/-! ## Strict rearrangement -/

/-- A permutation with `∑ y_i x_{σ i} = ∑ y_i x_i` for strictly increasing `x, y` is trivial. -/
theorem perm_eq_one_of_sum_eq {k : ℕ} {x y : Fin k → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (σ : Equiv.Perm (Fin k)) (h : ∑ i, y i * x (σ i) = ∑ i, y i * x i) : σ = 1 := by
  have hmv : Monovary y x := fun i j hij ↦ (hy (hx.lt_iff_lt.mp hij)).le
  have h2 := (Monovary.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ) hmv).mp h
  have hσ : StrictMono σ := by
    intro i j hij
    by_contra hnot
    have hji : σ j ≤ σ i := not_lt.mp hnot
    have hne : σ j ≠ σ i := fun e ↦ absurd (σ.injective e) (ne_of_gt hij)
    have hlt : x (σ j) < x (σ i) := hx (lt_of_le_of_ne hji hne)
    have := h2 hlt
    exact absurd (hy.le_iff_le.mp this) (not_le.mpr hij)
  have : (σ : Fin k → Fin k) = id := hσ.eq_id
  exact Equiv.ext fun i ↦ congrFun this i

/-- **The sorted monomial survives.**  For strictly increasing `x, y` with `y_i ≤ x_i`, the
monomial `∏ h_{x_i - y_i}` has coefficient `1` in `det (h_{x_i - y_j})`.  Another permutation term
with the same monomial would have the same multiset of gaps and hence the same sum of squares,
which strict rearrangement forbids.  Gaps equal to zero are allowed. -/
theorem det_coeff_sorted {k : ℕ} (x y : Fin k → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i, y i ≤ x i) :
    (Matrix.of fun i j : Fin k ↦ hh ((x i : ℤ) - y j)).det.coeff
        (gapMon fun i ↦ (x i : ℤ) - y i) = 1 := by
  rw [Matrix.det_apply', coeff_sum]
  rw [Finset.sum_eq_single 1]
  · simp [prod_hh, hxy]
  · intro σ _ hσ
    simp only [Matrix.of_apply]
    rw [prod_hh]
    split_ifs with hnn
    · rw [← map_intCast (C : ℚ →+* Lam), coeff_C_mul, coeff_monomial]
      split_ifs with hm
      · exfalso
        apply hσ
        have hnn1 : ∀ i, 0 ≤ ((x i : ℤ) - y i) := fun i ↦ by have := hxy i; omega
        have h1 := congrArg sqSum hm
        have h2 := congrArg (fun z : ℕ ↦ (z : ℤ)) h1
        simp only [sqSum_gapMon _ hnn, sqSum_gapMon _ hnn1] at h2
        have e1 : ∑ i, ((x (σ i) : ℤ) - y i) ^ 2 = ∑ i, (x (σ i) : ℤ) ^ 2 + ∑ i, (y i : ℤ) ^ 2
            - 2 * ∑ i, (y i : ℤ) * x (σ i) := by
          have : ∀ i, ((x (σ i) : ℤ) - y i) ^ 2
              = (x (σ i) : ℤ) ^ 2 + (y i : ℤ) ^ 2 - 2 * ((y i : ℤ) * x (σ i)) := fun i ↦ by ring
          simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have e2 : ∑ i, ((x i : ℤ) - y i) ^ 2 = ∑ i, (x i : ℤ) ^ 2 + ∑ i, (y i : ℤ) ^ 2
            - 2 * ∑ i, (y i : ℤ) * x i := by
          have : ∀ i, ((x i : ℤ) - y i) ^ 2
              = (x i : ℤ) ^ 2 + (y i : ℤ) ^ 2 - 2 * ((y i : ℤ) * x i) := fun i ↦ by ring
          simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have e3 : ∑ i, (x (σ i) : ℤ) ^ 2 = ∑ i, (x i : ℤ) ^ 2 :=
          Equiv.sum_comp σ fun i ↦ (x i : ℤ) ^ 2
        have e4 : ∑ i, (y i : ℤ) * x (σ i) = ∑ i, (y i : ℤ) * x i := by
          linarith
        exact perm_eq_one_of_sum_eq hx hy σ (by exact_mod_cast e4)
      · simp
    · simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Variables and degrees -/

/-- The generator `h_g` with `g < n` involves only variables below `n`. -/
theorem hh_mem_supported {g : ℤ} {n : ℕ} (hg : g < n) : hh g ∈ supported ℚ (Set.Iio n) := by
  unfold hh
  split_ifs with h1 h2
  · exact Subalgebra.zero_mem _
  · exact Subalgebra.one_mem _
  · refine X_mem_supported.mpr ?_
    simp only [Set.mem_Iio]
    omega

/-- The determinant of a matrix with entries in a subalgebra lies in the subalgebra. -/
theorem det_mem_supported {k : ℕ} {S : Set ℕ} (A : Matrix (Fin k) (Fin k) Lam)
    (h : ∀ i j, A i j ∈ supported ℚ S) : A.det ∈ supported ℚ S := by
  let A' : Matrix (Fin k) (Fin k) (supported ℚ S) := fun i j ↦ ⟨A i j, h i j⟩
  have hA : (supported ℚ S).val.mapMatrix A' = A := by
    ext i j
    rfl
  rw [← hA, ← AlgHom.map_det]
  exact (A'.det).2

/-- Every generator has degree at most one. -/
theorem totalDegree_hh_le (g : ℤ) : (hh g).totalDegree ≤ 1 := by
  unfold hh
  split_ifs
  · simp
  · simp
  · simp

/-- A determinant of order `k` in entries of degree at most one has degree at most `k`. -/
theorem totalDegree_det_le {k : ℕ} (A : Matrix (Fin k) (Fin k) Lam)
    (h : ∀ i j, (A i j).totalDegree ≤ 1) : A.det.totalDegree ≤ k := by
  rw [Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun σ _ ↦ ?_
  rw [← map_intCast (C : ℚ →+* Lam)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ h _ _
    _ = k := by simp

/-- A monomial of a polynomial supported on `S` has exponent zero off `S`. -/
theorem apply_eq_zero_of_mem_supported {p : Lam} {S : Set ℕ} (hp : p ∈ supported ℚ S)
    {m : ℕ →₀ ℕ} (hm : m ∈ p.support) {i : ℕ} (hi : i ∉ S) : m i = 0 := by
  by_contra h
  have hmi : i ∈ m.support := Finsupp.mem_support_iff.mpr h
  have : i ∈ p.vars := (mem_vars_iff_mem_support i).mpr ⟨m, hm, hmi⟩
  exact hi (mem_supported.mp hp (Finset.mem_coe.mpr this))

/-- A positive index gives the corresponding generator. -/
theorem hh_natCast {n : ℕ} (hn : 0 < n) : hh (n : ℤ) = MvPolynomial.X n := by
  unfold hh
  have h1 : ¬ (n : ℤ) < 0 := by omega
  simp [h1, hn.ne']

end SkewParityWord
