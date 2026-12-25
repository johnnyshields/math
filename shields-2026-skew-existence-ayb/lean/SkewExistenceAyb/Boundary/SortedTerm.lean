/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Irreducibility
import Mathlib.Algebra.Order.Rearrangement

/-!
# The sorted term of a Jacobi--Trudi minor

Formalizes `shields-2026-skew-existence-ayb.tex`, «The two boundary inputs», «Proper and whole
squares» (`sec:inputs`, `subsec:proper`).

For strictly increasing row and column positions `x`, `y` with `y ≤ x` the identity term of
`det (h_{x_i - y_j})` is the only one minimizing the sum of the squared index differences.  It
has coefficient one, so the minor is nonzero, even when some factors are units.
-/

namespace SkewExistenceAyb

open SkewGluing MvPolynomial

/-- The exponent of the monomial `h_n` (the zero exponent for `n = 0`, `h_0 = 1`). -/
noncomputable def hExp (n : ℕ) : ℕ+ →₀ ℕ := if h : 0 < n then Finsupp.single ⟨n, h⟩ 1 else 0

theorem hPos_eq_monomial (n : ℕ) : hPos n = monomial (hExp n) (1 : ℚ) := by
  unfold hPos hExp
  split_ifs with h
  · rfl
  · rfl

/-- The sum of the squared indices of a monomial in the complete letters. -/
noncomputable def sqWeight : (ℕ+ →₀ ℕ) →+ ℕ :=
  (Finsupp.linearCombination ℕ fun k : ℕ+ => (k : ℕ) ^ 2).toAddMonoidHom

theorem sqWeight_hExp (n : ℕ) : sqWeight (hExp n) = n ^ 2 := by
  unfold hExp sqWeight
  split_ifs with h
  · change Finsupp.linearCombination ℕ (fun k : ℕ+ => (k : ℕ) ^ 2) (Finsupp.single ⟨n, h⟩ 1) = _
    exact (Finsupp.linearCombination_single ℕ _ _).trans (by simp)
  · simp [show n = 0 by omega]

variable {m : ℕ}

/-- The Jacobi--Trudi minor on the row positions `x` and the column positions `y`. -/
noncomputable def jtDet (x y : Fin m → ℕ) : Lambda :=
  (Matrix.of fun i j : Fin m => hh ((x i : ℤ) - y j)).det

/-- The exponent of the sorted term `∏ h_{x_i - y_i}`. -/
noncomputable def sortedExp (x y : Fin m → ℕ) : ℕ+ →₀ ℕ := ∑ i, hExp (x i - y i)

private theorem prod_entry (x y : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    ∏ i, hh ((x (σ i) : ℤ) - y i) =
      if (∀ i, y i ≤ x (σ i)) then monomial (∑ i, hExp (x (σ i) - y i)) (1 : ℚ) else 0 := by
  split_ifs with h
  · rw [monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Nat.cast_sub (h i), hh_natCast, hPos_eq_monomial]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hh_of_neg (by omega))

/-- Every monomial of the minor comes from a feasible permutation. -/
theorem exists_perm_of_coeff_jtDet_ne_zero {x y : Fin m → ℕ} {d : ℕ+ →₀ ℕ}
    (hd : (jtDet x y).coeff d ≠ 0) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, y i ≤ x (σ i)) ∧ d = ∑ i, hExp (x (σ i) - y i) := by
  classical
  unfold jtDet at hd
  rw [Matrix.det_apply, coeff_sum] at hd
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  simp only [Matrix.of_apply] at hσ
  rw [prod_entry, Units.smul_def, coeff_smul] at hσ
  refine ⟨σ, ?_⟩
  split_ifs at hσ with h
  · rw [coeff_monomial] at hσ
    split_ifs at hσ with he
    · exact ⟨h, he.symm⟩
    · simp at hσ
  · simp at hσ

/-- **Strict rearrangement.**  A feasible permutation has sum of squared differences at least that
of the identity, with equality only for the identity. -/
theorem sqWeight_sortedExp_le {x y : Fin m → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (hle : ∀ i, y i ≤ x i) {σ : Equiv.Perm (Fin m)} (hσ : ∀ i, y i ≤ x (σ i)) :
    sqWeight (sortedExp x y) ≤ sqWeight (∑ i, hExp (x (σ i) - y i)) ∧
      (sqWeight (∑ i, hExp (x (σ i) - y i)) = sqWeight (sortedExp x y) → σ = 1) := by
  have hmono : Monovary (fun i => (x i : ℤ)) (fun i => (y i : ℤ)) := by
    intro i j hij
    have : i < j := hy.lt_iff_lt.mp (Nat.cast_lt.mp hij)
    exact Nat.cast_le.mpr (hx this).le
  have hr : ∑ i, (x (σ i) : ℤ) * y i ≤ ∑ i, (x i : ℤ) * y i :=
    hmono.sum_comp_perm_mul_le_sum_mul
  have key : ∀ τ : Equiv.Perm (Fin m), (∀ i, y i ≤ x (τ i)) →
      (sqWeight (∑ i, hExp (x (τ i) - y i)) : ℤ) =
        (∑ i, (x i : ℤ) ^ 2) + (∑ i, (y i : ℤ) ^ 2) - 2 * ∑ i, (x (τ i) : ℤ) * y i := by
    intro τ hτ
    rw [map_sum, Nat.cast_sum]
    simp only [sqWeight_hExp]
    rw [← Equiv.sum_comp τ (fun i => (x i : ℤ) ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast [hτ i]
    ring
  have h1 := key 1 (by simpa using hle)
  have h2 := key σ hσ
  simp only [Equiv.Perm.one_apply] at h1
  unfold sortedExp
  constructor
  · omega
  · intro he
    have heq : ∑ i, (x (σ i) : ℤ) * y i = ∑ i, (x i : ℤ) * y i := by
      rw [he] at h2; omega
    have hv := (hmono.sum_comp_perm_mul_eq_sum_mul_iff).mp heq
    have hσmono : StrictMono σ := by
      intro i j hij
      have hyy : (y i : ℤ) < y j := by exact_mod_cast hy hij
      have : (x (σ i) : ℤ) ≤ x (σ j) := hv hyy
      have hle' : σ i ≤ σ j := hx.le_iff_le.mp (by exact_mod_cast this)
      exact lt_of_le_of_ne hle' (fun e => hij.ne (σ.injective e))
    have hid : (σ : Fin m → Fin m) = id :=
      (hσmono.range_inj_of_wellFoundedLT strictMono_id).mp (by simp [σ.surjective.range_eq])
    exact Equiv.ext fun i => by simpa using congrFun hid i

/-- **The sorted term has coefficient one.** -/
theorem coeff_sortedExp_jtDet {x y : Fin m → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (hle : ∀ i, y i ≤ x i) : (jtDet x y).coeff (sortedExp x y) = 1 := by
  classical
  unfold jtDet
  rw [Matrix.det_apply, coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [Matrix.of_apply, Equiv.Perm.sign_one, one_smul]
    rw [prod_entry x y 1, ite_eq_left (by simpa using hle), coeff_monomial,
      ite_eq_left (by simp [sortedExp])]
  · intro σ _ hσ
    simp only [Matrix.of_apply]
    rw [prod_entry, Units.smul_def, coeff_smul]
    split_ifs with h
    · rw [coeff_monomial]
      split_ifs with he
      · exact absurd ((sqWeight_sortedExp_le hx hy hle h).2 (by rw [he])) hσ
      · simp
    · simp
  · simp

/-- **The proper square is nonsingular.** -/
theorem jtDet_ne_zero {x y : Fin m → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (hle : ∀ i, y i ≤ x i) : jtDet x y ≠ 0 := by
  intro h
  have := coeff_sortedExp_jtDet hx hy hle
  rw [h] at this
  simp at this

/-- The sorted term is the unique monomial of least sum of squared indices. -/
theorem sqWeight_min_jtDet {x y : Fin m → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (hle : ∀ i, y i ≤ x i) {d : ℕ+ →₀ ℕ} (hd : (jtDet x y).coeff d ≠ 0) :
    sqWeight (sortedExp x y) ≤ sqWeight d ∧
      (sqWeight d = sqWeight (sortedExp x y) → d = sortedExp x y) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_perm_of_coeff_jtDet_ne_zero hd
  have := sqWeight_sortedExp_le hx hy hle hσ
  refine ⟨this.1, fun he => ?_⟩
  rw [this.2 he]
  simp [sortedExp]

/-! ## Ordinary degree in the letters -/

/-- The number of letters of a monomial, with multiplicity. -/
noncomputable def letterCount : (ℕ+ →₀ ℕ) →+ ℕ :=
  (Finsupp.linearCombination ℕ fun _ : ℕ+ => (1 : ℕ)).toAddMonoidHom

theorem letterCount_hExp (n : ℕ) : letterCount (hExp n) = if 0 < n then 1 else 0 := by
  unfold hExp letterCount
  split_ifs with h
  · change Finsupp.linearCombination ℕ (fun _ : ℕ+ => (1 : ℕ)) (Finsupp.single ⟨n, h⟩ 1) = _
    exact (Finsupp.linearCombination_single ℕ _ _).trans (by simp)
  · exact map_zero _

theorem letterCount_le_of_coeff_jtDet_ne_zero {x y : Fin m → ℕ} {d : ℕ+ →₀ ℕ}
    (hd : (jtDet x y).coeff d ≠ 0) : letterCount d ≤ m := by
  obtain ⟨σ, -, rfl⟩ := exists_perm_of_coeff_jtDet_ne_zero hd
  rw [map_sum]
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  rw [letterCount_hExp]; split_ifs <;> omega

/-- When all the sorted differences are positive the sorted term has as many letters as the
minor has rows. -/
theorem letterCount_sortedExp {x y : Fin m → ℕ} (hlt : ∀ i, y i < x i) :
    letterCount (sortedExp x y) = m := by
  unfold sortedExp
  rw [map_sum, Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro i _
    have := hlt i
    rw [letterCount_hExp, ite_eq_left (by omega)]

end SkewExistenceAyb
