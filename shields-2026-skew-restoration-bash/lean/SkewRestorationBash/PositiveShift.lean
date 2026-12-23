/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Shields.LinearAlgebra.Matrix.ToeplitzLower
import SkewRestorationBash.PhysicalField

/-!
# Positive weights rule out nonpositive shifts

The summed Rota–Baxter defect in `a24cap:summed-RB` is taken in the coefficient
model of the truncated polynomial algebra. At the least shift, two products
cancel and the remaining coefficient is a negative weighted sum of squares.
-/

namespace SkewRestorationBash

open scoped BigOperators
open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

variable {K ι : Type*} {n : ℕ}

section Squares

private theorem eq_zero_of_sum_mul_self_eq_zero [Field K] [IsFormallyReal K] [Fintype ι]
    (x : ι → K) (h : ∑ i, x i * x i = 0) (i : ι) : x i = 0 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun j => x j * x j) (Finset.mem_univ i)] at h
  exact mul_self_eq_zero.mp <| IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (x i))
    (IsSumSq.sum_mul_self (Finset.univ.erase i) x) h

/-- A positive integral weight repeats its square at least once. -/
private theorem eq_zero_of_weighted_squares [Field K] [IsFormallyReal K] [Fintype ι]
    (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i) (x : ι → K)
    (h : ∑ i, (weight i : K) * (x i * x i) = 0) (i : ι) : x i = 0 := by
  let y : (Σ i, Fin (weight i)) → K := fun j => x j.1
  have hy : ∑ j, y j * y j = 0 := by
    rw [Fintype.sum_sigma]
    simpa only [y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  exact eq_zero_of_sum_mul_self_eq_zero y hy ⟨i, ⟨0, hpos i⟩⟩

end Squares

section Coefficients

variable [CommRing K]

/-- Extend the retained coefficients by zero, without wrapping any exponent. -/
def truncatedCoefficient (x : Fin n → K) (j : ℕ) : K :=
  if h : j < n then x ⟨j, h⟩ else 0

@[simp] theorem truncated_coefficient_fin (x : Fin n → K) (j : Fin n) :
    truncatedCoefficient x j.val = x j := dite_eq_left j.isLt

/-- The retained monomial `z^j` in coefficient coordinates. -/
def truncatedMonomial (j : Fin n) : Fin n → K := Pi.single j 1

/-- Multiplication modulo `z^n`: convolution followed by restriction to `Fin n`. -/
def truncatedMul (x y : Fin n → K) : Fin n → K :=
  fun j => Shields.convCoeff (truncatedCoefficient x) (truncatedCoefficient y) j.val

/-- Finite lower Toeplitz matrix action is multiplication modulo `z^n` by its
retained first-column coefficients. -/
theorem toeplitz_lower_mulVec_eq_truncated_mul (a : ℕ → K) (y : Fin n → K) :
    Shields.toeplitzLower a n *ᵥ y = truncatedMul (fun j => a j.val) y := by
  funext k
  let f (j : ℕ) := (if j ≤ k.val then a (k.val - j) else 0) * truncatedCoefficient y j
  have hsum : (Shields.toeplitzLower a n *ᵥ y) k = ∑ j ∈ Finset.range n, f j := by
    rw [Finset.sum_range f]
    simp only [Matrix.mulVec, dotProduct, Shields.toeplitzLower_apply, f, truncated_coefficient_fin]
  rw [hsum]
  have hsub : Finset.range (k.val + 1) ⊆ Finset.range n :=
    Finset.range_mono (Nat.succ_le_of_lt k.isLt)
  rw [← Finset.sum_subset hsub ?_]
  · unfold truncatedMul Shields.convCoeff
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk := Finset.mem_range_succ_iff.mp hj
    have hkn : k.val - j < n := (Nat.sub_le _ _).trans_lt k.isLt
    simp only [f, ite_eq_left hjk, truncatedCoefficient, dite_eq_left hkn]
  · intro j _ hj
    have hjk : ¬ j ≤ k.val := fun h => hj (Finset.mem_range_succ_iff.mpr h)
    simp only [f, ite_eq_right hjk, zero_mul]

theorem truncated_mul_apply (x y : Fin n → K) (k : Fin n) :
    truncatedMul x y k = ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k.val,
      truncatedCoefficient x j.1 * truncatedCoefficient y j.2 := by
  calc
    _ = ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k.val, truncatedCoefficient x j.2 *
        truncatedCoefficient y j.1 :=
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => truncatedCoefficient x b * truncatedCoefficient y a) k.val).symm
    _ = _ := Finset.Nat.sum_antidiagonal_swap
      (f := fun j => truncatedCoefficient x j.1 * truncatedCoefficient y j.2)

/-- The coefficient product agrees with ordinary polynomial multiplication on every
retained coefficient, irrespective of the representatives above the cut. -/
theorem truncated_mul_polynomial_coeff (p q : Polynomial K) (k : Fin n) :
    truncatedMul (fun j => p.coeff j.val) (fun j => q.coeff j.val) k = (p * q).coeff k.val := by
  rw [truncated_mul_apply, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  have hk := k.isLt
  have h1 : j.1 < n := by omega
  have h2 : j.2 < n := by omega
  simp only [truncatedCoefficient, dite_eq_left h1, dite_eq_left h2]

theorem truncated_mul_comm (x y : Fin n → K) : truncatedMul x y = truncatedMul y x := by
  funext k
  rw [truncated_mul_apply, truncated_mul_apply]
  calc
    _ = ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k.val, truncatedCoefficient y j.2 *
        truncatedCoefficient x j.1 := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := Finset.Nat.sum_antidiagonal_swap
      (f := fun j => truncatedCoefficient y j.1 * truncatedCoefficient x j.2)

@[simp] theorem truncated_coefficient_monomial (t : Fin n) (s : ℕ) :
    truncatedCoefficient (truncatedMonomial (K := K) t) s = if s = t.val then 1 else 0 := by
  by_cases hs : s < n
  · simp [truncatedCoefficient, hs, truncatedMonomial, Pi.single_apply, Fin.ext_iff]
  · have ht := t.isLt
    have hne : s ≠ t.val := by omega
    simp [truncatedCoefficient, hs, hne]

/-- A monomial translates coefficient indices and leaves zeros below its degree. -/
theorem truncated_mul_monomial_right (x : Fin n → K) (t j : Fin n) :
    truncatedMul x (truncatedMonomial t) j =
      if t.val ≤ j.val then truncatedCoefficient x (j.val - t.val) else 0 := by
  unfold truncatedMul Shields.convCoeff
  simp only [truncated_coefficient_monomial, mul_ite, mul_one, mul_zero]
  by_cases ht : t.val ≤ j.val
  · rw [ite_eq_left ht, Finset.sum_eq_single_of_mem t.val (Finset.mem_range.mpr (by omega))]
    · simp
    · intro s _ hs
      simp [hs]
  · rw [ite_eq_right ht]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    simp only [ite_eq_right (show s ≠ t.val by omega)]

private theorem mul_monomial_first_coeffs (x : Fin n → K) (t u k : Fin n)
    (hk : k.val = t.val + u.val) (hx : ∀ j : Fin n, j.val < u.val → x j = 0) :
    (∀ j : Fin n, j.val < k.val → truncatedMul x (truncatedMonomial t) j = 0) ∧
      truncatedMul x (truncatedMonomial t) k = x u := by
  constructor
  · intro j hj
    rw [truncated_mul_monomial_right]
    by_cases ht : t.val ≤ j.val
    · have hsub : j.val - t.val < u.val := by omega
      have hbound := hsub.trans u.isLt
      rw [ite_eq_left ht, truncatedCoefficient, dite_eq_left hbound]
      exact hx ⟨_, hbound⟩ hsub
    · rw [ite_eq_right ht]
  · rw [truncated_mul_monomial_right, ite_eq_left (by omega),
      show k.val - t.val = u.val by omega, truncated_coefficient_fin]

private theorem truncated_mul_at_first (x y : Fin n → K) (z k : Fin n) (hz : z.val = 0)
    (hy : ∀ j : Fin n, j.val < k.val → y j = 0) : truncatedMul x y k = x z * y k := by
  have hzero : truncatedCoefficient x 0 = x z := by
    simpa only [hz] using truncated_coefficient_fin x z
  unfold truncatedMul Shields.convCoeff
  rw [Finset.sum_eq_single_of_mem k.val (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self, hzero, truncated_coefficient_fin]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    have hjk : j < k.val := by omega
    have hjn := hjk.trans k.isLt
    rw [show truncatedCoefficient y j = y ⟨j, hjn⟩ from dite_eq_left hjn,
      hy ⟨j, hjn⟩ hjk, mul_zero]

private theorem linear_apply_coeff (R : (Fin n → K) →ₗ[K] (Fin n → K)) (x : Fin n → K)
    (q : Fin n) : R x q = ∑ j : Fin n, x j * R (truncatedMonomial j) q := by
  have hx : (∑ j : Fin n, x j • truncatedMonomial (K := K) j) = x := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · simp [truncatedMonomial]
    · intro j _ hj
      simp [truncatedMonomial, Ne.symm hj]
  calc
    R x q = R (∑ j : Fin n, x j • truncatedMonomial (K := K) j) q := by rw [hx]
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem linear_apply_at_first (R : (Fin n → K) →ₗ[K] (Fin n → K)) (x : Fin n → K)
    (q k : Fin n) (hR : ∀ j : Fin n, k.val < j.val → R (truncatedMonomial j) q = 0)
    (hx : ∀ j : Fin n, j.val < k.val → x j = 0) :
    R x q = x k * R (truncatedMonomial k) q := by
  rw [linear_apply_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  intro j _ hj
  have hj' : j.val ≠ k.val := fun h => hj (Fin.ext h)
  rcases lt_or_gt_of_ne hj' with hlt | hgt
  · rw [hx j hlt, zero_mul]
  · rw [hR j hgt, mul_zero]

/-- The unweighted operator defect appearing in `a24cap:summed-RB`. -/
def truncatedRBDefect (R : (Fin n → K) →ₗ[K] (Fin n → K)) (x y : Fin n → K) : Fin n → K :=
  truncatedMul (R x) (R y) - R (truncatedMul (R x) y + truncatedMul x (R y))

/-- For a shift bound `-d`, the coefficient at `q = k - d` is the negative of the
square of the degree-`q` entry of `R(z^k)`. Both nested products are read at the
intermediate index `k : Fin n`, so no intermediate coefficient is discarded. -/
theorem truncated_rb_defect_lowest (R : (Fin n → K) →ₗ[K] (Fin n → K)) (d q k : Fin n)
    (hk : k.val = d.val + q.val)
    (hR : ∀ j l : Fin n, l.val + d.val < j.val → R (truncatedMonomial j) l = 0) :
    truncatedRBDefect R (truncatedMonomial d) (truncatedMonomial k) q =
      -(R (truncatedMonomial k) q * R (truncatedMonomial k) q) := by
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt d.isLt⟩
  let x : Fin n → K := truncatedMonomial d
  let y : Fin n → K := truncatedMonomial k
  have hRy (j : Fin n) (hj : j.val < q.val) : R y j = 0 := hR k j (by omega)
  have houter : truncatedMul (R x) (R y) q = R x z * R y q :=
    truncated_mul_at_first _ _ z q rfl hRy
  have hmap (j : Fin n) (hj : k.val < j.val) : R (truncatedMonomial j) q = 0 :=
    hR j q (by omega)
  have hleft := mul_monomial_first_coeffs (R x) k z k (by simp [z]) (by simp [z])
  have hright := mul_monomial_first_coeffs (R y) d q k hk hRy
  have hleft' : R (truncatedMul (R x) y) q = R x z * R y q := by
    rw [linear_apply_at_first R _ q k hmap hleft.1, hleft.2]
  have hright' : R (truncatedMul x (R y)) q = R y q * R y q := by
    rw [truncated_mul_comm x (R y), linear_apply_at_first R _ q k hmap hright.1, hright.2]
  change (truncatedMul (R x) (R y) - R (truncatedMul (R x) y + truncatedMul x (R y))) q =
    -(R y q * R y q)
  simp only [map_add, Pi.sub_apply, Pi.add_apply, houter, hleft', hright', sub_add_eq_sub_sub,
    sub_self, zero_sub]

end Coefficients

section Obstruction

variable [Field K] [IsFormallyReal K] [Fintype ι]

/-- The positive weighted defect of `a24cap:summed-RB` as a coefficient vector. -/
def weightedTruncatedRB (R : ι → (Fin n → K) →ₗ[K] (Fin n → K)) (weight : ι → ℕ)
    (x y : Fin n → K) : Fin n → K :=
  ∑ i, (weight i : K) • truncatedRBDefect (R i) x y

/-- Testing the positive weighted identity on retained monomials suffices to rule out
any nonpositive shift in any summand (`a24cap:positive-RB`). -/
theorem positive_rb_strictly_raises_of_monomials
    (R : ι → (Fin n → K) →ₗ[K] (Fin n → K)) (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i)
    (hRB : ∀ d k : Fin n, weightedTruncatedRB R weight (truncatedMonomial d)
      (truncatedMonomial k) = 0) :
    ∀ i (q k : Fin n), q.val ≤ k.val → R i (truncatedMonomial k) q = 0 := by
  classical
  intro i q k hqk
  by_contra hne
  let P (d : ℕ) :=
    ∃ (j : ι) (a b : Fin n), b.val = a.val + d ∧ R j (truncatedMonomial b) a ≠ 0
  have hk := k.isLt
  have hP : P (k.val - q.val) := ⟨i, q, k, by omega, hne⟩
  let e := Nat.findGreatest P n
  have hmax : P e := Nat.findGreatest_spec (P := P) (by omega) hP
  obtain ⟨j, a, b, hab, hj⟩ := hmax
  have hb := b.isLt
  let d : Fin n := ⟨e, by omega⟩
  have hbound (u : ι) (v w : Fin n) (hvw : w.val + d.val < v.val) :
      R u (truncatedMonomial v) w = 0 := by
    by_contra huw
    have hv := v.isLt
    have hPw : P (v.val - w.val) := ⟨u, w, v, by omega, huw⟩
    have hle : v.val - w.val ≤ e := Nat.le_findGreatest (P := P) (by omega) hPw
    change w.val + e < v.val at hvw
    omega
  have hbd : b.val = d.val + a.val := by simpa only [d, add_comm] using hab
  have hcoeff (u : ι) := truncated_rb_defect_lowest (R u) d a b hbd (hbound u)
  have h := congrFun (hRB d b) a
  have hs : ∑ u, (weight u : K) *
      (R u (truncatedMonomial b) a * R u (truncatedMonomial b) a) = 0 := by
    simpa only [weightedTruncatedRB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hcoeff, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using h
  exact hj (eq_zero_of_weighted_squares weight hpos (fun u => R u (truncatedMonomial b) a) hs j)

/-- A positive weighted sum of the defects in `a24cap:summed-RB` can vanish only
if every operator is strictly lower triangular (`a24cap:positive-RB`). -/
theorem positive_rb_strictly_raises
    (R : ι → (Fin n → K) →ₗ[K] (Fin n → K)) (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i)
    (hRB : ∀ x y, weightedTruncatedRB R weight x y = 0) :
    ∀ i (q k : Fin n), q.val ≤ k.val → R i (truncatedMonomial k) q = 0 :=
  positive_rb_strictly_raises_of_monomials R weight hpos fun _ _ => hRB _ _

end Obstruction

/-- The weighted obstruction applies to the actual coframe coefficient field
without an additional formal-reality assumption (`a24cap:positive-RB`). -/
theorem coh_positive_rb_strictly_raises_of_monomials [Fintype ι]
    (R : ι → (Fin n → CohField) →ₗ[CohField] (Fin n → CohField))
    (weight : ι → ℕ) (hpos : ∀ i, 0 < weight i)
    (hRB : ∀ d k : Fin n, weightedTruncatedRB R weight (truncatedMonomial d)
      (truncatedMonomial k) = 0) :
    ∀ i (q k : Fin n), q.val ≤ k.val → R i (truncatedMonomial k) q = 0 := by
  let : IsFormallyReal CohField := coh_field_isFormallyReal
  exact positive_rb_strictly_raises_of_monomials R weight hpos hRB

end SkewRestorationBash
