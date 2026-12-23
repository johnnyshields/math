/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleSpliceGradient
import SkewRestorationBash.Exit.SingleGamma

/-!
# Coframe coefficients involve only the raws of their lists

A coefficient of the forward or reflected coframe is a rational function whose numerator and
denominator involve only the raws occurring in the entries of the proper matrix, the source column
and the terminal row.  This is what places the high derivatives of a response difference below the
raw in which the selected prime is positive.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response MvPolynomial

/-- `x` is a quotient of two polynomials in the raws of `S`. -/
def InVars (S : Finset ℕ+) (x : LamK) : Prop :=
  ∃ a b : Lambda, a.vars ⊆ S ∧ b.vars ⊆ S ∧ b ≠ 0 ∧ x = iota a / iota b

theorem iota_ne_zero {b : Lambda} (hb : b ≠ 0) : iota b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hb

theorem InVars.poly {S : Finset ℕ+} {a : Lambda} (h : a.vars ⊆ S) : InVars S (iota a) :=
  ⟨a, 1, h, by simp, one_ne_zero, by simp⟩

theorem InVars.mul {S : Finset ℕ+} {x y : LamK} (hx : InVars S x) (hy : InVars S y) :
    InVars S (x * y) := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', rfl⟩ := hy
  refine ⟨a * a', b * b', (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha ha'),
    (MvPolynomial.vars_mul _ _).trans (Finset.union_subset hb hb'), mul_ne_zero hb0 hb0', ?_⟩
  simp only [map_mul]
  rw [div_mul_div_comm]

theorem InVars.add {S : Finset ℕ+} {x y : LamK} (hx : InVars S x) (hy : InVars S y) :
    InVars S (x + y) := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', rfl⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, (MvPolynomial.vars_mul _ _).trans
    (Finset.union_subset hb hb'), mul_ne_zero hb0 hb0', ?_⟩
  · refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
    · exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha hb')
    · exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha' hb)
  · have h1 := iota_ne_zero hb0
    have h2 := iota_ne_zero hb0'
    simp only [map_add, map_mul]
    field_simp

theorem InVars.neg {S : Finset ℕ+} {x : LamK} (hx : InVars S x) : InVars S (-x) := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  refine ⟨-a, b, by simpa using ha, hb, hb0, ?_⟩
  simp [neg_div]

theorem InVars.sub {S : Finset ℕ+} {x y : LamK} (hx : InVars S x) (hy : InVars S y) :
    InVars S (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem InVars.zero (S : Finset ℕ+) : InVars S 0 := by
  simpa using InVars.poly (S := S) (a := 0) (by simp)

theorem InVars.one (S : Finset ℕ+) : InVars S 1 := by
  simpa using InVars.poly (S := S) (a := 1) (by simp)

theorem InVars.sum {ι : Type*} (s : Finset ι) {S : Finset ℕ+} {f : ι → LamK}
    (h : ∀ i ∈ s, InVars S (f i)) : InVars S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InVars.zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem vars_adjugate_subset {n : ℕ} (A : Matrix (Fin n) (Fin n) Lambda) (S : Finset ℕ+)
    (hA : ∀ i j, (A i j).vars ⊆ S) (i j : Fin n) : (A.adjugate i j).vars ⊆ S := by
  classical
  rw [Matrix.adjugate_apply]
  refine Gamma.vars_det_subset _ S (fun a b => ?_)
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.updateRow_ne h]; exact hA a b

theorem srcU_inVars {n : ℕ} (I C : Fin n → ℤ) (S : Finset ℕ+) (hκ : (jtMatrix I C).det ≠ 0)
    (hM : ∀ i j, (hh (I i - C j)).vars ⊆ S) (hb : ∀ i, (hh (I i)).vars ⊆ S) (i : Fin n) :
    InVars S (srcU I C i) := by
  classical
  have hdet : (srcMat I C).det = iota (jtMatrix I C).det := by
    unfold srcMat
    change (iota.mapMatrix (jtMatrix I C)).det = _
    rw [← RingHom.map_det]
  have hadj : (srcMat I C).adjugate = (jtMatrix I C).adjugate.map iota := by
    unfold srcMat
    change (iota.mapMatrix (jtMatrix I C)).adjugate = iota.mapMatrix _
    rw [← RingHom.map_adjugate]
  have hd0 := iota_ne_zero hκ
  have hu : srcU I C i = (∑ j, iota ((jtMatrix I C).adjugate i j * hh (I j))) / iota (jtMatrix I C).det := by
    unfold srcU
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, hdet, hadj]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, srcB, map_sum, map_mul, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [hu]
  refine ⟨∑ j, (jtMatrix I C).adjugate i j * hh (I j), (jtMatrix I C).det, ?_,
    Gamma.vars_det_subset _ S (fun a b => hM a b), hκ, by simp [map_sum]⟩
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ => ?_)
  exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
    (vars_adjugate_subset _ S (fun a b => hM a b) i j) (hb j))

theorem srcV_inVars {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (S : Finset ℕ+)
    (hκ : (jtMatrix I C).det ≠ 0)
    (hM : ∀ i j, (hh (I i - C j)).vars ⊆ S) (hw : ∀ j, (hh (N - C j)).vars ⊆ S) (i : Fin n) :
    InVars S (srcV I C N i) := by
  classical
  have hdet : (srcMat I C).det = iota (jtMatrix I C).det := by
    unfold srcMat
    change (iota.mapMatrix (jtMatrix I C)).det = _
    rw [← RingHom.map_det]
  have hadj : (srcMat I C).adjugate = (jtMatrix I C).adjugate.map iota := by
    unfold srcMat
    change (iota.mapMatrix (jtMatrix I C)).adjugate = iota.mapMatrix _
    rw [← RingHom.map_adjugate]
  have hd0 := iota_ne_zero hκ
  have hv : srcV I C N i = (∑ j, iota (hh (N - C j) * (jtMatrix I C).adjugate j i)) /
      iota (jtMatrix I C).det := by
    unfold srcV
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.vecMul_smul, Pi.smul_apply, hdet, hadj]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, srcW, map_sum, map_mul, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [hv]
  refine ⟨∑ j, hh (N - C j) * (jtMatrix I C).adjugate j i, (jtMatrix I C).det, ?_,
    Gamma.vars_det_subset _ S (fun a b => hM a b), hκ, by simp [map_sum]⟩
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ => ?_)
  exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (hw j)
    (vars_adjugate_subset _ S (fun a b => hM a b) j i))

theorem srcR_coeff_inVars {n : ℕ} (I C : Fin n → ℤ) (S : Finset ℕ+) (hκ : (jtMatrix I C).det ≠ 0)
    (hM : ∀ i j, (hh (I i - C j)).vars ⊆ S) (hb : ∀ i, (hh (I i)).vars ⊆ S) (k : ℕ) :
    InVars S ((srcR I C).coeff k) := by
  classical
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  refine InVars.sub ?_ (InVars.sum _ fun j _ => ?_)
  · rw [Polynomial.coeff_one]; split_ifs
    · exact InVars.one S
    · exact InVars.zero S
  · rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact srcU_inVars I C S hκ hM hb j
    · exact InVars.zero S

theorem srcL_coeff_inVars {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (S : Finset ℕ+)
    (hκ : (jtMatrix I C).det ≠ 0)
    (hM : ∀ i j, (hh (I i - C j)).vars ⊆ S) (hw : ∀ j, (hh (N - C j)).vars ⊆ S) (k : ℕ) :
    InVars S ((srcL I C N).coeff k) := by
  classical
  unfold srcL
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  refine InVars.sub ?_ (InVars.sum _ fun j _ => ?_)
  · rw [Polynomial.coeff_one]; split_ifs
    · exact InVars.one S
    · exact InVars.zero S
  · rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact srcV_inVars I C N S hκ hM hw j
    · exact InVars.zero S

theorem coeff_mul_inVars {S : Finset ℕ+} (A C : Polynomial LamK)
    (hA : ∀ k, InVars S (A.coeff k)) (hC : ∀ k, InVars S (C.coeff k)) (t : ℕ) :
    InVars S ((A * C).coeff t) := by
  rw [Polynomial.coeff_mul]
  exact InVars.sum _ fun p _ => (hA p.1).mul (hC p.2)

end Hprod




end SkewRestorationBash
