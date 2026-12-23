-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/Weight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/Weight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/Weight.lean (dependency closure of the cell admission)
import SkewGluing.CellSchur

/-!
# Weights in `Λ` and divisibility

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

`Λ = ℚ[h_1, h_2, …]` is graded by `h_k ↦ k`.  A Jacobi-Trudi determinant `det (h_{a_i - b_j})` is
homogeneous of weight `∑ a - ∑ b`.  A nonzero homogeneous element of smaller weight is not divisible
by a nonzero homogeneous element of larger weight; this is proved by the substitution
`h_k ↦ t^k h_k`, which turns a homogeneous element of weight `d` into `t^d` times itself, so that the
degree in `t` adds under multiplication.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing MvPolynomial

/-- A Jacobi-Trudi determinant is weighted homogeneous of weight `∑ a - ∑ b`. -/
theorem isWeightedHomogeneous_det_hh {m : ℕ} (a b : Fin m → ℤ) (w : ℕ)
    (hw : (w : ℤ) = ∑ i, a i - ∑ i, b i) :
    IsWeightedHomogeneous degWeight (Matrix.of fun i j : Fin m => hh (a i - b j)).det w := by
  rw [Matrix.det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have h1 : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Lambda)).IsWeightedHomogeneous degWeight 0 := by
    rw [show ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Lambda)) =
      C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) by simp]
    exact isWeightedHomogeneous_C degWeight _
  have h2 : (∏ i : Fin m, (Matrix.of fun i j : Fin m => hh (a i - b j)) (σ i) i
      ).IsWeightedHomogeneous degWeight w := by
    by_cases hneg : ∃ i, a (σ i) - b i < 0
    · obtain ⟨i, hi⟩ := hneg
      have : ∏ i : Fin m, (Matrix.of fun i j : Fin m => hh (a i - b j)) (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hh_of_neg hi])
      rw [this]
      exact isWeightedHomogeneous_zero ℚ degWeight _
    · push Not at hneg
      have := IsWeightedHomogeneous.prod Finset.univ
        (fun i : Fin m => (Matrix.of fun i j : Fin m => hh (a i - b j)) (σ i) i)
        (fun i => (a (σ i) - b i).toNat)
        (fun i _ => isWeightedHomogeneous_hh (hneg i))
      convert this using 1
      have hsum : ∑ i, ((a (σ i) - b i).toNat : ℤ) = w := by
        rw [Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hneg i),
          Finset.sum_sub_distrib, Equiv.sum_comp σ a]
        omega
      exact_mod_cast hsum.symm
  simpa using h1.mul h2

/-- The substitution `h_k ↦ t^k h_k`. -/
noncomputable def scaleHom : Lambda →ₐ[ℚ] Polynomial Lambda :=
  aeval fun k : ℕ+ => Polynomial.C (X k) * Polynomial.X ^ (k : ℕ)

theorem scaleHom_homogeneous {f : Lambda} {d : ℕ} (hf : IsWeightedHomogeneous degWeight f d) :
    scaleHom f = Polynomial.X ^ d * Polynomial.C f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : (∑ i ∈ m.support, m i * (i : ℕ)) = d := by
    have := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at this
    simpa [degWeight, smul_eq_mul] using this
  rw [scaleHom, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, map_mul, map_prod,
    map_pow, Finset.prod_pow_eq_pow_sum]
  rw [← hmd]
  have hcomm : ∑ x ∈ m.support, (x : ℕ) * m x = ∑ x ∈ m.support, m x * (x : ℕ) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  have e1 : algebraMap ℚ (Polynomial Lambda) (f.coeff m) =
      Polynomial.C (C (f.coeff m)) := rfl
  rw [e1]
  ring

/-- A homogeneous element of smaller weight is not divisible by a nonzero homogeneous element of
larger weight. -/
theorem not_dvd_of_weight_lt {s k : Lambda} {ds dk : ℕ}
    (hs : IsWeightedHomogeneous degWeight s ds) (hk : IsWeightedHomogeneous degWeight k dk)
    (hk0 : k ≠ 0) (hlt : dk < ds) : ¬ s ∣ k := by
  rintro ⟨q, hq⟩
  have h1 := scaleHom_homogeneous hk
  have h2 := scaleHom_homogeneous hs
  have h3 : scaleHom k = scaleHom s * scaleHom q := by rw [hq, map_mul]
  rw [h1, h2] at h3
  have hne : (Polynomial.C k : Polynomial Lambda) ≠ 0 := by simpa using hk0
  have hL : (Polynomial.X ^ dk * Polynomial.C k : Polynomial Lambda).natDegree = dk := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne]
    simp
  have hs0 : s ≠ 0 := by rintro rfl; simp at hq; exact hk0 hq
  have hR : (Polynomial.X ^ ds * Polynomial.C s * scaleHom q : Polynomial Lambda).natDegree ≥ ds := by
    have hq0 : scaleHom q ≠ 0 := by
      intro h; rw [h, mul_zero] at h3
      rw [← hL] at hlt
      exact hne (by simpa using h3)
    have hsne : (Polynomial.X ^ ds * Polynomial.C s : Polynomial Lambda) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by simpa using hs0)
    rw [Polynomial.natDegree_mul hsne hq0,
      Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (by simpa using hs0)]
    simp
  rw [← h3, hL] at hR
  omega

end SkewRibbonRecognition.Endpoints
