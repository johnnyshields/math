/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RegularDivisibility
import SkewRestorationBash.Exit.WeightedQuotient

/-!
# Weights of the proper Jacobi–Trudi determinant and its adjugate

With the weight `h_j ↦ j`, the entry `h_{a_i - b_j}` of the matrix `M_{ij} = hh (a_i - b_j)` is
weighted homogeneous of weight `a_i - b_j` (zero when negative).  So `det M` is weighted
homogeneous of weight `∑ a - ∑ b`, and the adjugate entry `(u, v)` of weight
`∑ a - ∑ b - (a_v - b_u)`.  An inverse entry `adj / det` therefore has weight `-(a_v - b_u)`.

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

open SkewGluing

/-- The weight of the raw `h_j` is `j`. -/
def rawWeight : ℕ+ → ℕ := fun j => (j : ℕ)

/-- `hh m` is weighted homogeneous of weight `m` when `m ≥ 0`. -/
theorem hh_weighted {m : ℤ} (hm : 0 ≤ m) : IsWeightedHomogeneous rawWeight (hh m) m.toNat := by
  rcases hm.eq_or_lt with h | h
  · subst h
    rw [hh_zero]
    exact isWeightedHomogeneous_one ℚ rawWeight
  · have hpos : 0 < m.toNat := by omega
    let k : ℕ+ := ⟨m.toNat, hpos⟩
    have hc : (k : ℤ) = m := by
      simp [k, Int.toNat_of_nonneg hm]
    have hhk : hh m = (X k : MvPolynomial ℕ+ ℚ) := by
      rw [← hc]; exact hh_pnat k
    rw [hhk]
    exact isWeightedHomogeneous_X ℚ rawWeight k

/-- A product of entries `hh (m_i)` is weighted homogeneous of the weight `∑ m_i`. -/
theorem prod_hh_weighted {ι : Type*} (s : Finset ι) (m : ι → ℤ) (d : ℕ)
    (hd : (d : ℤ) = ∑ i ∈ s, m i) :
    IsWeightedHomogeneous rawWeight (∏ i ∈ s, hh (m i)) d := by
  classical
  by_cases hneg : ∃ i ∈ s, m i < 0
  · obtain ⟨i, hi, hmi⟩ := hneg
    rw [Finset.prod_eq_zero hi (hh_of_neg hmi)]
    exact isWeightedHomogeneous_zero _ _ _
  · push Not at hneg
    have := IsWeightedHomogeneous.prod s (fun i => hh (m i)) (fun i => (m i).toNat)
      (fun i hi => hh_weighted (hneg i hi))
    have h2 : ((∑ i ∈ s, (m i).toNat : ℕ) : ℤ) = ∑ i ∈ s, m i := by
      push_cast
      exact Finset.sum_congr rfl fun i hi => Int.toNat_of_nonneg (hneg i hi)
    have hdd : d = ∑ i ∈ s, (m i).toNat := by exact_mod_cast hd.trans h2.symm
    rw [hdd]
    exact this

/-- **The determinant of the proper matrix is weighted homogeneous.** -/
theorem det_hh_weighted {r : ℕ} (a b : Fin r → ℤ) (d : ℕ)
    (hd : (d : ℤ) = ∑ i, a i - ∑ i, b i) :
    IsWeightedHomogeneous rawWeight (Matrix.of fun i j : Fin r => hh (a i - b j)).det d := by
  classical
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp := prod_hh_weighted Finset.univ (fun k => a (σ k) - b k) d (by
    rw [hd, Finset.sum_sub_distrib, Equiv.sum_comp σ a])
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs] using hp.neg

/-- **An adjugate entry of the proper matrix is weighted homogeneous.** -/
theorem adjugate_hh_weighted {r : ℕ} (a b : Fin r → ℤ) (u v : Fin r) (d : ℕ)
    (hd : (d : ℤ) = ∑ i, a i - ∑ i, b i - (a v - b u)) :
    IsWeightedHomogeneous rawWeight
      ((Matrix.of fun i j : Fin r => hh (a i - b j)).adjugate u v) d := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  by_cases hσ : σ u = v
  · -- the replaced row contributes `1`
    have hprod : ∏ k, ((Matrix.of fun i j : Fin r => hh (a i - b j)).updateRow v
        (Pi.single u 1)) (σ k) k = ∏ k ∈ Finset.univ.erase u, hh (a (σ k) - b k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have h1 : ((Matrix.of fun i j : Fin r => hh (a i - b j)).updateRow v
          (Pi.single u 1)) (σ u) u = 1 := by
        rw [hσ]; simp
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k ≠ u := Finset.ne_of_mem_erase hk
      have : σ k ≠ v := fun h => hk' (σ.injective (h.trans hσ.symm))
      simp [Matrix.updateRow_ne this]
    have hp := prod_hh_weighted (Finset.univ.erase u) (fun k => a (σ k) - b k) d (by
      rw [hd, Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ u),
        Finset.sum_erase_eq_sub (Finset.mem_univ u), Equiv.sum_comp σ a, hσ]
      ring)
    rw [hprod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using hp
    · simpa [hs] using hp.neg
  · obtain ⟨k, hk⟩ := σ.surjective v
    have hku : k ≠ u := fun h => hσ (h ▸ hk)
    have hz : ∏ k, ((Matrix.of fun i j : Fin r => hh (a i - b j)).updateRow v
        (Pi.single u 1)) (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [hk]
      simp [hku]
    rw [hz, smul_zero]
    exact isWeightedHomogeneous_zero _ _ _

/-- **An adjugate entry of negative weight vanishes.** -/
theorem adjugate_hh_zero {r : ℕ} (a b : Fin r → ℤ) (u v : Fin r)
    (hneg : ∑ i, a i - ∑ i, b i - (a v - b u) < 0) :
    ((Matrix.of fun i j : Fin r => hh (a i - b j)).adjugate u v) = 0 := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hσ : σ u = v
  · have hprod : ∏ k, ((Matrix.of fun i j : Fin r => hh (a i - b j)).updateRow v
        (Pi.single u 1)) (σ k) k = ∏ k ∈ Finset.univ.erase u, hh (a (σ k) - b k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have h1 : ((Matrix.of fun i j : Fin r => hh (a i - b j)).updateRow v
          (Pi.single u 1)) (σ u) u = 1 := by
        rw [hσ]; simp
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k ≠ u := Finset.ne_of_mem_erase hk
      have : σ k ≠ v := fun h => hk' (σ.injective (h.trans hσ.symm))
      simp [Matrix.updateRow_ne this]
    have hsum : ∑ k ∈ Finset.univ.erase u, (a (σ k) - b k) < 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ u),
        Finset.sum_erase_eq_sub (Finset.mem_univ u), Equiv.sum_comp σ a, hσ]
      linarith
    obtain ⟨k, hk, hlt⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.erase u)
      (f := fun k => a (σ k) - b k) (g := fun _ => (0 : ℤ)) (by simpa using hsum)
    rw [hprod, Finset.prod_eq_zero hk (hh_of_neg hlt), smul_zero]
  · obtain ⟨k, hk⟩ := σ.surjective v
    have hku : k ≠ u := fun h => hσ (h ▸ hk)
    have hz : ∏ k, ((Matrix.of fun i j : Fin r => hh (a i - b j)).updateRow v
        (Pi.single u 1)) (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [hk]
      simp [hku]
    rw [hz, smul_zero]

/-- **A determinant of negative weight vanishes.** -/
theorem det_hh_zero {r : ℕ} (a b : Fin r → ℤ) (hneg : ∑ i, a i - ∑ i, b i < 0) :
    (Matrix.of fun i j : Fin r => hh (a i - b j)).det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hsum : ∑ k, (a (σ k) - b k) < 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ a]; exact hneg
  obtain ⟨k, -, hlt⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun k => a (σ k) - b k) (g := fun _ => (0 : ℤ)) (by simpa using hsum)
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simpa using hh_of_neg hlt), smul_zero]

end SkewRestorationBash
