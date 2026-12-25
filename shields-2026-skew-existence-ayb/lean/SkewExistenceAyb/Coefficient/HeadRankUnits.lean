/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.HeadRank

/-!
# Ranks on the deficient ends with the factors `-M_{1/u}` and `M_{1/v}`

`lem:head-rank` of `shields-2026-skew-existence-ayb.tex` with the paper's multipliers: the heat
matrix is multiplication by a series `h`, the common left factor is `-M_{1/u}` and the common
right factor is `M_{1/v}`, where `u` is the homogeneous input of the initial mask, continued
through the appended interval, and `v` is the unit of the turned terminal mask.
-/

namespace SkewExistenceAyb.Coefficient

open Finset Matrix PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- Multiplication by the series `f` on the indices below `n`. -/
noncomputable def mulMat (n : ℕ) (f : K⟦X⟧) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j ≤ i then coeff ((i : ℕ) - j) f else 0

theorem mulMat_upper (f : K⟦X⟧) (i j : Fin n) (h : i < j) : mulMat n f i j = 0 := by
  rw [mulMat, of_apply, ite_eq_right (not_le.mpr h)]

theorem mulMat_diag (f : K⟦X⟧) (i : Fin n) : mulMat n f i i = constantCoeff f := by
  rw [mulMat, of_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]

/-- Multiplication of a list by a series is the coefficient list of the product. -/
theorem mulMat_mulVec (f g : K⟦X⟧) (i : Fin n) :
    (mulMat n f *ᵥ fun j : Fin n => coeff j g) i = coeff i (f * g) := by
  change ∑ j : Fin n, (if j ≤ i then coeff ((i : ℕ) - j) f else 0) * coeff j g = _
  rw [mul_comm f g, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Fin.le_def, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then coeff ((i : ℕ) - j) f * coeff j g
    else 0) n, ← sum_filter]
  refine sum_congr ?_ fun j _ => mul_comm _ _
  ext j
  have := i.isLt
  simp only [mem_filter, mem_range]
  omega

/-- The reversal on `[0, c]` of the coefficients of `v`. -/
noncomputable def revList (n : ℕ) (c : Fin n) (v : K⟦X⟧) : Fin n → K :=
  fun x => if x ≤ c then coeff ((c : ℕ) - x) v else 0

/-- The reversed list against multiplication by `f` reads the product from the far end. -/
theorem revList_vecMul (c : Fin n) (v f : K⟦X⟧) (y : Fin n) :
    (revList n c v ᵥ* mulMat n f) y = if y ≤ c then coeff ((c : ℕ) - y) (v * f) else 0 := by
  change ∑ x : Fin n, revList n c v x * mulMat n f x y = _
  split_ifs with hy
  swap
  · refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ≤ c
    · rw [mulMat_upper f x y (lt_of_le_of_lt hx (not_le.mp hy)), mul_zero]
    · rw [revList, ite_eq_right hx, zero_mul]
  have hyc : (y : ℕ) ≤ c := hy
  rw [mul_comm v f, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : ∀ x : Fin n, revList n c v x * mulMat n f x y =
      if (y : ℕ) ≤ x ∧ (x : ℕ) ≤ c then
        coeff ((x : ℕ) - y) f * coeff ((c : ℕ) - x) v else 0 := by
    intro x
    simp only [revList, mulMat, of_apply, Fin.le_def]
    by_cases h1 : (x : ℕ) ≤ c <;> by_cases h2 : (y : ℕ) ≤ x <;> simp [h1, h2, mul_comm]
  rw [sum_congr rfl fun x _ => e x,
    Fin.sum_univ_eq_sum_range (fun x => if (y : ℕ) ≤ x ∧ x ≤ (c : ℕ) then
      coeff (x - y) f * coeff ((c : ℕ) - x) v else 0) n, ← sum_filter]
  have s : (range n).filter (fun x => (y : ℕ) ≤ x ∧ x ≤ (c : ℕ))
      = Ico (y : ℕ) ((c : ℕ) + 1) := by
    ext x
    have := c.isLt
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [s, sum_Ico_eq_sum_range, show (c : ℕ) + 1 - y = (c : ℕ) - y + 1 by omega]
  refine sum_congr rfl fun k _ => ?_
  congr 2
  · congr 1; omega
  · rw [Nat.sub_add_eq]

/-- **`lem:head-rank` with the factors `-M_{1/u}` and `M_{1/v}`.**  The rank of the difference of
the two inverse squares, on the retained rows and columns, equals `G`, and so does the minimum
rank of a completion of its visible entries.

The initial data are used only when row zero is deleted (`H` nonempty): `u` has a unit head, is
supported on `S_A` and annihilated by the tests `P_A`.  The terminal data are used only when
column `c` is deleted (`Z = {c}`): `v` has a unit head, `c - x ∈ P_B` on its support through `c`,
and it is annihilated by the turned tests `c - s`, `s ∈ S_B`.  Otherwise `u` or `v` is any
unit. -/
theorem head_rank_units (h u v : K⟦X⟧) (hu0 : constantCoeff u = 1) (hv0 : constantCoeff v = 1)
    {LA LB : Matrix (Fin n) (Fin n) K} {SA PA SB PB H Z : Finset (Fin n)} {c : Fin n}
    (squareA : IsPaddedInverse (mulMat n h) (SA \ H) PA LA)
    (squareB : IsPaddedInverse (mulMat n h) SB (PB \ Z) LB)
    (head : ∀ z ∈ H, (z : ℕ) = 0 ∧ z ∈ SA) (balA : SA.card = PA.card + H.card)
    (term : ∀ z ∈ Z, z = c ∧ c ∈ PB)
    (balB : Z = {c} → (SB.filter (· ≤ c)).card = ((PB \ Z).filter (· ≤ c)).card)
    (input : H.Nonempty → (∀ x : Fin n, x ∉ SA → coeff x u = 0) ∧
      ∀ p ∈ PA, coeff p (h * u) = 0)
    (unit : Z = {c} → (∀ x : Fin n, x ≤ c → coeff ((c : ℕ) - x) v ≠ 0 → x ∈ PB) ∧
      ∀ s ∈ SB, s ≤ c → coeff ((c : ℕ) - s) (h * v) = 0) :
    let D := -mulMat n u⁻¹
    let E := mulMat n v⁻¹
    rectRank (D * LB * E - D * LA * E) Hᶜ Zᶜ = (SB \ SA).card + (PA \ PB).card ∧
      ∀ W : Matrix (Fin n) (Fin n) K,
        (∀ i j, i ≤ j → i ∉ H → j ∉ Z → W i j = (D * LB * E - D * LA * E) i j) →
        (SB \ SA).card + (PA \ PB).card ≤ rectRank W Hᶜ Zᶜ := by
  intro D E
  have hu1 : constantCoeff u ≠ 0 := by rw [hu0]; exact one_ne_zero
  have hv1 : constantCoeff v ≠ 0 := by rw [hv0]; exact one_ne_zero
  have data : HeadRankData (mulMat n h) D E LA LB SA PA SB PB H Z c := by
    refine ⟨mulMat_upper h, fun i j hij => ?_, fun i => ?_, mulMat_upper _, fun i => ?_,
      squareA, squareB, head, balA, term, balB, fun hH => ?_, fun hZ => ?_⟩
    · simp only [D, Matrix.neg_apply, mulMat_upper _ i j hij, neg_zero]
    · simp only [D, Matrix.neg_apply, mulMat_diag, constantCoeff_inv, ne_eq, neg_eq_zero,
        inv_eq_zero]
      exact hu1
    · simp only [E, mulMat_diag, constantCoeff_inv, ne_eq, inv_eq_zero]
      exact hv1
    · obtain ⟨supp, test⟩ := input hH
      refine ⟨fun x => coeff x u, supp, fun p hp => ?_, fun z hz => ?_, fun x hx => ?_⟩
      · rw [mulMat_mulVec]; exact test p hp
      · change coeff (z : ℕ) u ≠ 0
        rw [(head z hz).1, coeff_zero_eq_constantCoeff_apply]; exact hu1
      · have x0 : (x : ℕ) ≠ 0 := by
          intro hx0
          obtain ⟨z, hz⟩ := hH
          exact hx (by rwa [show x = z from Fin.ext (hx0.trans (head z hz).1.symm)])
        simp only [D, neg_mulVec, Pi.neg_apply, mulMat_mulVec, PowerSeries.inv_mul_cancel u hu1,
          coeff_one, ite_eq_right x0, neg_zero]
    · obtain ⟨supp, test⟩ := unit hZ
      refine ⟨revList n c v, fun x hx => ?_, ?_, fun s hs => ?_, fun y hy => ?_⟩
      · unfold revList
        split_ifs with hxc
        · by_contra hne
          exact hx (supp x hxc hne)
        · rfl
      · rw [revList, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
        exact hv1
      · rw [revList_vecMul]
        split_ifs with hsc
        · rw [mul_comm]; exact test s hs hsc
        · rfl
      · simp only [E, revList_vecMul, PowerSeries.mul_inv_cancel v hv1, coeff_one]
        split_ifs with h1 h2
        · have h1' : (y : ℕ) ≤ c := h1
          exact absurd (Fin.ext (by omega)) hy
        · rfl
        · rfl
  exact data.head_rank

end SkewExistenceAyb.Coefficient
