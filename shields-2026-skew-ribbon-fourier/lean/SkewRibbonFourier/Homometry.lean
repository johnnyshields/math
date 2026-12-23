/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.MarkedSeries

/-!
# Path polynomials and vertical displacements

Formalizes `shields-2026-skew-ribbon-fourier.tex`, Marked gaps and Fourier separation
(`sec:marked-gaps`, `eq:homometry`).  Specializing the marked product at `h j = X - 1`
gives the low coefficients of the path product after two prefix sums.  Reflection identifies them
as generating polynomials for the complements of the rises, which determine the high coefficients.
Sorry-free.
-/

namespace SkewRibbonFourier

open Finset Polynomial SkewRibbonCoarsenings Grid

noncomputable section

variable {N : ℕ} {F H : Finset ℕ}

/-- The height after `i` steps of the path with north steps at the cuts in `F`. -/
def pathHeight (F : Finset ℕ) (i : ℕ) : ℕ := #{j ∈ F | j ≤ i}

/-- The path polynomial `Φ` of `eq:homometry`, in the step variable with coefficients in `ℤ[X]`. -/
def pathPoly (N : ℕ) (F : Finset ℕ) : Polynomial ℤ[X] :=
  ∑ i ∈ range N, monomial i (X ^ pathHeight F i)

/-- The multiset of rises across all intervals of `s` steps, including multiplicities. -/
def displacements (N : ℕ) (F : Finset ℕ) (s : ℕ) : Multiset ℕ :=
  (range (N - s)).val.map fun j => pathHeight F (j + s) - pathHeight F j

private lemma height_mono (F : Finset ℕ) : Monotone (pathHeight F) := by
  intro i j hij
  exact card_le_card fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hij⟩

private lemma height_rev (hF : IsCutSet N F) {i : ℕ} (hi : i < N) :
    pathHeight (revCuts N F) (N - 1 - i) + pathHeight F i = F.card := by
  unfold pathHeight revCuts
  rw [filter_image, card_image_of_injOn, add_comm]
  · have he : {j ∈ F | N - j ≤ N - 1 - i} = {j ∈ F | ¬ j ≤ i} := by
      apply filter_congr
      intro j _
      omega
    rw [he, card_filter_add_card_filter_not]
  · intro x hx y hy hxy
    have := mem_Ioo.mp (hF (mem_filter.mp hx).1)
    have := mem_Ioo.mp (hF (mem_filter.mp hy).1)
    dsimp at hxy
    omega

/-- Cumulative summation divides the specialized boundary series by `1 - z`. -/
private lemma prefix_sum (hF : IsCutSet N F) (i : ℕ) :
    ∑ j ∈ range (i + 1), bdry (fun _ => X - 1 : ℕ → ℤ[X]) F j = X ^ pathHeight F i := by
  induction i with
  | zero =>
    have h0 : 0 ∉ F := fun h => (mem_Ioo.mp (hF h)).1.false
    have he : {j ∈ F | j ≤ 0} = ∅ := by
      ext j
      simp only [mem_filter, Nat.le_zero, notMem_empty, iff_false]
      rintro ⟨hj, rfl⟩
      exact h0 hj
    rw [pathHeight, he]
    simp [bdry_zero]
  | succ i ih =>
    rw [sum_range_succ, ih]
    by_cases hi : i + 1 ∈ F
    · have h : {j ∈ F | j ≤ i + 1} = insert (i + 1) {j ∈ F | j ≤ i} := by
        ext j
        simp only [mem_filter, mem_insert]
        by_cases hj : j = i + 1
        · simp [hj, hi]
        · simp only [hj, false_or, show j ≤ i + 1 ↔ j ≤ i by omega]
      have hs : pathHeight F (i + 1) = pathHeight F i + 1 := by
        unfold pathHeight
        rw [h, card_insert_of_notMem (by simp)]
      rw [hs, pow_succ, bdry_of_mem _ (by omega) hi, sum_Ioc_zero_eq_range]
      simp only [Nat.add_sub_add_right, ← mul_sum]
      rw [show (∑ j ∈ range (i + 1), bdry (fun _ => X - 1 : ℕ → ℤ[X]) F (i - j)) =
        X ^ pathHeight F i by simpa using (sum_range_reflect _ (i + 1)).trans ih]
      ring
    · have h : {j ∈ F | j ≤ i + 1} = {j ∈ F | j ≤ i} := by
        apply filter_congr
        intro j hj
        have : j ≠ i + 1 := fun he => hi (he ▸ hj)
        omega
      rw [bdry_of_notMem _ (by omega) hi, add_zero]
      simp only [pathHeight, h]

private def pathPrefix (F : Finset ℕ) : PowerSeries ℤ[X] :=
  PowerSeries.mk (bdry (fun _ => X - 1) F)

private def ones : PowerSeries ℤ[X] := PowerSeries.mk fun _ => 1

private lemma prefix_mul_ones (hF : IsCutSet N F) :
    pathPrefix F * ones = PowerSeries.mk (fun i => X ^ pathHeight F i) := by
  ext i : 1
  rw [pathPrefix, ones, coeff_mk_mul_mk, PowerSeries.coeff_mk]
  simpa using prefix_sum hF i

private lemma low_eq (hF : IsCutSet N F) (hH : IsCutSet N H) (hm : MarkedIdentity N F H)
    {t : ℕ} (ht : t < N) :
    (∑ i ∈ range (t + 1), (X : ℤ[X]) ^ (pathHeight F i + pathHeight (revCuts N F) (t - i))) =
      ∑ i ∈ range (t + 1), (X : ℤ[X]) ^ (pathHeight H i + pathHeight (revCuts N H) (t - i)) := by
  have h : PowerSeries.coeff t ((pathPrefix F * pathPrefix (revCuts N F)) * (ones * ones)) =
      PowerSeries.coeff t ((pathPrefix H * pathPrefix (revCuts N H)) * (ones * ones)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.mp hp
    simp only [pathPrefix, coeff_mk_mul_mk]
    rw [hm ℤ[X] (fun _ => X - 1) p.1 (by omega)]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (pathPrefix H), prefix_mul_ones hF,
    prefix_mul_ones (revCuts_isCutSet hF), prefix_mul_ones hH,
    prefix_mul_ones (revCuts_isCutSet hH), coeff_mk_mul_mk, coeff_mk_mul_mk] at h
  simpa only [pow_add] using h

private lemma coeff_powers (m : Multiset ℕ) (i : ℕ) :
    (m.map (fun j => (X : ℤ[X]) ^ j)).sum.coeff i = (m.count i : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, coeff_X_pow, ih,
      Multiset.count_cons, Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, add_comm]

private lemma recover_rises (hF : IsCutSet N F) {s : ℕ} (hs : s < N) :
    ((range (N - 1 - s + 1)).val.map (fun i =>
      pathHeight F i + pathHeight (revCuts N F) (N - 1 - s - i))).map (F.card - ·) =
      displacements N F s := by
  rw [displacements, Multiset.map_map]
  refine Multiset.map_congr (by rw [show N - 1 - s + 1 = N - s by omega]) fun i hi => ?_
  have := mem_range.mp (show i ∈ range (N - s) from hi)
  have hr := height_rev hF (i := i + s) (by omega)
  rw [show N - 1 - (i + s) = N - 1 - s - i by omega] at hr
  dsimp
  omega

/-- Equal unsigned inventories give equal displacement multisets at every separation
(`eq:homometry`).  The low coefficient at `N - 1 - s` counts the complementary exponents. -/
theorem displacements_eq (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) (s : ℕ) : displacements N F s = displacements N H s := by
  by_cases hs : s < N
  · have h := low_eq hF hH (marked_of_G_eq hN hF hH hG) (t := N - 1 - s) (by omega)
    rw [← recover_rises hF hs, ← recover_rises hH hs, card_eq_of_G_eq hN hF hH hG]
    apply congrArg (Multiset.map (H.card - ·))
    apply Multiset.ext.mpr
    intro i
    apply Int.ofNat_inj.mp
    rw [← coeff_powers, ← coeff_powers, Multiset.map_map, Multiset.map_map]
    rw [sum_eq_multiset_sum, sum_eq_multiset_sum] at h
    exact congrArg (fun p : ℤ[X] => p.coeff i) h
  · simp [displacements, Nat.sub_eq_zero_of_le (not_lt.mp hs)]

lemma pathPoly_coeff (N : ℕ) (F : Finset ℕ) (i : ℕ) :
    (pathPoly N F).coeff i = if i < N then X ^ pathHeight F i else 0 := by
  simp [pathPoly, finsetSum_coeff, coeff_monomial, sum_ite_eq']

private lemma low_coeff (F : Finset ℕ) {t : ℕ} (ht : t < N) :
    (pathPoly N F * pathPoly N (revCuts N F)).coeff t =
      ∑ i ∈ range (t + 1), (X : ℤ[X]) ^ (pathHeight F i + pathHeight (revCuts N F) (t - i)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [pathPoly_coeff, ite_eq_left (show i < N by omega),
    ite_eq_left (show t - i < N by omega), pow_add]

/-- The coefficient at `N - 1 + s` counts the rises over intervals of length `s`, shifted up
by the total number of cuts (`eq:homometry`). -/
theorem path_product_coeff (hN : 0 < N) (hF : IsCutSet N F) (s : ℕ) :
    (pathPoly N F * pathPoly N (revCuts N F)).coeff (N - 1 + s) =
      X ^ F.card * ((displacements N F s).map (fun j => (X : ℤ[X]) ^ j)).sum := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [pathPoly_coeff]
  rw [← sum_subset (s₁ := Ico s N) (fun i hi => mem_range.mpr (by
    have := mem_Ico.mp hi; omega)) (by
      intro i hi hout
      simp only [mem_Ico, not_and] at hout
      split_ifs <;> simp
      omega), sum_Ico_eq_sum_range]
  rw [displacements, Multiset.map_map, ← sum_eq_multiset_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  dsimp
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show N - 1 + s - (s + i) = N - 1 - i by omega,
    add_comm s i, ← pow_add, ← pow_add]
  have hr := height_rev hF (i := i) (by omega)
  have hle := height_mono F (Nat.le_add_right i s)
  congr 1
  omega

/-- `eq:homometry`: equality as bivariate polynomials, not just modulo `z^N`. -/
theorem homometry (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) :
    pathPoly N F * pathPoly N (revCuts N F) = pathPoly N H * pathPoly N (revCuts N H) := by
  ext t : 1
  by_cases ht : t < N
  · rw [low_coeff F ht, low_coeff H ht]
    exact low_eq hF hH (marked_of_G_eq hN hF hH hG) ht
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show N - 1 ≤ t by omega)
    rw [path_product_coeff hN hF, path_product_coeff hN hH, displacements_eq hN hF hH hG,
      card_eq_of_G_eq hN hF hH hG]

end

end SkewRibbonFourier
