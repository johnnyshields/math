/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Core.SupportRemark

/-!
# Generic derivative orders and first departures from a grid

In `sec:generic-orders`, `prop:generic-orders`, the switches, individual column orders, span
orders and support form a chain of inclusions.  The first supported index off any grid is an
individual column order, so the last three sets have equal gcds on every prefix.  The zero grid
includes only zero; it handles the first supported index and empty prefixes without a case split.

The polynomial recurrence has nonnegative coefficients.  Thus each allowed extension of a
supported index is supported, as needed for the fitting comparisons in the same proof.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset MvPolynomial

variable {N : ℕ} {F H : Finset ℕ} {i j k b : ℕ}

section Noncancellation

private theorem coeff_linear_nonneg (F H : Finset ℕ) (k : ℕ) (m : ℕ →₀ ℕ) :
    0 ≤ (if sgn F k ≠ sgn H k then (X k : VRing) else 0).coeff m := by
  split
  · rw [coeff_X]; split <;> simp
  · simp

private theorem coeff_gate_nonneg (F H : Finset ℕ) (k j : ℕ) (m : ℕ →₀ ℕ)
    (h : ∀ d, 0 ≤ (zp F H (k - j)).coeff d) :
    0 ≤ (if sgn F j ≠ sgn H k then X j * zp F H (k - j) else 0).coeff m := by
  split
  · rw [coeff_X_mul']
    split
    · exact h _
    · exact le_rfl
  · simp

/-- Every monomial in the quotient recurrence has nonnegative multiplicity. -/
theorem coeff_zp_nonneg (F H : Finset ℕ) (k : ℕ) (m : ℕ →₀ ℕ) : 0 ≤ (zp F H k).coeff m := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · simp [zp_zero]
    rw [zp_rec F H hk, coeff_add', coeff_sum]
    exact add_nonneg (coeff_linear_nonneg F H k m) (sum_nonneg fun j hj =>
      coeff_gate_nonneg F H k j m (ih (k - j) (by have := mem_Ioo.mp hj; omega)))

/-- A permitted next letter cannot cancel against other terms of `eq:recurrence`. -/
theorem zp_ne_of_step (hi : 0 < i) (hj : 0 < j) (hz : zp F H i ≠ 0)
    (hne : sgn F j ≠ sgn H (j + i)) : zp F H (j + i) ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hz
  let d := Finsupp.single j 1 + m
  have hpos : 0 < (zp F H i).coeff m := lt_of_le_of_ne (coeff_zp_nonneg F H i m) hm.symm
  refine MvPolynomial.ne_zero_iff.mpr ⟨d, ne_of_gt ?_⟩
  rw [zp_rec F H (by omega : 0 < j + i), coeff_add', coeff_sum]
  refine add_pos_of_nonneg_of_pos (coeff_linear_nonneg F H (j + i) d) ?_
  refine lt_of_lt_of_le ?_ (single_le_sum
    (fun a _ => coeff_gate_nonneg F H (j + i) a d (coeff_zp_nonneg F H _))
    (mem_Ioo.mpr ⟨hj, Nat.lt_add_of_pos_right hi⟩))
  rw [ite_eq_left hne, Nat.add_sub_cancel_left]
  exact (coeff_X_mul m j (zp F H i)).symm ▸ hpos

end Noncancellation

section Orders

open Classical in
/-- `Σ`: the positive supported indices of the quotient, including the terminal index. -/
noncomputable def supportFinset (N : ℕ) (F H : Finset ℕ) : Finset ℕ :=
  (Ioc 0 N).filter fun i => zp F H i ≠ 0

theorem mem_supportFinset : i ∈ supportFinset N F H ↔ 0 < i ∧ i ≤ N ∧ zp F H i ≠ 0 := by
  classical
  simp only [supportFinset, mem_filter, mem_Ioc, and_assoc]

open Classical in
/-- `C`: least exponents through `N` of individual nonzero derivative columns, recorded before
embedding their coefficients into the fraction field. -/
noncomputable def colFinset (N : ℕ) (F H : Finset ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun k => ∃ i ∈ Ioo 0 N,
    (∀ n < k, pderiv i (zp F H n) = 0) ∧ pderiv i (zp F H k) ≠ 0

theorem mem_colFinset : k ∈ colFinset N F H ↔ k ≤ N ∧ ∃ i ∈ Ioo 0 N,
    (∀ n < k, pderiv i (zp F H n) = 0) ∧ pderiv i (zp F H k) ≠ 0 := by
  classical
  simp only [colFinset, mem_filter, mem_range, Nat.lt_succ_iff]

/-- Each switch gives the order of its own column. -/
theorem switches_subset_colFinset : switches N F H ⊆ colFinset N F H := by
  intro i hi
  obtain ⟨him, hne⟩ := mem_filter.mp hi
  obtain ⟨hi0, hiN⟩ := mem_Ioo.mp him
  refine mem_colFinset.mpr ⟨hiN.le, i, him, fun _ hn => pderiv_zp_of_lt F H hn, ?_⟩
  rw [pderiv_zp_self F H hi0 hne]
  exact one_ne_zero

/-- A single column is a combination with just one nonzero scalar. -/
theorem colFinset_subset_expFinset : colFinset N F H ⊆ expFinset N F H := by
  intro k hk
  obtain ⟨hkN, i, hi, hz, hn⟩ := mem_colFinset.mp hk
  let c : ℕ → VField := fun j => if j = i then 1 else 0
  have hc (n : ℕ) : PowerSeries.coeff n (∑ j ∈ Ioo 0 N, c j • dcol F H j) =
      algebraMap VRing VField (pderiv i (zp F H n)) := by
    rw [coeff_comb]
    simp [c, hi]
  refine mem_expFinset.mpr ⟨hkN, c, fun n hnk => ?_, ?_⟩
  · rw [hc, hz n hnk, map_zero]
  · rw [hc]
    exact (map_ne_zero_iff _ (IsFractionRing.injective VRing VField)).mpr hn

/-- A coefficient absent from `X` is absent from every derivative combination. -/
theorem expFinset_subset_supportFinset : expFinset N F H ⊆ supportFinset N F H := by
  intro k hk
  obtain ⟨hkN, c, -, hn⟩ := mem_expFinset.mp hk
  have hz : zp F H k ≠ 0 := fun h => hn (by rw [coeff_comb, h]; simp)
  exact mem_supportFinset.mpr ⟨Nat.pos_of_ne_zero (fun h => hz (h ▸ zp_zero F H)), hkN, hz⟩

theorem switch_mem_supportFinset (hi : i ∈ switches N F H) : i ∈ supportFinset N F H :=
  expFinset_subset_supportFinset (colFinset_subset_expFinset (switches_subset_colFinset hi))

end Orders

section Grid

/-- If all supported weights through `k` lie on the grid, the variables at weight `k` lie there
as well.  The cut sets omit `N`, so even `X_N` uses only proper coordinates. -/
theorem zp_mem_supported_of_grid (hF : IsCutSet N F) (hH : IsCutSet N H) (hk : k ≤ N)
    (hgrid : ∀ n ≤ k, zp F H n ≠ 0 → b ∣ n) :
    zp F H k ∈ supported ℤ {j | j ∈ Ioo 0 N ∧ b ∣ j} := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hz : zp F H k = 0
    · rw [hz]; exact zero_mem _
    have hk0 := Nat.pos_of_ne_zero (fun e : k = 0 => hz (e ▸ zp_zero F H))
    have hd := hgrid k le_rfl hz
    rw [zp_rec F H hk0]
    refine add_mem ?_ (sum_mem fun j hj => ?_)
    · split
      · rename_i hne
        have hlt : k < N := hk.lt_of_ne fun e => hne (by
          subst k
          have hf : N ∉ F := fun h => (mem_Ioo.mp (hF h)).2.false
          have hh : N ∉ H := fun h => (mem_Ioo.mp (hH h)).2.false
          simp [sgn, hf, hh])
        exact X_mem_supported.mpr ⟨mem_Ioo.mpr ⟨hk0, hlt⟩, hd⟩
      · exact zero_mem _
    · obtain ⟨hj0, hjk⟩ := mem_Ioo.mp hj
      split
      · by_cases hz' : zp F H (k - j) = 0
        · rw [hz', mul_zero]; exact zero_mem _
        have hd' := hgrid (k - j) (Nat.sub_le _ _) hz'
        have hjd : b ∣ j := (Nat.dvd_add_right hd').mp (by rwa [Nat.sub_add_cancel hjk.le])
        exact mul_mem (X_mem_supported.mpr ⟨mem_Ioo.mpr ⟨hj0, hjk.trans_le hk⟩, hjd⟩)
          (ih (k - j) (by omega) (by omega) fun n hn => hgrid n (by omega))
      · exact zero_mem _

/-- An occurring variable gives a nonzero derivative in characteristic zero. -/
private theorem pderiv_ne_of_mem_vars {P : VRing} (hj : j ∈ P.vars) : pderiv j P ≠ 0 := by
  obtain ⟨m, hm, hjm⟩ := (mem_vars_iff_mem_support _).mp hj
  have hle : Finsupp.single j 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjm)
  refine MvPolynomial.ne_zero_iff.mpr ⟨m - Finsupp.single j 1, ?_⟩
  rw [coeff_pderiv, tsub_add_cancel_of_le hle]
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (by positivity)

/-- The first supported index outside any grid is an individual column order, even at `N`. -/
theorem first_departure_mem_colFinset (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hk : k ∈ supportFinset N F H) (hbk : ¬ b ∣ k)
    (hprev : ∀ n < k, n ∈ supportFinset N F H → b ∣ n) : k ∈ colFinset N F H := by
  obtain ⟨-, hkN, hz⟩ := mem_supportFinset.mp hk
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hz
  obtain ⟨j, hj, hbj⟩ : ∃ j ∈ m.support, ¬ b ∣ j := by
    by_contra! hall
    apply hbk
    rw [← zp_weight F H k hm]
    exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (hall i hi) _
  have hjv : j ∈ (zp F H k).vars := (mem_vars_iff_mem_support _).mpr
    ⟨m, MvPolynomial.mem_support_iff.mpr hm, hj⟩
  have hp := zp_mem_supported_of_grid (b := 1) hF hH hkN (fun _ _ _ => one_dvd _)
  refine mem_colFinset.mpr ⟨hkN, j, (mem_supported.mp hp hjv).1, ?_, pderiv_ne_of_mem_vars hjv⟩
  intro n hn
  apply pderiv_eq_zero_of_notMem_vars
  intro hjn
  have hgrid : ∀ t ≤ n, zp F H t ≠ 0 → b ∣ t := by
    intro t ht hzt
    obtain rfl | ht0 := Nat.eq_zero_or_pos t
    · exact dvd_zero _
    exact hprev t (by omega) (mem_supportFinset.mpr ⟨ht0, by omega, hzt⟩)
  exact hbj (mem_supported.mp (zp_mem_supported_of_grid hF hH (by omega) hgrid) hjn).2

/-- The individual orders, span orders and support have the same gcd after every cutoff. -/
theorem prefix_gcd_eq (hF : IsCutSet N F) (hH : IsCutSet N H) (k : ℕ) :
    ((colFinset N F H).filter (· ≤ k)).gcd id = ((supportFinset N F H).filter (· ≤ k)).gcd id ∧
    ((expFinset N F H).filter (· ≤ k)).gcd id = ((supportFinset N F H).filter (· ≤ k)).gcd id := by
  have aux (R : Finset ℕ) (hC : colFinset N F H ⊆ R) (hR : R ⊆ supportFinset N F H) :
      (R.filter (· ≤ k)).gcd id = ((supportFinset N F H).filter (· ≤ k)).gcd id := by
    let g := (R.filter (· ≤ k)).gcd id
    have hd (n : ℕ) (hn : n ≤ k) (hs : n ∈ supportFinset N F H) : g ∣ n := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_contra hnd
        have hc := first_departure_mem_colFinset hF hH hs hnd fun t ht => ih t ht (ht.le.trans hn)
        exact hnd (Finset.gcd_dvd (f := id) (mem_filter.mpr ⟨hC hc, hn⟩))
    refine Nat.dvd_antisymm (Finset.dvd_gcd fun n hn => ?_) (Finset.dvd_gcd fun n hn => ?_)
    · exact hd n (mem_filter.mp hn).2 (mem_filter.mp hn).1
    · exact Finset.gcd_dvd (mem_filter.mpr ⟨hR (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
  exact ⟨aux _ (Subset.refl _) (colFinset_subset_expFinset.trans expFinset_subset_supportFinset),
    aux _ colFinset_subset_expFinset expFinset_subset_supportFinset⟩

end Grid

section Scalars

variable {K : Subfield VField}

private theorem image_pderiv_mem (hK : ∀ j ∈ Ioo 0 N, algebraMap VRing VField (X j) ∈ K)
    (i : ℕ) {P : VRing} (hp : P ∈ supported ℤ (↑(Ioo 0 N) : Set ℕ)) :
    algebraMap VRing VField P ∈ K ∧ algebraMap VRing VField (pderiv i P) ∈ K := by
  rw [supported_eq_adjoin_X] at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨hK j hj, ?_⟩
    by_cases h : j = i
    · subst j; simp
    · simp [pderiv_X_of_ne h]
  | algebraMap z =>
    rw [show algebraMap ℤ VRing z = (z : VRing) by simp]
    simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add]
    exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    rw [map_mul, pderiv_mul, map_add, map_mul, map_mul]
    exact ⟨mul_mem hx.1 hy.1, add_mem (mul_mem hx.2 hy.1) (mul_mem hx.1 hy.2)⟩

/-- The large fraction field in `expSet` gives the same orders as any subfield containing the
proper coordinates, in particular the subfield they generate.  A linear functional nonzero on
the leading coefficient projects the scalars into the smaller field without changing the order. -/
theorem mem_expFinset_iff_subfield (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hK : ∀ j ∈ Ioo 0 N, algebraMap VRing VField (X j) ∈ K) :
    k ∈ expFinset N F H ↔ k ≤ N ∧ ∃ c : ℕ → K,
      (∀ n < k, PowerSeries.coeff n (∑ i ∈ Ioo 0 N, K.subtype (c i) • dcol F H i) = 0) ∧
        PowerSeries.coeff k (∑ i ∈ Ioo 0 N, K.subtype (c i) • dcol F H i) ≠ 0 := by
  rw [mem_expFinset]
  constructor
  · rintro ⟨hk, c, hz, hn⟩
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hn
    have scale (x y : VField) (hy : y ∈ K) :
        K.subtype (φ (x * y)) = K.subtype (φ x) * y := by
      have e := map_smul φ (⟨y, hy⟩ : K) x
      change φ (y * x) = (⟨y, hy⟩ : K) * φ x at e
      rw [mul_comm, e, map_mul, mul_comm]
      rfl
    have proj (n : ℕ) (hnN : n ≤ N) :
        PowerSeries.coeff n (∑ i ∈ Ioo 0 N, K.subtype (φ (c i)) • dcol F H i) =
        K.subtype (φ (PowerSeries.coeff n (∑ i ∈ Ioo 0 N, c i • dcol F H i))) := by
      rw [coeff_comb, coeff_comb, map_sum, map_sum]
      have hp := zp_mem_supported_of_grid (b := 1) hF hH hnN (fun _ _ _ => one_dvd _)
      refine sum_congr rfl fun i _ => (scale _ _ ?_).symm
      exact (image_pderiv_mem hK i (supported_mono (fun _ hj => hj.1) hp)).2
    refine ⟨hk, fun i => φ (c i), fun n hnk => ?_, ?_⟩
    · rw [proj n (hnk.le.trans hk), hz n hnk, map_zero, map_zero]
    · rw [proj k hk]
      exact (map_ne_zero_iff K.subtype K.subtype.injective).mpr hφ
  · rintro ⟨hk, c, hz, hn⟩
    exact ⟨hk, fun i => K.subtype (c i), hz, hn⟩

end Scalars

end SkewRibbonClock
