/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Bridge.Terminal
import SkewRibbonClock.Core.GenericOrders
import SkewRibbonClock.Core.GridDescent
import SkewRibbonClock.SharedFactor

/-!
# The greatest common inner factor in a fixed orientation

`prop:generic-orders` and the truncated test in `sec:generic-orders` of
`shields-2026-skew-ribbon-clock.tex`.  The gcd of the derivative orders is the greatest
shared weight under divisibility.  Reflection supplies the far end of each comparison;
it exchanges the two ribbons and their coordinate systems, not the indices of the support.
Neither the canonical classification nor the aligned profile is required.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings SkewRibbonAYB Finset

/-- The gcd of orders of all nonzero linear combinations of derivative columns. -/
noncomputable def genericWeight (N : ℕ) (F H : Finset ℕ) : ℕ := (expFinset N F H).gcd id

variable {N d e : ℕ} {F H : Finset ℕ}

/-- The full three gcds are equal, including the coefficient of index `N`. -/
theorem order_gcd_eq (hF : IsCutSet N F) (hH : IsCutSet N H) :
    (colFinset N F H).gcd id = genericWeight N F H ∧
    genericWeight N F H = (supportFinset N F H).gcd id := by
  have hcut (R : Finset ℕ) (hr : R ⊆ supportFinset N F H) : R.filter (· ≤ N) = R :=
    filter_true_of_mem fun _ hi => (mem_supportFinset.mp (hr hi)).2.1
  have h := prefix_gcd_eq hF hH N
  rw [hcut _ (colFinset_subset_expFinset.trans expFinset_subset_supportFinset),
    hcut _ expFinset_subset_supportFinset, hcut _ (Subset.refl _)] at h
  exact ⟨h.1.trans h.2.symm, h.2⟩

/-- If every switch is on the grid, the two words agree outside it. -/
private theorem agree_off (ha : ∀ i ∈ switches N F H, d ∣ i) :
    ∀ k, 0 < k → k < N → ¬ d ∣ k → sgn F k = sgn H k := by
  intro k hk hkN hdk
  by_contra hne
  exact hdk (ha k (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk, hkN⟩, hne⟩))

/-- A common period forces the positive support onto the same grid. -/
private theorem support_grid (hdN : d ∣ N)
    (ha : ∀ k, 0 < k → k < N → ¬ d ∣ k → sgn F k = sgn H k) (hper : Per N F d d) :
    d ∣ (supportFinset N F H).gcd id := by
  refine Finset.dvd_gcd fun i hi => ?_
  obtain ⟨hi0, hiN, hz⟩ := mem_supportFinset.mp hi
  change d ∣ i
  rcases hiN.eq_or_lt with rfl | hlt
  · exact hdN
  · exact of_not_not fun hn => hz (zp_eq_zero_of_not_dvd ha hper i hi0 hlt hn)

/-- Any actual shared factor, without a Schur equality assumption, divides the generic gcd. -/
theorem SharedInner.dvd_genericWeight (h : SharedInner N F H e)
    (hF : IsCutSet N F) (hH : IsCutSet N H) : e ∣ genericWeight N F H := by
  rw [(order_gcd_eq hF hH).2]
  exact support_grid h.2.1 h.signs.1 h.signs.2

/-- A single allowed letter at a fitting index would contradict grid stability. -/
private theorem short_comparison (hs : GridStable N (supportFinset N F H) d)
    {i j : ℕ} (hi : i ∈ supportFinset N F H) (hj : 0 < j) (hfit : j + i ≤ N - d)
    (hnd : ¬ d ∣ j) : sgn F j = sgn H (j + i) := by
  by_contra hne
  obtain ⟨hi0, _, hzi⟩ := mem_supportFinset.mp hi
  have hz := zp_ne_of_step hi0 hj hzi hne
  have hd := hs (j + i) (mem_supportFinset.mpr ⟨by omega, by omega, hz⟩) hfit
  exact hnd ((Nat.dvd_add_left (hs i hi (by omega))).mp hd)

/-- `prop:generic-orders`: every supported shift below `N - d` preserves the signs off
`dℤ` on its entire overlap, including comparisons whose far end exceeds `N - d`. -/
theorem fitting_shift (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) (hdN : d ∣ N) (ha : ∀ i ∈ switches N F H, d ∣ i)
    (hs : GridStable N (supportFinset N F H) d) {i : ℕ} (hi : i ∈ supportFinset N F H)
    (hlt : i < N - d) {j : ℕ} (hj : 0 < j) (hji : j + i < N) (hnd : ¬ d ∣ j) :
    sgn F j = sgn F (j + i) := by
  have hdi := hs i hi hlt.le
  have hn : ¬ d ∣ j + i := fun h => hnd ((Nat.dvd_add_left hdi).mp h)
  rw [agree_off ha _ (by omega) hji hn]
  by_cases hfit : j + i ≤ N - d
  · exact short_comparison hs hi hj hfit hnd
  have hgap := Nat.le_of_dvd (show 0 < N - d - i by omega)
    (Nat.dvd_sub (Nat.dvd_sub hdN (dvd_refl d)) hdi)
  have hr (k : ℕ) : k ∈ supportFinset N F H ↔
      k ∈ supportFinset N (revCuts N H) (revCuts N F) := by
    rw [mem_supportFinset, mem_supportFinset]
    by_cases hk : k ≤ N
    · rw [reflected_zp_ne_iff hN hF hH heq hk]
    · simp [hk]
  have hs' : GridStable N (supportFinset N (revCuts N H) (revCuts N F)) d :=
    fun k hk => hs k ((hr k).mpr hk)
  have hn' : ¬ d ∣ N - (j + i) := fun h => hn ((Nat.dvd_sub_iff_right hji.le hdN).mp h)
  have he := short_comparison hs' ((hr i).mp hi) (by omega : 0 < N - (j + i)) (by omega) hn'
  rw [sgn_rev N H (by omega) (by omega), sgn_rev N F (by omega) (by omega),
    Nat.sub_sub_self hji.le, show N - (N - (j + i) + i) = j by omega] at he
  exact he.symm

/-- Descend on the support using both coordinate charts. -/
private theorem generic_grid (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) (hne : H ≠ F) :
    let D := genericWeight N F H
    0 < D ∧ D ∣ N ∧ Per N F D D ∧
      ∀ e, 0 < e → e < N → e ∣ N → (e ∣ D ↔ GridStable N (supportFinset N F H) e) := by
  have hc := consistent_of_G_eq hN hF hH ((schur_eq_iff_G_eq hN hF hH).mp heq)
  have hA : (switches N F H).Nonempty := by
    by_contra h
    apply hne
    exact (eq_of_sgn_eq hF hH fun k hk hkN => by
      by_contra hn
      exact h ⟨k, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk, hkN⟩, hn⟩⟩).symm
  rw [(order_gcd_eq hF hH).2]
  refine grid_descent hN hA hc (fun _ hi => switch_mem_supportFinset hi) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h0, hle, _⟩ := mem_supportFinset.mp hi
    exact ⟨h0, hle⟩
  · intro d _ hdN ha hs i hi hlt j hj hji hnd
    exact fitting_shift hN hF hH heq hdN ha hs hi hlt hj hji hnd
  · exact fun _ _ hdN ha => support_grid hdN (agree_off ha)

/-- `prop:generic-orders`: the common gcd of the individual orders, generic orders and
support is realized by a shared inner factor and is divisible by every shared weight. -/
theorem generic_orders (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) (hne : H ≠ F) :
    let D := genericWeight N F H
    (colFinset N F H).gcd id = D ∧ D = (supportFinset N F H).gcd id ∧
      SharedInner N F H D ∧ ∀ e, SharedInner N F H e → e ∣ D := by
  obtain ⟨hd, hdN, hper, _⟩ := generic_grid hN hF hH heq hne
  obtain ⟨hc, hs⟩ := order_gcd_eq hF hH
  have ha : ∀ i ∈ switches N F H, genericWeight N F H ∣ i := by
    intro i hi
    rw [hs]
    exact Finset.gcd_dvd (f := id) (switch_mem_supportFinset hi)
  exact ⟨hc, hs, sharedInner_of_per hN hF hH hd hdN (agree_off ha) hper,
    fun _ h => h.dvd_genericWeight hF hH⟩

/-- The greatest shared weight gives a unique actual inner ribbon with equal outer Schur
functions. The pair may consist of whole reversals, and the inner may be the unit. -/
theorem generic_unique_factor (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) (hne : H ≠ F) :
    ∃! t : Rib, t.Valid ∧ t.w = genericWeight N F H ∧ ∃ a b : Rib, a.Valid ∧ b.Valid ∧
      (⟨N, F⟩ : Rib) = a.comp t ∧ (⟨N, H⟩ : Rib) = b.comp t ∧
        ribbon a.w a.c = ribbon b.w b.c :=
  (generic_orders hN hF hH heq hne).2.2.1.unique_factor hN hF hH heq

private theorem gridStable_iff (R : Finset ℕ) :
    GridStable N R e ↔ e ∣ (R.filter (· ≤ N - e)).gcd id := by
  constructor
  · exact fun h => Finset.dvd_gcd fun i hi => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · intro h i hi hle
    exact h.trans (Finset.gcd_dvd (f := id) (mem_filter.mpr ⟨hi, hle⟩))

/-- `sec:generic-orders`: for every proper positive divisor, the inclusive cutoff `N-e`
works for all three sets. This tests divisibility, not occurrence as an inner weight. -/
theorem truncated_test (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) (hne : H ≠ F) (he : 0 < e) (hlt : e < N) (heN : e ∣ N)
    {R : Finset ℕ} (hR : R = colFinset N F H ∨ R = expFinset N F H ∨ R = supportFinset N F H) :
    e ∣ genericWeight N F H ↔ ∀ i ∈ R, i ≤ N - e → e ∣ i := by
  have ht := (generic_grid hN hF hH heq hne).2.2.2 e he hlt heN
  obtain ⟨hc, hs⟩ := prefix_gcd_eq hF hH (N - e)
  change e ∣ genericWeight N F H ↔ GridStable N R e
  rw [ht, gridStable_iff, gridStable_iff]
  rcases hR with rfl | rfl | rfl
  · rw [hc]
  · rw [hs]
  · rfl

/-- In the aligned orientation, the least compatible weight divides the greatest shared
weight, which in turn divides the switch gcd. -/
theorem aligned_weights (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (heq : ribbon N F = ribbon N H) (hne : H ≠ F) {p ℓ : ℕ} {B0 : ZMod p → ℤ}
    (hp : Profile N F H p ℓ B0) :
    ∃ T, ℓ ∣ T ∧ SharedInner N F H T ∧ (∀ e, ℓ ∣ e → SharedInner N F H e → T ∣ e) ∧
      T ∣ genericWeight N F H ∧ genericWeight N F H ∣ p := by
  have hc := consistent_of_G_eq hN hF hH ((schur_eq_iff_G_eq hN hF hH).mp heq)
  obtain ⟨T, _, hℓ, ht, hmin⟩ := least_shared_inner hF hH hc hp
  obtain ⟨_, _, hD, hmax⟩ := generic_orders hN hF hH heq hne
  exact ⟨T, hℓ, ht, hmin, hmax T ht, hD.dvd_profile hp⟩

end SkewRibbonClock
