/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.ProductGrowth

/-!
# Radii avoiding the zeros

The minimum-modulus bound of `MinimumModulusBands` holds off small discs about the zeros, so
`HadamardConstancy.eq_const_of_frequently_sphere_norm_le` needs a set of radii on which the
circle misses those discs — which is exactly why its growth hypothesis is stated along a
**frequent** set rather than everywhere.

For zeros on a ray the selection is a pigeonhole and nothing more.  Among the `n+1` candidates
`T, T+3, \dots, T+3n`, any zero is within distance `1` of at most one — they are `3` apart — and
`ProductGrowth.index_lt_ceil` bounds the number of zeros that can reach any of them by
`\lceil S^{1/m}/c\rceil` with `S = T+3n+1`.  Choosing `n` past `(T+4)/c^2` makes that count at
most `n`, so some candidate is free.  Only the lower growth bound `(cj)^m ≤ w_j` is used.

Sorry-free.
-/

open Metric Filter Topology

namespace NewtonBoundary

open scoped Classical in
/-- The index of a zero within distance `1` of `x`, where there is one. -/
noncomputable def blockIndex (w : ℕ → ℝ) (x : ℝ) : ℕ :=
  if h : ∃ j, |x - w j| < 1 then h.choose else 0

theorem blockIndex_spec {w : ℕ → ℝ} {x : ℝ} (h : ∃ j, |x - w j| < 1) :
    |x - w (blockIndex w x)| < 1 := by
  classical
  rw [blockIndex, dite_eq_left h]
  exact h.choose_spec

/-- **The pigeonhole.**  Past any threshold there is a radius at distance at least `1` from every
zero.  The candidates are spaced `3` apart, so the map sending a blocked candidate to a zero
blocking it is injective; `index_lt_ceil` bounds the range of that map, and the arithmetic choice
of `n` makes the bound smaller than the number of candidates. -/
theorem exists_radius_ge {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m)
    (hgrow : ∀ j : ℕ, (c * j) ^ m ≤ w j) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R, T ≤ R ∧ ∀ j, 1 ≤ |R - w j| := by
  classical
  set n : ℕ := max (max ⌈c⁻¹⌉₊ ⌈(T + 4) / c ^ 2⌉₊) 1 with hn
  have hn1 : 1 ≤ n := le_max_right _ _
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hcn : 1 ≤ c * (n : ℝ) := by
    have h1 : (⌈c⁻¹⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : c⁻¹ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h1
    rw [inv_le_iff_one_le_mul₀ hc] at h2
    linarith
  have hc2n : T + 4 ≤ c ^ 2 * (n : ℝ) := by
    have h1 : (⌈(T + 4) / c ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : (T + 4) / c ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h1
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith
  set S : ℝ := T + 3 * (n : ℝ) + 1 with hS
  have hSpos : 0 ≤ S := by positivity
  set M : ℕ := ⌈S ^ ((m : ℝ)⁻¹) / c⌉₊ with hM
  -- the count of candidate-blocking zeros is at most `n`
  have hMn : M ≤ n := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hc, mul_comm]
    have hpow2 : (c * (n : ℝ)) ^ 2 ≤ (c * (n : ℝ)) ^ m := pow_le_pow_right₀ hcn hm
    have hSle : S ≤ (c * (n : ℝ)) ^ m := by
      have hprod : 0 ≤ (T + 1) * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      have hkey : (T + 4) * (n : ℝ) ≤ c ^ 2 * (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc2n (by linarith)
      have hsq : S ≤ (c * (n : ℝ)) ^ 2 := by rw [hS]; nlinarith [hprod, hkey]
      linarith
    have hcnn : (0 : ℝ) ≤ c * (n : ℝ) := by linarith
    calc S ^ ((m : ℝ)⁻¹) ≤ ((c * (n : ℝ)) ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow hSpos hSle (by positivity)
      _ = c * (n : ℝ) := Real.pow_rpow_inv_natCast hcnn (by omega)
  -- the blocked candidates
  set Bl : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun i => ∃ j, |T + 3 * (i : ℝ) - w j| < 1) with hBl
  have hcard : Bl.card ≤ M := by
    refine le_trans (Finset.card_le_card_of_injOn
      (fun i => blockIndex w (T + 3 * (i : ℝ))) ?_ ?_) (le_of_eq (Finset.card_range M))
    · intro i hi
      have hi' := Finset.mem_coe.mp hi
      rw [hBl, Finset.mem_filter] at hi'
      obtain ⟨hi1, hi2⟩ := hi'
      have hspec := blockIndex_spec hi2
      have hlt : w (blockIndex w (T + 3 * (i : ℝ))) < S := by
        have habs := abs_lt.mp hspec
        have hin : (i : ℝ) ≤ (n : ℝ) := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
          exact_mod_cast this
        have := habs.2
        rw [hS]
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (index_lt_ceil hc (by omega) hgrow hSpos hlt))
    · intro i hi i' hi' heq
      by_contra hne
      rw [hBl, Finset.mem_coe, Finset.mem_filter] at hi hi'
      have h1 := blockIndex_spec hi.2
      have h2 := blockIndex_spec hi'.2
      have heq' : blockIndex w (T + 3 * (i : ℝ)) = blockIndex w (T + 3 * (i' : ℝ)) := heq
      rw [heq'] at h1
      have hgap : (3 : ℝ) ≤ |(T + 3 * (i : ℝ)) - (T + 3 * (i' : ℝ))| := by
        have hii : (1 : ℝ) ≤ |(i : ℝ) - (i' : ℝ)| := by
          rcases Nat.lt_or_ge i i' with hlt | hge
          · rw [abs_of_nonpos (by
              have : (i : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hlt.le
              linarith)]
            have : (i : ℝ) + 1 ≤ (i' : ℝ) := by exact_mod_cast hlt
            linarith
          · have hgt : i' < i := lt_of_le_of_ne hge fun h => hne h.symm
            rw [abs_of_nonneg (by
              have : (i' : ℝ) ≤ (i : ℝ) := by exact_mod_cast hge
              linarith)]
            have : (i' : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
            linarith
        have : (T + 3 * (i : ℝ)) - (T + 3 * (i' : ℝ)) = 3 * ((i : ℝ) - (i' : ℝ)) := by ring
        rw [this, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
        linarith
      have htri : |(T + 3 * (i : ℝ)) - (T + 3 * (i' : ℝ))| < 2 := by
        have hsplit : (T + 3 * (i : ℝ)) - (T + 3 * (i' : ℝ))
            = ((T + 3 * (i : ℝ)) - w (blockIndex w (T + 3 * (i' : ℝ))))
              - ((T + 3 * (i' : ℝ)) - w (blockIndex w (T + 3 * (i' : ℝ)))) := by ring
        rw [hsplit]
        exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
      linarith
  -- some candidate is free
  have hlt : Bl.card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨i, hi, hinot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  refine ⟨T + 3 * (i : ℝ), by linarith, fun j => ?_⟩
  by_contra hcon
  exact hinot (by rw [hBl, Finset.mem_filter]; exact ⟨hi, ⟨j, lt_of_not_ge hcon⟩⟩)

/-- The selection as a filter statement: radii at distance at least `1` from every zero are
frequent at infinity. -/
theorem frequently_dist_ge_one {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m)
    (hgrow : ∀ j : ℕ, (c * j) ^ m ≤ w j) :
    ∃ᶠ R : ℝ in atTop, ∀ j, 1 ≤ |R - w j| := by
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨R, hR, hRj⟩ := exists_radius_ge hc hm hgrow (le_max_right a 0)
  exact ⟨R, le_trans (le_max_left a 0) hR, hRj⟩

end NewtonBoundary
