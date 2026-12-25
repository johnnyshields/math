/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Edge
import SkewExistenceAyb.Forces.Facts
import SkewExistenceAyb.Forces.Whole

/-!
# `eq:last-cutoff`

The derivative of the node `P_{x+v}(z-v)` vanishes by `eq:weighted-node` and the prior transfer,
that of `P_{x+v}(-v)` by `eq:edge-interior`; `eq:charged-edge` and the descending triangularity of
the directions then give `∂_{h_y} α_x = 0` for `y ≥ z + δ`.

Here `z = R + n`, `x = R + l`, `v = u₀ + e`, so `x + v < z` is `u₀ + l + e < n`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs SkewExistenceAyb.Forces
  SkewExistenceAyb.Coefficient
open PowerSeries (coeff)

variable {A F B : Diagram} {N : ℕ}

/-- The before-`z` cuts make `1/G` independent of `h_ℓ`, `ℓ ≥ z`, through order `z - 1`. -/
theorem wS_inv_low (hA : IsConnectedSkew A) {z : ℕ} (z0 : 0 < z) (cut : IsCut A (z - 1))
    (cut' : IsCut (rotate A) (z - 1)) (m : ℕ) (mz : m < z) :
    coeff m (wS hA)⁻¹ ∈ lettersBefore z := by
  have low : ∀ t < z, coeff t (wS hA) ∈ lettersBefore z := by
    intro t ht
    unfold wS
    rw [PowerSeries.coeff_mul]
    refine sum_mem fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    exact mul_mem (unit_low_before hA z0 cut _ (by omega))
      (unit_low_before (isConnectedSkew_rotate hA) z0 cut' _ (by omega))
  refine unit_inv_low (wS hA) ?_ low m mz
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wS]

/-- **The other node has no letters past `z + δ`.**  Under the prior transfer
`Y_{z+x, z+i} = Y_{x,i}` for `δ ≤ i ≤ x + e`, `∂_{h_{z+t}} Y_{z+x,J} = 0` for `t ≥ δ`,
`x + e < J ≤ x + z`. -/
theorem weighted_node_vanish (hF : IsConnectedSkew F) (hB : IsConnectedSkew B)
    (hNF : span F = N) (hNB : span B = N) (unit : wS hF = wS hB)
    {e x z t J δ : ℕ} (t0 : 0 < t) (tz : 0 < z + t) (δt : δ ≤ t) (z0 : 0 < z)
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0)
    (cut : IsCut F (z - 1)) (cut' : IsCut (rotate F) (z - 1))
    (J0 : 0 < J) (hJ : x + e < J) (top : z + x + e ≤ N)
    (tN : z + t ≤ N)
    (transfer : ∀ i, δ ≤ i → i ≤ x + e →
      pairY hF hB hNF hNB (z + x) (z + i) = pairY hF hB hNF hNB x i) :
    dh ⟨z + t, tz⟩ (pairY hF hB hNF hNB (z + x) J) = 0 := by
  have letters : ∀ m ≤ z + x + e - J, dh ⟨z + t, tz⟩ (coeff m (wS hF)⁻¹) = 0 := by
    intro m hm
    exact wS_inv_low hF z0 cut cut' m (by omega) ⟨z + t, tz⟩ (by change z ≤ z + t; omega)
  rw [weighted_node hF hB hNF hNB unit t0 tz reach letters rfl J0 hJ top tN]
  refine sum_eq_zero fun s _ => ?_
  have zero : ∑ i ∈ Icc t (x + e), coeff (i - t) (wS hF)
      * (pairY hF hB hNF hNB (z + x) (z + i) - pairY hF hB hNF hNB x i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_Icc] at hi
    rw [transfer i (by omega) hi.2, sub_self, mul_zero]
  rw [zero]
  exact mul_eq_zero_of_right _ (dh_zero _)

/-- Descending triangularity on a sequence: with `g 0 = 1`, `D t = 0` for `t ≥ M` and
`∑_{t ≥ y} g[t - y] D_t = 0` for `y ≥ Y`, all `D y`, `y ≥ Y`, vanish. -/
theorem triangular {K : Type*} [Field K] (D g : ℕ → K) (g0 : g 0 = 1) {M Y : ℕ}
    (far : ∀ t, M ≤ t → D t = 0)
    (dir : ∀ y, Y ≤ y → ∑ t ∈ Ico y M, g (t - y) * D t = 0) : ∀ y, Y ≤ y → D y = 0 := by
  suffices h : ∀ n y, M - y = n → Y ≤ y → D y = 0 from fun y hy => h _ y rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hn hy
    by_cases hM : M ≤ y
    · exact far y hM
    have h := dir y hy
    rw [sum_eq_single_of_mem y (mem_Ico.2 ⟨le_rfl, by omega⟩) fun t ht ne => by
      have := mem_Ico.1 ht
      rw [ih (M - t) (by omega) t rfl (by omega), mul_zero]] at h
    rwa [Nat.sub_self, g0, one_mul] at h

/-- **`eq:last-cutoff`.**  `F`, `B` of span `N` with one `G`, `Y = C_F - C_B` of reach `e`,
`z = R + n`, `x = R + l`, `v = u₀ + e < δ`, `x + v < z`.  Given

* `headF`, `headB`, `turn`: the facts of `edge_interior`, at the weak interval `[s, s + R]`;
* `transfer`: the prior transfer on the row `z + x`;
* `covering`: the sum `Φ_t(l, u₀)` of `eq:edge-interior` vanishes for `t ≥ δ`;
* `edge`: `eq:charged-edge`, with `P_{x+v}(-v) = -Y_{s+R+u₀, s-l}` and
  `P_{x+v}(z-v) = -Y_{z+x, z-v+e}`, and a nonzero `Γ` without letters of index `z + δ` or higher,

the coefficient `α` has no letter `h_y` with `y ≥ z + δ`. -/
theorem last_cutoff (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (hNF' : span (rotate F) = N) (hNB' : span (rotate B) = N)
    (unit : wS hF = wS hB) {e s R n u₀ l δ c : ℕ} {α Γ : HField}
    (small : u₀ + l + e < n) (vδ : u₀ + e < δ) (l0 : 0 < l) (ns : n ≤ s) (top : s + R + n ≤ N)
    (topz : R + n + (R + l) + e ≤ N)
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0)
    (headF : Heading hF hNF hNF' s R n u₀ l) (headB : Heading hB hNB hNB' s R n u₀ l)
    (turn : ∀ w ∈ Icc 1 (n - 1), kernelEntry (isConnectedSkew_rotate hB) hNB' (R + l) (R + w)
      = kernelEntry hF hNF (R + l) (R + w))
    (transfer : ∀ i, δ ≤ i → i ≤ R + l + e →
      pairY hF hB hNF hNB (R + n + (R + l)) (R + n + i) = pairY hF hB hNF hNB (R + l) i)
    (covering : ∀ t, δ ≤ t → R + n + t ≤ N →
      phi (kernelEntry hF hNF) (pairY hF hB hNF hNB) R n e t l u₀ = 0)
    (c0 : c ≠ 0) (Γ0 : Γ ≠ 0) (lowΓ : Γ ∈ lettersBefore (R + n + δ))
    (edge : -pairY hF hB hNF hNB (R + n + (R + l)) (R + n - u₀)
        - -pairY hF hB hNF hNB (s + R + u₀) (s - l) = (c : HField) * α * Γ) :
    α ∈ lettersBefore (R + n + δ) := by
  set N₀ := -pairY hF hB hNF hNB (s + R + u₀) (s - l) with hN₀
  set N₁ := -pairY hF hB hNF hNB (R + n + (R + l)) (R + n - u₀) with hN₁
  have δ0 : 0 < δ := by omega
  have ent : ∀ i j, i ≤ N → j ≤ N →
      pairY hF hB hNF hNB i j = kernelEntry hF hNF i j - kernelEntry hB hNB i j := by
    intro i j hi hj
    have i1 : i < N + 1 := by omega
    have j1 : j < N + 1 := by omega
    rw [pairY, ent_of_lt _ i1 j1]
    rfl
  -- no letter beyond the span
  have far : ∀ (y : ℕ+), N < (y : ℕ) → ∀ i j, i ≤ N → j ≤ N →
      dh y (-pairY hF hB hNF hNB i j) = 0 := by
    intro y hy i j hi hj
    rw [ent i j hi hj, dh_neg, dh_sub, dh_kernelEntry_far hF hNF hNF' y hy hi hj,
      dh_kernelEntry_far hB hNB hNB' y hy hi hj, sub_self, neg_zero]
  have far₀ : ∀ y : ℕ+, N < (y : ℕ) → dh y N₀ = 0 := fun y hy =>
    far y hy _ _ (by omega) (by omega)
  have far₁ : ∀ y : ℕ+, N < (y : ℕ) → dh y N₁ = 0 := fun y hy =>
    far y hy _ _ (by omega) (by omega)
  -- the other node
  have other : ∀ y : ℕ+, R + n + δ ≤ (y : ℕ) → dh y N₁ = 0 := by
    intro y hy
    by_cases yN : N < (y : ℕ)
    · exact far₁ y yN
    obtain ⟨t, ht⟩ : ∃ t, (y : ℕ) = R + n + t := ⟨y - (R + n), by omega⟩
    have e' : y = ⟨R + n + t, by omega⟩ := PNat.coe_injective ht
    rw [e', hN₁]
    refine (dh_neg _ _).trans (neg_eq_zero.2 ?_)
    exact weighted_node_vanish hF hB hNF hNB unit (x := R + l) (z := R + n) (δ := δ)
      (by omega) (by omega) (by omega) (by omega) reach headF.cutz headF.cutz' (by omega)
      (by omega) topz (by omega) transfer
  -- the directional derivatives of the selected node
  set D : ℕ → HField := fun t => if h : 0 < t then dh ⟨t, h⟩ (N₁ - N₀) else 0 with hD
  have Dpos : ∀ y : ℕ+, D y = dh y (N₁ - N₀) := fun y => by
    rw [hD]
    exact dite_eq_left y.pos
  have dir : ∀ y, R + n + δ ≤ y →
      ∑ t ∈ Ico y (N + 1), coeff (t - y) (wS hF)⁻¹ * D t = 0 := by
    intro y hy
    by_cases yN : N < y
    · rw [Ico_eq_empty (by omega), sum_empty]
    have y0 : 0 < y := by omega
    set p : ℕ+ := ⟨y, y0⟩ with hp
    have pv : (p : ℕ) = y := rfl
    have full : ∑ t ∈ Ico y (N + 1), coeff (t - y) (wS hF)⁻¹ * D t
        = nab hF N p (N₁ - N₀) := by
      unfold nab
      rw [sum_Ico_eq_sum_range]
      refine (sum_congr rfl fun k _ => ?_).trans
        (sum_subset (range_mono (show N + 1 - y ≤ N + 1 by omega)) fun k _ out => ?_)
      · rw [Nat.add_sub_cancel_left,
          show y + k = (nablaIndex p k : ℕ) from rfl, Dpos]
      · rw [mem_range] at out
        have big : N < (nablaIndex p k : ℕ) := by
          change N < y + k
          omega
        rw [dh_sub, far₁ _ big, far₀ _ big, sub_self, mul_zero]
    obtain ⟨t, ht⟩ : ∃ t, y = R + n + t := ⟨y - (R + n), by omega⟩
    have node₁ : nab hF N p N₁ = 0 := by
      unfold nab
      refine sum_eq_zero fun k _ => ?_
      rw [other (nablaIndex p k) (by change R + n + δ ≤ y + k; omega), mul_zero]
    have node₀ : nab hF N p N₀ = 0 := by
      have edge' := edge_interior hF hB hNF hNB hNF' hNB' unit small ns top
        (show R + n + t ≤ N by omega) p (pv.trans ht) reach headF headB turn
      have empty : phi (kernelEntry hF hNF) (pairY hF hB hNF hNB) R n e t u₀ l = 0 := by
        unfold phi
        rw [Icc_eq_empty (by omega), sum_empty]
      rw [empty, covering t (by omega) (by omega), sub_zero] at edge'
      have neg : nab hF N p N₀
          = -nab hF N p (pairY hF hB hNF hNB (s + R + u₀) (s - l)) := by
        unfold nab
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k _ => by rw [hN₀, dh_neg, mul_neg]
      rw [neg, edge', neg_zero]
    rw [full, nab_sub, node₁, node₀, sub_self]
  have vanish := triangular D (fun k => coeff k (wS hF)⁻¹)
    (by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        constantCoeff_wS, _root_.inv_one])
    (M := N + 1) (Y := R + n + δ) (fun t ht => by
      have t0 : 0 < t := by omega
      have big : N < ((⟨t, t0⟩ : ℕ+) : ℕ) := by
        change N < t
        omega
      refine (Dpos ⟨t, t0⟩).trans ?_
      refine (dh_sub _ _ _).trans ?_
      rw [far₁ _ big, far₀ _ big]
      exact sub_self _) dir
  intro y hy
  have zero : dh y (N₁ - N₀) = 0 := by
    rw [← Dpos]
    exact vanish y hy
  have cast0 : (c : HField) ≠ 0 := Nat.cast_ne_zero.2 c0
  have dc : dh y (c : HField) = 0 := by
    have : (c : HField) ∈ lettersBefore 0 := natCast_mem _ c
    exact this y (Nat.zero_le _)
  have h := congrArg (dh y) edge
  rw [zero, dh_mul, dh_mul, dc, lowΓ y hy] at h
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact (mul_eq_zero.1 h1).resolve_left cast0
  · exact absurd h1 Γ0

end SkewExistenceAyb.DescLoad
