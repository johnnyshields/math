/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Opened
import SkewExistenceAyb.Forces.Descent

/-!
# The closest spacing of `lem:whole-force` (`eq:two-forces`)

* `two_force`: with the two bottom levels at spacing `D`, the upper post row agrees with the slab
  and the bottom equation is that of one level.
* `upper_rows_two`: the upper descent stopped at the two bottom levels.

A nonzero column at or beyond `D` must come from a first item opening at zero: a later opening
has a genuine cut before `2z ≤ D`, which bounds the entire post row, including its earlier load.

**Differs from the paper's route.**  The upper difference and the shifted bottom difference are
identified by the derivatives in all `h_y`, `y ≥ D + z`; a long slab row then gives two first items
with equal turned inputs.  The upper difference is not separated by a second differentiation from
`D + a`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {A : Diagram} {N n : ℕ}

/-- The derivative of a force in a letter past its date. -/
private theorem dh_force (u : PowerSeries HField) {a : ℕ}
    (hu : ∀ k < a, coeff k u ∈ lettersBefore a)
    (ℓ : ℕ+) (hℓ : a ≤ (ℓ : ℕ)) (l : ℕ) :
    dh ℓ (postForce u a l)
      = if (ℓ : ℕ) ≤ a + l ∧ a + l - (ℓ : ℕ) < a then coeff (a + l - (ℓ : ℕ)) u else 0 := by
  have term : ∀ k ∈ range a, dh ℓ (hK (a + l - k) * coeff k u)
      = if k = a + l - (ℓ : ℕ) then (if (ℓ : ℕ) ≤ a + l then coeff k u else 0) else 0 := by
    intro k hk
    have ka := mem_range.1 hk
    rw [dh_mul, hu k ka ℓ hℓ, mul_zero, add_zero, dh_hK]
    have := ℓ.pos
    by_cases c : a + l - k = (ℓ : ℕ)
    · rw [ite_eq_left c, one_mul, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right c, zero_mul]
      split_ifs <;> first | rfl | omega
  rw [postForce, dh_sum, sum_congr rfl term, sum_ite_eq']
  simp only [mem_range]
  by_cases c : (ℓ : ℕ) ≤ a + l
  · simp only [c, true_and, ite_true]
  · simp only [c, false_and, ite_false, ite_self]

/-- A post row vanishing from column `b` on is constant in the letters from `b` on. -/
private theorem dh_row_eq_zero (W : WeakMask n) (u : PowerSeries HField) (w : Fin (n + 1))
    (η : HField) {b : ℕ} (e : ∀ y : Fin (n + 1), b ≤ y.val → postRow u W.inverse w η y = 0)
    (ℓ : ℕ+) (hℓ : b ≤ (ℓ : ℕ)) (hu : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0) (hη : dh ℓ η = 0)
    (y : Fin (n + 1)) : dh ℓ (postRow u W.inverse w η y) = 0 := by
  rw [dh_etaRow W.isPaddedInverse u w η ℓ hu hη, neg_eq_zero]
  refine sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun p _ => ?_, zero_mul]
  rw [toep_X_pow]
  split_ifs with c
  · rw [e p (by omega), zero_mul]
  · rw [mul_zero]

/-- An opening strictly after zero has a true cut before `2z`. A row reaching that far
therefore uses the unshifted alignment in `Opened`. -/
private theorem aligned_of_long_row (hA : IsConnectedSkew A) {s z δ : ℕ}
    (s0 : 0 < s) (before : IsCut A (s - 1)) (after : IsCut A (s + n))
    (w y : Fin (n + 1)) (η : HField) (far : 2 * z ≤ y.val)
    (opened : Opened A s n z δ w.val)
    (live : postRow (uS hA) (gapMask hA s0 before after).inverse w η y ≠ 0) :
    AlignedBefore A s n (z + δ) w.val := by
  obtain ⟨g, -, -, -, aligned, ends⟩ := opened
  rcases ends with rfl | ⟨k, wk, kz, kn, cut⟩
  · simpa using aligned
  · exfalso
    apply live
    rw [← stopPostRow_eq]
    have stop := gapMask_stopFrom_lt hA s0 before after w ⟨k, by omega⟩
      (Fin.le_def.2 wk) kz cut
    exact stopPostRow_eq_zero _ _ _ _ _ (Fin.lt_def.2 (lt_of_lt_of_le stop far))

/-- **The closest spacing** (`eq:two-forces`).  Rows `1`, `2`, `3` are those of the bottom gap,
the slab and the next gap; the bottom gap ends before `D`, the other two before `D + z`. -/
theorem two_force (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ s₃ n z δ D : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂) (s₃0 : 0 < s₃)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n))
    (cut₃₀ : IsCut A (s₃ - 1)) (cut₃₁ : IsCut A (s₃ + n))
    (g₂ : s₂ + n < N) (g₃ : s₃ + n < N)
    (z0 : 0 < z) (before : IsCut A (z - 1)) (δz : δ < z) (zD : 2 * z ≤ D)
    (w : Fin (n + 1)) (wz : w.val < z) (η : HField) (hη : η ∈ lettersBefore (z + δ))
    (γ : HField) (γ0 : γ ≠ 0) (hγ : γ ∈ lettersBefore (D + z))
    (hu : ∀ k < D + z, coeff k (uS hA) ∈ lettersBefore (D + z))
    (short₁ : ∀ l : Fin (n + 1), D ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l = 0)
    (short₂ : ∀ l : Fin (n + 1), D + z ≤ l.val →
      postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l = 0)
    (short₃ : ∀ l : Fin (n + 1), D + z ≤ l.val →
      postRow (uS hA) (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η l = 0)
    (low : ∀ l, postRow (uS hA) (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η l
      - postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l ∈ lettersBefore (D + z))
    (al₂ : Opened A s₂ n z δ w.val) (al₃ : Opened A s₃ n z δ w.val)
    (eq : ∑ l : Fin (n + 1), (postRow (uS hA) (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η l
          - postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l)
            * postForce (uS hA) (D + z) l.val
        + γ * ∑ l : Fin (n + 1), (postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l
          - postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l)
            * postForce (uS hA) z l.val = 0) :
    postRow (uS hA) (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η
        = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η
      ∧ ∑ l : Fin (n + 1), (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l
          - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l)
            * postForce (uS hA) z l.val = 0 := by
  classical
  set u := uS hA with hu_def
  set H₁ : Fin (n + 1) → HField :=
    fun y => postRow u (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y with hH₁
  set H₂ : Fin (n + 1) → HField :=
    fun y => postRow u (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y with hH₂
  set H₃ : Fin (n + 1) → HField :=
    fun y => postRow u (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η y with hH₃
  change H₃ = H₂ ∧ ∑ l : Fin (n + 1), (H₂ l - H₁ l) * postForce u z l.val = 0
  change ∑ l : Fin (n + 1), (H₃ l - H₂ l) * postForce u (D + z) l.val
    + γ * ∑ l : Fin (n + 1), (H₁ l - H₂ l) * postForce u z l.val = 0 at eq
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  have huz : ∀ k < z, coeff k u ∈ lettersBefore z := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  set Bn : ℕ → HField := fun k => if h : k < n + 1 then H₁ ⟨k, h⟩ - H₂ ⟨k, h⟩ else 0 with hBn
  have Bn_far : ∀ k, D + z ≤ k → Bn k = 0 := by
    intro k hk
    simp only [hBn]
    split_ifs with h
    · rw [show H₁ ⟨k, h⟩ = 0 from short₁ _ (by change D ≤ k; omega),
        show H₂ ⟨k, h⟩ = 0 from short₂ _ hk, sub_zero]
    · rfl
  -- the upper difference is minus the shifted bottom difference
  have shift : ∀ y : Fin (n + 1), H₃ y - H₂ y + γ * Bn (D + y.val) = 0 := by
    intro y
    refine support_below_of_suffix (δ := 0) (z := n + 1) u0
      (fun y : Fin (n + 1) => H₃ y - H₂ y + γ * Bn (D + y.val))
      (fun l hl => absurd l.isLt (by omega)) (fun s _ _ => ?_) y (Nat.zero_le _)
    set ℓ : ℕ+ := ⟨D + z + s.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = D + z + s.val := rfl
    have invℓ : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 := fun k hk => inv k (by omega) ℓ (by omega)
    have ηℓ : dh ℓ η = 0 := hη ℓ (by omega)
    have d₁ : ∀ y, dh ℓ (H₁ y) = 0 := dh_row_eq_zero (gapMask hA s₁0 cut₁₀ cut₁₁) u w η
      (b := D) short₁ ℓ (by omega) invℓ ηℓ
    have d₂ : ∀ y, dh ℓ (H₂ y) = 0 := dh_row_eq_zero (gapMask hA s₂0 cut₂₀ cut₂₁) u w η
      short₂ ℓ (by omega) invℓ ηℓ
    have d := congrArg (dh ℓ) eq
    have du : ∀ y : Fin (n + 1), dh ℓ ((H₃ y - H₂ y) * postForce u (D + z) y.val)
        = (H₃ y - H₂ y) * (if s ≤ y then coeff (y.val - s.val) u else 0) := by
      intro y
      rw [dh_mul, low y ℓ (by omega), zero_mul, zero_add, dh_force u hu ℓ (by omega)]
      by_cases c : s ≤ y
      · have c' : s.val ≤ y.val := Fin.le_def.1 c
        rw [ite_eq_left c]
        by_cases far : y.val < D + z
        · rw [ite_eq_left (by omega), show D + z + y.val - (ℓ : ℕ) = y.val - s.val by omega]
        · rw [show H₃ y = 0 from short₃ y (by omega), show H₂ y = 0 from short₂ y (by omega),
            sub_zero, zero_mul, zero_mul]
      · have c' : ¬s.val ≤ y.val := c
        rw [ite_eq_right c, ite_eq_right (by omega)]
    have dl : ∀ l : Fin (n + 1), dh ℓ ((H₁ l - H₂ l) * postForce u z l.val)
        = Bn l.val * (if D + s.val ≤ l.val then coeff (l.val - D - s.val) u else 0) := by
      intro l
      have e : Bn l.val = H₁ l - H₂ l := by
        simp only [hBn, l.isLt, dite_true]
      have dB : dh ℓ (H₁ l - H₂ l) = 0 := by
        rw [sub_eq_add_neg, dh_add, dh_neg, d₁, d₂, neg_zero, add_zero]
      rw [dh_mul, dB, zero_mul, zero_add, dh_force u huz ℓ (by omega), e]
      by_cases c : D + s.val ≤ l.val
      · rw [ite_eq_left c]
        by_cases far : l.val < D + z
        · rw [ite_eq_left (by omega), show z + l.val - (ℓ : ℕ) = l.val - D - s.val by omega]
        · rw [← e, Bn_far _ (by omega), zero_mul, zero_mul]
      · rw [ite_eq_right c, ite_eq_right (by omega)]
    have dγ : dh ℓ γ = 0 := hγ ℓ (by omega)
    rw [dh_add, dh_mul, dγ, zero_mul, zero_add, dh_sum, dh_sum, dh_zero,
      sum_congr rfl fun y _ => du y, sum_congr rfl fun l _ => dl l] at d
    -- shift the bottom sum down by `D`
    set c : ℕ → HField := fun y => if s.val ≤ y then coeff (y - s.val) u else 0 with hc
    have low_sum : ∑ l : Fin (n + 1), Bn l.val
          * (if D + s.val ≤ l.val then coeff (l.val - D - s.val) u else 0)
        = ∑ y : Fin (n + 1), Bn (D + y.val) * c y.val := by
      rw [Fin.sum_univ_eq_sum_range (fun l => Bn l
          * (if D + s.val ≤ l then coeff (l - D - s.val) u else 0)),
        Fin.sum_univ_eq_sum_range (fun y => Bn (D + y) * c y),
        sum_subset (range_mono (show n + 1 ≤ D + (n + 1) by omega)) fun l _ hl => by
          rw [show Bn l = 0 by
            simp only [hBn]
            rw [dite_eq_right (by rwa [mem_range] at hl)], zero_mul],
        sum_range_add, sum_eq_zero fun l hl => by
          rw [ite_eq_right (by have := mem_range.1 hl; omega), mul_zero], zero_add]
      refine sum_congr rfl fun y _ => ?_
      simp only [hc]
      by_cases q : s.val ≤ y
      · rw [ite_eq_left (by omega), ite_eq_left q, show D + y - D - s.val = y - s.val by omega]
      · rw [ite_eq_right (by omega), ite_eq_right q]
    rw [low_sum, mul_sum, ← sum_add_distrib] at d
    refine Eq.trans (sum_congr rfl fun y _ => ?_) d
    have e : (if s ≤ y then coeff (y.val - s.val) u else 0) = c y.val := rfl
    rw [e]
    ring
  have upper_far : ∀ y : Fin (n + 1), z ≤ y.val → H₃ y = H₂ y := by
    intro y hy
    have h := shift y
    rw [Bn_far _ (by omega), mul_zero, add_zero] at h
    exact sub_eq_zero.1 h
  -- the slab row ends before `D`
  have slab_short : ∀ l : Fin (n + 1), D ≤ l.val → H₂ l = 0 := by
    intro l hl
    by_contra ne
    obtain ⟨M, hM, max⟩ := (univ.filter fun y : Fin (n + 1) =>
        D ≤ y.val ∧ H₂ y ≠ 0).exists_max_image
      (fun y => y.val) ⟨l, mem_filter.2 ⟨mem_univ _, hl, ne⟩⟩
    obtain ⟨-, MD, M2⟩ := mem_filter.1 hM
    have past₂ : ∀ y : Fin (n + 1), M.val < y.val → H₂ y = 0 := fun y hy => by
      by_contra c
      have := max y (mem_filter.2 ⟨mem_univ _, by omega, c⟩)
      omega
    have equalM : H₃ M = H₂ M := upper_far M (by omega)
    have M3 : H₃ M ≠ 0 := equalM ▸ M2
    have past₃ : ∀ y : Fin (n + 1), M.val < y.val → H₃ y = 0 := fun y hy => by
      rw [upper_far y (by omega), past₂ y hy]
    have Mn : M.val ≤ n := Nat.lt_succ_iff.1 M.isLt
    have a₂ := aligned_of_long_row hA s₂0 cut₂₀ cut₂₁ w M η (by omega) al₂ M2
    have a₃ := aligned_of_long_row hA s₃0 cut₃₀ cut₃₁ w M η (by omega) al₃ M3
    obtain ⟨_, rfl, D₂, I₂, R₂, ν₂, ν₂0, -, ν₂low, R₂low, -, zero₂, row₂, at₂⟩ :=
      long_first_item hA hN s₂0 cut₂₀ cut₂₁ g₂ z0 before w wz η hη M (by omega) a₂ M2 past₂
    obtain ⟨_, rfl, D₃, I₃, R₃, ν₃, ν₃0, -, ν₃low, R₃low, -, zero₃, row₃, at₃⟩ :=
      long_first_item hA hN s₃0 cut₃₀ cut₃₁ g₃ z0 before w wz η hη M (by omega) a₃ M3 past₃
    rw [← hu_def] at row₂ at₂ row₃ at₃
    have γlow : ∀ {D : Diagram} (hD : IsConnectedSkew D) {K : ℕ}, span D = K → 0 < K →
        chi hD - hK K ∈ lettersBefore K := by
      intro D hD K sp K0 b hb
      rw [sub_eq_add_neg, dh_add, dh_neg, dh_chi hD (by omega), dh_hK, sp]
      by_cases e : (b : ℕ) = K
      · rw [ite_eq_left e, ite_eq_left e.symm, add_neg_cancel]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero, add_zero]
    have borders : ν₂ / chi I₂.connected = ν₃ / chi I₃.connected := by
      rw [← at₂, ← at₃]
      exact equalM.symm
    set K := M.val with hKv
    have K0 : 0 < K := by omega
    set ℓ : ℕ+ := ⟨K, K0⟩ with hℓ
    have hℓv : (ℓ : ℕ) = K := rfl
    have sp₂ : span D₂ = K := I₂.span_eq
    have sp₃ : span D₃ = K := I₃.span_eq
    set χ := chi I₂.connected with hχ
    have χ0 : χ ≠ 0 := chi_ne_zero _
    have dlow : ∀ x ∈ lettersBefore K, dh ℓ x = 0 := fun x hx => hx ℓ (by omega)
    have eqs : χ = chi I₃.connected ∧ ν₂ = ν₃ := by
      have e : ν₂ / (hK ℓ + (χ - hK K)) - ν₃ / (hK ℓ + (chi I₃.connected - hK K)) = 0 := by
        rw [hℓv, add_sub_cancel, add_sub_cancel]
        exact sub_eq_zero.2 borders
      have := (borders_separate ℓ ν₂ ν₃ _ _ 0 (dlow _ ν₂low) (dlow _ ν₃low)
        (dlow _ (γlow I₂.connected sp₂ K0)) (dlow _ (γlow I₃.connected sp₃ K0)) (dh_zero ℓ) e).2
      rcases this with ⟨p, q⟩ | ⟨-, q, -⟩
      · exact ⟨sub_left_injective p, q⟩
      · exact absurd q ν₂0
    obtain ⟨χe, νe⟩ := eqs
    subst νe
    have tlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j,
        uA (isConnectedSkew_rotate hD) j ∈ lettersBefore K := by
      intro D hD sp j b hb
      exact dh_uA _ (by rw [span_rotate]; omega) j
    -- the turned inputs agree through `M - z`
    have near : ∀ j ≤ M.val - z, uA (isConnectedSkew_rotate I₂.connected) j
        = uA (isConnectedSkew_rotate I₃.connected) j := by
      intro j hj
      set y : Fin (n + 1) := ⟨M.val - j, by omega⟩ with hy
      have yv : y.val = M.val - j := rfl
      have far := upper_far y (by omega)
      have a : H₂ y = R₂ y + ν₂ * (uA (isConnectedSkew_rotate I₂.connected) j / χ) := by
        change postRow u (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y = _
        rw [row₂ y, zero₂ y, ite_eq_left (show y.val ≤ M.val by omega),
          show M.val - y.val = j by omega]
      have b : H₃ y = R₃ y + ν₂ * (uA (isConnectedSkew_rotate I₃.connected) j / χ) := by
        change postRow u (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η y = _
        rw [row₃ y, zero₃ y, ite_eq_left (show y.val ≤ M.val by omega),
          show M.val - y.val = j by omega, ← χe]
      set t₂ := uA (isConnectedSkew_rotate I₂.connected) j with ht₂
      set t₃ := uA (isConnectedSkew_rotate I₃.connected) j with ht₃
      have e : χ * (R₃ y - R₂ y) + ν₂ * (t₃ - t₂) = 0 := by
        rw [a, b] at far
        field_simp at far
        linear_combination far
      have d := congrArg (dh ℓ) e
      have dχ : dh ℓ χ = 1 := by
        rw [dh_chi I₂.connected (by omega), ite_eq_left (by omega)]
      have dR : dh ℓ (R₃ y - R₂ y) = 0 := dlow _ (sub_mem (R₃low _) (R₂low _))
      have dt : dh ℓ (t₃ - t₂) = 0 :=
        dlow _ (sub_mem (tlow I₃.connected sp₃ j) (tlow I₂.connected sp₂ j))
      rw [dh_add, dh_mul, dh_mul, dχ, dR, dlow _ ν₂low, dt, dh_zero, one_mul, mul_zero,
        add_zero, zero_mul, mul_zero, add_zero, add_zero] at d
      rw [d, mul_zero, zero_add] at e
      exact (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ν₂0)).symm
    have sch : cellSchur D₂ = cellSchur D₃ :=
      cellSchur_eq_of_chi_eq I₂.connected I₃.connected (sp₂.trans sp₃.symm) χe
    -- `eq:half`
    have all : ∀ j, uA (isConnectedSkew_rotate I₃.connected) j
        = uA (isConnectedSkew_rotate I₂.connected) j := by
      by_contra c
      push Not at c
      have ex : ∃ j, uA (isConnectedSkew_rotate I₂.connected) j
          ≠ uA (isConnectedSkew_rotate I₃.connected) j :=
        let ⟨j, h⟩ := c
        ⟨j, h.symm⟩
      set τ := Nat.find ex with hτ
      have τd : uA (isConnectedSkew_rotate I₂.connected) τ
          ≠ uA (isConnectedSkew_rotate I₃.connected) τ := Nat.find_spec ex
      have τbig : M.val - z < τ := by
        by_contra q
        exact τd (near τ (by omega))
      have low' : ∀ i < τ, uA (isConnectedSkew_rotate I₂.connected) i
          = uA (isConnectedSkew_rotate I₃.connected) i :=
        fun i hi => not_not.1 (Nat.find_min ex hi)
      have ne : ¬IsTranslate (rotate D₂) (rotate D₃) := by
        rintro ⟨v, hv⟩
        exact τd (congrFun (CenterWitness.uA_translate (isConnectedSkew_rotate I₂.connected)
          (isConnectedSkew_rotate I₃.connected) v hv) τ)
      have half := eq_half (isConnectedSkew_rotate I₂.connected)
        (isConnectedSkew_rotate I₃.connected)
        (by rw [cellSchur_rotate, cellSchur_rotate, sch]) ne (show 0 < τ by omega) low' τd
      rw [span_rotate, sp₂] at half
      omega
    have equal : H₂ = H₃ :=
      rows_eq_of_equal_items hA hN s₂0 s₃0 cut₂₀ cut₂₁ cut₃₀ cut₃₁ g₂ g₃
        I₂ I₃ K0 Mn all w η (by omega)
    have h := shift ⟨M.val - D, by omega⟩
    rw [← equal, sub_self, zero_add, show D + (M.val - D) = M.val by omega] at h
    have B0 := (mul_eq_zero.1 h).resolve_left γ0
    simp only [hBn] at B0
    rw [dite_eq_left (show M.val < n + 1 from M.isLt)] at B0
    have h1 : H₁ M = 0 := short₁ M MD
    have h2 : H₁ M - H₂ M = 0 := B0
    rw [h1, zero_sub, neg_eq_zero] at h2
    exact M2 h2
  have upper : H₃ = H₂ := by
    funext y
    have h := shift y
    have B0 : Bn (D + y.val) = 0 := by
      simp only [hBn]
      split_ifs with q
      · rw [show H₁ ⟨D + y.val, q⟩ = 0 from short₁ _ (Nat.le_add_right _ _),
          show H₂ ⟨D + y.val, q⟩ = 0 from slab_short _ (Nat.le_add_right _ _), sub_zero]
      · rfl
    rw [B0, mul_zero, add_zero] at h
    exact sub_eq_zero.1 h
  refine ⟨upper, ?_⟩
  rw [upper] at eq
  simp only [sub_self, zero_mul, sum_const_zero, zero_add] at eq
  have h := (mul_eq_zero.1 eq).resolve_left γ0
  have e : ∀ l : Fin (n + 1), (H₂ l - H₁ l) * postForce u z l.val
      = -((H₁ l - H₂ l) * postForce u z l.val) := fun l => by ring
  rw [sum_congr rfl fun l _ => e l, sum_neg_distrib, h, neg_zero]

/-- **The upper descent above the two bottom levels**: the levels above `j + 1` have vanishing
rows, and one equation in the levels `j` and `j + 1` remains. -/
theorem upper_rows_two {m j k : ℕ} (hjk : j + 1 ≤ k) (c : ℕ → HField) (date : ℕ → ℕ)
    (u : PowerSeries HField) (R : ℕ → Fin m → HField) (u0 : coeff 0 u = 1)
    (hu : ∀ h, j ≤ h → h ≤ k → ∀ t < date h, coeff t u ∈ lettersBefore (date h))
    (c0 : ∀ h, j ≤ h → h ≤ k → c h ≠ 0) (pos : ∀ h, j ≤ h → h ≤ k → 0 < date h)
    (hc : ∀ h i, j < i → i ≤ k → j ≤ h → h ≤ i → c h / c i ∈ lettersBefore (date i))
    (hR : ∀ h i, j < i → i ≤ k → j ≤ h → h ≤ i → ∀ l, R h l ∈ lettersBefore (date i))
    (mono : ∀ h i, j ≤ h → h ≤ i → i ≤ k → date h ≤ date i)
    (gap : ∀ h i, j ≤ h → h < i → j + 1 < i → i ≤ k → date h + m ≤ date i)
    (top : ∑ h ∈ Icc j k, c h / c k * ∑ l, R h l * postForce u (date h) l.val = 0) :
    (∀ i, j + 1 < i → i ≤ k → R i = 0) ∧
      (∑ l, R (j + 1) l * postForce u (date (j + 1)) l.val)
        + c j / c (j + 1) * ∑ l, R j l * postForce u (date j) l.val = 0 := by
  induction k, hjk using Nat.le_induction with
  | base =>
    refine ⟨fun i h1 h2 => by omega, ?_⟩
    rw [sum_Icc_succ_top (by omega), Icc_self, sum_singleton,
      div_self (c0 (j + 1) (by omega) le_rfl), one_mul] at top
    rwa [add_comm]
  | succ k hjk ih =>
    have zero : R (k + 1) = 0 := by
      refine level_step (Icc j (k + 1)) (k + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩) date
        (pos _ (by omega) le_rfl) (fun _ => u) (fun h => c h / c (k + 1)) R u0
        (fun h hh t ht => ?_) (fun h hh => ?_) ?_ (fun h hh => ?_) (fun h hh hne => ?_) top
      · rw [mem_Icc] at hh
        exact lettersBefore_mono (mono h (k + 1) hh.1 hh.2 le_rfl) (hu h hh.1 hh.2 t ht)
      · rw [mem_Icc] at hh
        exact hc h (k + 1) (by omega) le_rfl hh.1 hh.2
      · exact div_ne_zero (c0 _ (by omega) le_rfl) (c0 _ (by omega) le_rfl)
      · rw [mem_Icc] at hh
        exact hR h (k + 1) (by omega) le_rfl hh.1 hh.2
      · rw [mem_Icc] at hh
        exact gap h (k + 1) hh.1 (lt_of_le_of_ne hh.2 hne) (by omega) le_rfl
    have ck : c k ≠ 0 := c0 k (by omega) (by omega)
    have ck1 : c (k + 1) ≠ 0 := c0 _ (by omega) le_rfl
    have top' : ∑ h ∈ Icc j k, c h / c k * ∑ l, R h l * postForce u (date h) l.val = 0 := by
      rw [sum_Icc_succ_top (by omega), zero] at top
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, add_zero] at top
      have e : ∑ h ∈ Icc j k, c h / c (k + 1) * ∑ l, R h l * postForce u (date h) l.val
          = c k / c (k + 1)
            * ∑ h ∈ Icc j k, c h / c k * ∑ l, R h l * postForce u (date h) l.val := by
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [← mul_assoc]
        congr 1
        field_simp
      rw [e] at top
      exact (mul_eq_zero.1 top).resolve_left (div_ne_zero ck ck1)
    obtain ⟨above, bottom⟩ := ih (fun h h1 h2 => hu h h1 (by omega))
      (fun h h1 h2 => c0 h h1 (by omega))
      (fun h h1 h2 => pos h h1 (by omega)) (fun h i a b d e => hc h i a (by omega) d e)
      (fun h i a b d e => hR h i a (by omega) d e) (fun h i a b d => mono h i a b (by omega))
      (fun h i a b d e => gap h i a b d (by omega)) top'
    refine ⟨fun i h1 h2 => ?_, bottom⟩
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e]; exact zero
    · exact above i h1 (by omega)

private def shortX (i : ℕ) : ℤ := if i = 3 ∨ i = 5 ∨ i = 9 ∨ i = 11 then 1 else 0
private def shortY (i : ℕ) : ℤ := if i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 8 then 1 else 0

private theorem shortWord : ClosedWord 11 shortX shortY := by
  refine ⟨by decide, by decide, by decide, fun i _ _ => ?_, fun i hi => ?_, by decide⟩
  · unfold shortX shortY
    split_ifs <;> simp
  · exact (show ∀ i : Fin 11, 0 < wordHeight shortX shortY i by decide) ⟨i, hi⟩

/-- The short branch of `eq:two-forces` can have genuinely different rows zero and a nonzero
incoming row-zero difference. A preceding seat changes the force reaching the common later
item; the compensation, not agreement before the opening, removes this load. -/
example :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (before₂ : IsCut A (3 - 1)) (after₂ : IsCut A (3 + 2))
      (before₃ : IsCut A (7 - 1)) (after₃ : IsCut A (7 + 2)),
      let W₂ := gapMask hA (by decide : 0 < 3) before₂ after₂
      let W₃ := gapMask hA (by decide : 0 < 7) before₃ after₃
      let u := uS hA
      let η := -(hK 2 / hK 1)
      let ψ := (W₃.inverse - W₂.inverse) *ᵥ fun l => postForce u 6 l.val
      W₂.inverse 0 ≠ W₃.inverse 0 ∧ ψ 0 ≠ 0 ∧ ψ 1 / ψ 0 = η ∧
        postRow u W₂.inverse 1 0 ≠ postRow u W₃.inverse 1 0 ∧
        postRow u W₂.inverse 1 η = postRow u W₃.inverse 1 η := by
  obtain ⟨A, hA, hN, labels, -⟩ := exists_connectedSkew_of_closedWord shortWord
  have X (i : ℕ) (hi : i ≤ 11) :
      i ∈ boundaryX A ↔ i = 3 ∨ i = 5 ∨ i = 9 ∨ i = 11 := by
    simp [boundaryX, hN, (labels i hi).1, shortX, show i < 12 by omega]
    tauto
  have Y (i : ℕ) (hi : i ≤ 11) :
      i ∈ boundaryY A ↔ i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 8 := by
    simp [boundaryY, hN, (labels i hi).2, shortY, show i < 12 by omega]
    tauto
  have cut (i : ℕ) (hi : i < 11) (H : wordHeight shortX shortY i = 1) : IsCut A i := by
    refine ⟨hN.symm ▸ hi, ?_⟩
    change wordHeight (wordX A) (wordY A) i = 1
    rw [← H]
    refine sum_congr rfl fun x hx => ?_
    have h := labels x (by have := mem_range.1 hx; omega)
    rw [h.1, h.2]
  have b₂ := cut 2 (by decide) (by decide)
  have e₂ := cut 5 (by decide) (by decide)
  have b₃ := cut 6 (by decide) (by decide)
  have e₃ := cut 9 (by decide) (by decide)
  have b := cut 1 (by decide) (by decide)
  let W₂ := gapMask (n := 2) hA (s := 3) (by decide) b₂ e₂
  let W₃ := gapMask (n := 2) hA (s := 7) (by decide) b₃ e₃
  let u := uS hA
  let η := -(hK 2 / hK 1)
  have U0 : coeff 0 u = 1 := by
    change coeff 0 (uS hA) = 1
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have U1 : coeff 1 u = 0 := by
    change coeff 1 (uS hA) = 0
    rw [uS, PowerSeries.coeff_mk]
    apply (isInput_uA hA).support
    rw [Y 1 (by decide)]
    decide
  have Uinv0 : coeff 0 u⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, U0, inv_one]
  have Uinv1 : coeff 1 u⁻¹ = 0 := by
    have uc : PowerSeries.constantCoeff u = 1 := by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have e := congrArg (coeff 1) (PowerSeries.mul_inv_cancel u (uc.trans_ne one_ne_zero))
    rw [PowerSeries.coeff_one_mul, uc, U1, mul_one, zero_mul, zero_add,
      PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at e
    exact e
  have hz (i : ℕ+) : hK i ≠ 0 := by
    intro zero
    have e := dh_hK i i
    rw [zero, dh_zero, ite_eq_left rfl] at e
    exact zero_ne_one e
  have nz₁ : hK 1 ≠ 0 := hz 1
  have η0 : η ≠ 0 := neg_ne_zero.mpr (div_ne_zero (hz 2) nz₁)
  have sY₂ (i : Fin 3) : i ∈ W₂.S ↔ i = 0 ∨ i = 1 := by
    change i ∈ gapS A 3 2 ↔ _
    rw [gapS, mem_filter, Y _ (by have := i.isLt; omega)]
    simp only [mem_univ, true_and, Fin.ext_iff]
    change (3 + i.val = 0 ∨ 3 + i.val = 3 ∨ 3 + i.val = 4 ∨ 3 + i.val = 8) ↔
      i.val = 0 ∨ i.val = 1
    have := i.isLt
    omega
  have sY₃ (i : Fin 3) : i ∈ W₃.S ↔ i = 1 := by
    change i ∈ gapS A 7 2 ↔ _
    rw [gapS, mem_filter, Y _ (by have := i.isLt; omega)]
    simp only [mem_univ, true_and, Fin.ext_iff]
    change (7 + i.val = 0 ∨ 7 + i.val = 3 ∨ 7 + i.val = 4 ∨ 7 + i.val = 8) ↔ i.val = 1
    have := i.isLt
    omega
  have sX₂ (i : Fin 3) : i ∈ W₂.P ↔ i = 0 ∨ i = 2 := by
    change i ∈ gapP A 3 2 ↔ _
    rw [gapP, mem_filter, X _ (by have := i.isLt; omega)]
    simp only [mem_univ, true_and, Fin.ext_iff]
    change (3 + i.val = 3 ∨ 3 + i.val = 5 ∨ 3 + i.val = 9 ∨ 3 + i.val = 11) ↔
      i.val = 0 ∨ i.val = 2
    have := i.isLt
    omega
  have sX₃ (i : Fin 3) : i ∈ W₃.P ↔ i = 2 := by
    change i ∈ gapP A 7 2 ↔ _
    rw [gapP, mem_filter, X _ (by have := i.isLt; omega)]
    simp only [mem_univ, true_and, Fin.ext_iff]
    change (7 + i.val = 3 ∨ 7 + i.val = 5 ∨ 7 + i.val = 9 ∨ 7 + i.val = 11) ↔ i.val = 2
    have := i.isLt
    omega
  have T00 : heatSquare 2 0 0 = 1 := by
    change algebraMap Lambda HField (hh 0) = 1
    rw [hh, ite_eq_right (by decide : ¬ (0 : ℤ) < 0), Int.toNat_zero, hPos_zero, map_one]
  have T20 : heatSquare 2 2 0 = hK 2 := rfl
  have T21 : heatSquare 2 2 1 = hK 1 := rfl
  have L₂2 (j : Fin 3) : W₂.inverse 2 j = 0 := by
    by_contra h
    exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1))
      ((sY₂ 2).1 (W₂.isPaddedInverse.support 2 j h).1)
  have L₃0 (j : Fin 3) : W₃.inverse 0 j = 0 := by
    by_contra h
    exact (by decide : (0 : Fin 3) ≠ 1) ((sY₃ 0).1 (W₃.isPaddedInverse.support 0 j h).1)
  have L₃2 (j : Fin 3) : W₃.inverse 2 j = 0 := by
    by_contra h
    exact (by decide : (2 : Fin 3) ≠ 1) ((sY₃ 2).1 (W₃.isPaddedInverse.support 2 j h).1)
  have L₂0 (j : Fin 3) : W₂.inverse 0 j = if j = 0 then 1 else 0 := by
    by_cases hj : j ∈ W₂.P
    · have h := W₂.isPaddedInverse.right 0 ((sX₂ 0).2 (Or.inl rfl)) j hj
      rw [mul_apply, Fin.sum_univ_three, T00, one_mul,
        heatSquare_lower 0 1 (by decide), heatSquare_lower 0 2 (by decide),
        zero_mul, zero_mul, add_zero, add_zero] at h
      by_cases e : j = 0
      · subst j
        rwa [ite_eq_left rfl] at h ⊢
      · rw [ite_eq_right e]
        rwa [ite_eq_right (Ne.symm e)] at h
    · rw [ite_eq_right (fun h => hj ((sX₂ j).2 (Or.inl h)))]
      by_contra h
      exact hj (W₂.isPaddedInverse.support 0 j h).2
  have L₂1 (j : Fin 3) : W₂.inverse 1 j = (if j = 2 then (hK 1)⁻¹ else 0) +
      (if j = 0 then η else 0) := by
    by_cases hj : j ∈ W₂.P
    · have e := W₂.isPaddedInverse.right 2 ((sX₂ 2).2 (Or.inr rfl)) j hj
      rw [mul_apply, Fin.sum_univ_three, T20, T21, L₂0, L₂2, mul_zero, add_zero] at e
      rcases (sX₂ j).1 hj with rfl | rfl
      · have e' : hK 2 + hK 1 * W₂.inverse 1 0 = 0 := by simpa using e
        suffices eq : W₂.inverse 1 0 = η by simpa using eq
        dsimp only [η]
        apply (mul_left_cancel₀ nz₁)
        calc
          _ = -hK 2 := by linear_combination e'
          _ = hK 1 * -(hK 2 / hK 1) := by field_simp
      · have e' : hK 1 * W₂.inverse 1 2 = 1 := by simpa using e
        have eq := mul_left_cancel₀ nz₁ (e'.trans (mul_inv_cancel₀ nz₁).symm)
        simpa using eq
    · have none : W₂.inverse 1 j = 0 := by
        by_contra h
        exact hj (W₂.isPaddedInverse.support 1 j h).2
      rw [none, ite_eq_right (fun q => hj ((sX₂ j).2 (Or.inr q))),
        ite_eq_right (fun q => hj ((sX₂ j).2 (Or.inl q))), add_zero]
  have L₃1 (j : Fin 3) : W₃.inverse 1 j = if j = 2 then (hK 1)⁻¹ else 0 := by
    rcases eq_or_ne j 2 with rfl | hj
    · rw [ite_eq_left rfl]
      have e := W₃.isPaddedInverse.right 2 ((sX₃ 2).2 rfl) 2 ((sX₃ 2).2 rfl)
      rw [mul_apply, Fin.sum_univ_three, L₃0, L₃2, T21, mul_zero, mul_zero,
        zero_add, add_zero, ite_eq_left rfl] at e
      exact mul_left_cancel₀ nz₁ (e.trans (mul_inv_cancel₀ nz₁).symm)
    · rw [ite_eq_right hj]
      by_contra h
      exact hj ((sX₃ j).1 (W₃.isPaddedInverse.support 1 j h).2)
  have post (W : WeakMask 2) (r : HField) (j : Fin 3) :
      postRow u W.inverse 1 r j = W.inverse 1 j - r * W.inverse 0 j := by
    rw [postRow, mul_apply, Fin.sum_univ_three]
    change ((toep 2 u⁻¹) 1 0 * W.inverse 0 j + (toep 2 u⁻¹) 1 1 * W.inverse 1 j +
      (toep 2 u⁻¹) 1 2 * W.inverse 2 j) - r * W.inverse 0 j = _
    have uv : (toep 2 u⁻¹) 1 0 = 0 := Uinv1
    have ud : (toep 2 u⁻¹) 1 1 = 1 := Uinv0
    have uz : (toep 2 u⁻¹) 1 2 = 0 := rfl
    rw [uv, ud, uz, zero_mul, one_mul, zero_add, zero_mul, add_zero]
  have compensated : postRow u W₂.inverse 1 η = postRow u W₃.inverse 1 η := by
    funext j
    rw [post W₂, post W₃, L₂1, L₃1, L₂0, L₃0, mul_zero, sub_zero]
    split_ifs <;> ring
  have opened₂ : Opened A 3 2 2 1 1 := by
    refine ⟨1, le_rfl, le_rfl, Or.inr (cut 3 (by decide) (by decide)), ?_, ?_⟩
    · exact Or.inl ⟨1, by decide, by decide, by decide, e₂⟩
    · exact Or.inr ⟨2, by decide, by decide, le_rfl, e₂⟩
  have opened₃ : Opened A 7 2 2 1 1 := by
    refine ⟨1, le_rfl, le_rfl, Or.inr (cut 7 (by decide) (by decide)), ?_, ?_⟩
    · exact Or.inl ⟨1, by decide, by decide, by decide, e₃⟩
    · exact Or.inr ⟨2, by decide, by decide, le_rfl, e₃⟩
  have ulo : ∀ k < 6, coeff k u ∈ lettersBefore 6 :=
    unit_low_before hA (by decide) e₂
  have f0 : postForce u 6 0 ≠ 0 := by
    intro fa
    have test := dh_force u ulo (6 : ℕ+) (by decide) 0
    rw [fa, dh_zero, ite_eq_left (by decide)] at test
    change 0 = coeff 0 u at test
    rw [U0] at test
    exact zero_ne_one test
  let ψ := (W₃.inverse - W₂.inverse) *ᵥ fun l => postForce u 6 l.val
  have ψ₀ : ψ 0 = -postForce u 6 0 := by
    change ((W₃.inverse - W₂.inverse) *ᵥ fun l => postForce u 6 l.val) 0 = -postForce u 6 0
    rw [mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.sub_apply, L₂0, L₃0, ite_true,
      ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
      sub_self, zero_mul, add_zero, zero_sub, neg_mul, one_mul, Fin.val_zero]
  have ψ₁ : ψ 1 = η * ψ 0 := by
    rw [ψ₀]
    change ((W₃.inverse - W₂.inverse) *ᵥ fun l => postForce u 6 l.val) 1 = _
    rw [mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.sub_apply, L₂1, L₃1, ite_true,
      ite_eq_right (by decide : (0 : Fin 3) ≠ 2),
      ite_eq_right (by decide : (1 : Fin 3) ≠ 2), ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
      ite_eq_right (by decide : (2 : Fin 3) ≠ 0), zero_add, add_zero, zero_sub, sub_self,
      zero_mul, Fin.val_zero, neg_mul, mul_neg]
  have ψnz : ψ 0 ≠ 0 := ψ₀.trans_ne (neg_ne_zero.mpr f0)
  refine ⟨A, hA, b₂, e₂, b₃, e₃, ?_, ψnz, ?_, ?_, ?_⟩
  · intro e
    have h := congrFun e (0 : Fin 3)
    rw [L₂0, L₃0, ite_eq_left rfl] at h
    exact one_ne_zero h
  · change ψ 1 / ψ 0 = η
    rw [ψ₁, mul_div_cancel_right₀ _ ψnz]
  · intro eq
    have e := congrFun eq (0 : Fin 3)
    change postRow u W₂.inverse 1 0 0 = postRow u W₃.inverse 1 0 0 at e
    rw [post W₂, post W₃, L₂1, L₃1] at e
    exact η0 (by simpa using e)
  · have ηlo : η ∈ lettersBefore 3 := by
      exact neg_mem (div_mem (hK_mem_lettersBefore (by decide)) (hK_mem_lettersBefore (by decide)))
    have bound (j : Fin 3) : j.val < 4 := by have := j.isLt; omega
    have low (l : Fin 3) : postRow u W₃.inverse 1 η l - postRow u W₂.inverse 1 η l ∈
        lettersBefore 6 := by rw [compensated, sub_self]; exact zero_mem _
    have both := two_force (z := 2) (D := 4) (δ := 1) hA hN (by decide) (by decide) (by decide)
      b₃ e₃ b₂ e₂ b₃ e₃ (by decide) (by decide) (by decide) b (by decide) (by decide)
      1 (by decide) η ηlo 1 one_ne_zero (one_mem _) ulo
      (fun l h => (not_le.2 (bound l) h).elim)
      (fun l h => (not_le.2 (bound l) (by omega)).elim)
      (fun l h => (not_le.2 (bound l) (by omega)).elim)
      low opened₂ opened₃ (by
        change (∑ l, (postRow u W₃.inverse 1 η l - postRow u W₂.inverse 1 η l) *
          postForce u 6 l.val) + 1 * (∑ l, (postRow u W₃.inverse 1 η l -
          postRow u W₂.inverse 1 η l) * postForce u 2 l.val) = 0
        simp only [compensated, sub_self, zero_mul, sum_const_zero, mul_zero, add_zero])
    exact both.1.symm

end SkewExistenceAyb.Forces
