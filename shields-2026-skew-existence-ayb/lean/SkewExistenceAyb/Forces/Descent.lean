/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Lines
import SkewExistenceAyb.Forces.Rows

/-!
# `eq:force-functional` on the actual solutions, and the upper descent

* `continuation_eq`: the continuation of a series on a weak mask is the weak solve of its load.
* `postForce_line`: the load of a level is the sum of the translated earlier loads.
* `trunc_line`, `force_functional`: `eq:force-functional`, the normalized difference between the
  continuation of the level input and the translated continuations.
* `upper_rows`: the descent of `eq:all-forces` through the levels above the bottom one, ending in
  the scalar equation `B f = 0`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The continuation on a weak mask** is the weak solve of its load: if the series which agrees
with `v` below `a` and then carries `y`, supported on the inputs, has no heat at the tests, then
`y = -L f`. -/
theorem continuation_eq {L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S P : Finset (Fin (n + 1))} (h : IsPaddedInverse (heatSquare n) S P L)
    (v y : PowerSeries HField) (a : ℕ) (supp : ∀ x : Fin (n + 1), x ∉ S → coeff x.val y = 0)
    (test : ∀ p ∈ P, coeff (a + p.val)
      (hS * ((PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y)) = 0) :
    vec n y = -(L *ᵥ fun l => postForce v a l.val) := by
  set f : Fin (n + 1) → HField := fun l => postForce v a l.val with hf
  have heat : ∀ p ∈ P, (heatSquare n *ᵥ vec n y) p = -f p := by
    intro p hp
    have t := test p hp
    rw [mul_add, map_add, ← postForce_eq_coeff, mul_left_comm, add_comm a p.val,
      PowerSeries.coeff_X_pow_mul] at t
    rw [heatSquare_eq_toep, toep_mulVec_vec]
    exact eq_neg_of_add_eq_zero_right t
  have zero : vec n y + L *ᵥ f = 0 := by
    refine eq_zero_of_paddedInverse h _ (fun x hx => ?_) (fun p hp => ?_)
    · have : (L *ᵥ f) x = 0 := by
        change ∑ p, L x p * f p = 0
        exact sum_eq_zero fun p _ => by
          rw [show L x p = 0 from by_contra fun c => hx (h.support _ _ c).1, zero_mul]
      rw [Pi.add_apply, this, add_zero]
      exact supp x hx
    · have : (heatSquare n *ᵥ (L *ᵥ f)) p = f p := by
        rw [mulVec_mulVec]
        change ∑ q, (heatSquare n * L) p q * f q = f p
        rw [sum_eq_single p]
        · rw [h.right p hp p hp, ite_eq_left rfl, one_mul]
        · intro q _ hq
          by_cases hqP : q ∈ P
          · rw [h.right p hp q hqP, ite_eq_right hq.symm, zero_mul]
          · rw [show (heatSquare n * L) p q = 0 from by
              rw [mul_apply]
              exact sum_eq_zero fun x _ => by
                rw [show L x q = 0 from by_contra fun c => hqP (h.support _ _ c).2, mul_zero],
              zero_mul]
        · exact fun c => absurd (mem_univ _) c
      rw [mulVec_add, Pi.add_apply, heat p hp, this, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left zero

/-- The truncation of a level input along its line: the translates of the initial unit. -/
theorem trunc_line (s : Finset ℕ) (γ : ℕ → HField) (date : ℕ → ℕ) (a : ℕ)
    (le : ∀ h ∈ s, date h ≤ a) (u v : PowerSeries HField)
    (line : PowerSeries.X ^ a ∣
      v - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h)) :
    (PowerSeries.trunc a v : PowerSeries HField)
      = ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h)
          * (PowerSeries.trunc (date h) u : PowerSeries HField) := by
  ext k
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sum]
  have term : ∀ h, coeff k (PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h)
        * (PowerSeries.trunc (date h) u : PowerSeries HField))
      = γ h * if a - date h ≤ k then
          (if k - (a - date h) < date h then coeff (k - (a - date h)) u else 0) else 0 := by
    intro h
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe,
      PowerSeries.coeff_trunc]
  rw [sum_congr rfl fun h _ => term h]
  split_ifs with hk
  · have e := (PowerSeries.X_pow_dvd_iff.1 line) k hk
    rw [map_sub, sub_eq_zero] at e
    rw [e, mul_sum, map_sum]
    refine sum_congr rfl fun h hh => ?_
    have := le h hh
    rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    split_ifs with c d
    · rfl
    · exact absurd (by omega : k - (a - date h) < date h) d
    · rfl
  · refine (sum_eq_zero fun h hh => ?_).symm
    have := le h hh
    split_ifs with c d
    · omega
    · rw [mul_zero]
    · rw [mul_zero]

/-- **The new load is the sum of the translated earlier loads.** -/
theorem postForce_line (s : Finset ℕ) (γ : ℕ → HField) (date : ℕ → ℕ) (a : ℕ)
    (le : ∀ h ∈ s, date h ≤ a) (u v : PowerSeries HField)
    (line : PowerSeries.X ^ a ∣
      v - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h)) (l : ℕ) :
    postForce v a l = ∑ h ∈ s, γ h * postForce u (date h) l := by
  rw [postForce_eq_coeff, trunc_line s γ date a le u v line, mul_sum, map_sum]
  refine sum_congr rfl fun h hh => ?_
  have := le h hh
  have e : a + l = (date h + l) + (a - date h) := by omega
  rw [postForce_eq_coeff, mul_assoc, mul_left_comm, PowerSeries.coeff_C_mul,
    mul_left_comm, e, PowerSeries.coeff_X_pow_mul]

/-- **`eq:force-functional`.**  `v` is the input of a level of date `a`, on the line
`v ≡ u ∑_h γ_h z^{a - a_h}`.  Let `y` continue `v` on the slab, with weak inverse `L`, and `y_h`
continue `u` from the date `a_h` on the gap of level `h`, with weak inverse `L_h`.  Then the
normalized coefficient at offset `w`, minus `η` times the one at offset `0`, of `y - ∑_h γ_h y_h`
is `∑_h γ_h (H_h - H) f_h`. -/
theorem force_functional (s : Finset ℕ) (γ : ℕ → HField) (date : ℕ → ℕ) (a : ℕ)
    (le : ∀ h ∈ s, date h ≤ a) (u v : PowerSeries HField)
    (line : PowerSeries.X ^ a ∣
      v - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h))
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
    (gap : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
    {S P : Finset (Fin (n + 1))} (hL : IsPaddedInverse (heatSquare n) S P L)
    {Sg Pg : ℕ → Finset (Fin (n + 1))}
    (hg : ∀ h ∈ s, IsPaddedInverse (heatSquare n) (Sg h) (Pg h) (gap h))
    (y : PowerSeries HField) (yg : ℕ → PowerSeries HField)
    (supp : ∀ x : Fin (n + 1), x ∉ S → coeff x.val y = 0)
    (test : ∀ p ∈ P, coeff (a + p.val)
      (hS * ((PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y)) = 0)
    (suppg : ∀ h ∈ s, ∀ x : Fin (n + 1), x ∉ Sg h → coeff x.val (yg h) = 0)
    (testg : ∀ h ∈ s, ∀ p ∈ Pg h, coeff (date h + p.val)
      (hS * ((PowerSeries.trunc (date h) u : PowerSeries HField)
        + PowerSeries.X ^ date h * yg h)) = 0)
    (w : Fin (n + 1)) (η : HField) :
    (toep n u⁻¹ *ᵥ (vec n y - ∑ h ∈ s, γ h • vec n (yg h))) w
        - η * (vec n y - ∑ h ∈ s, γ h • vec n (yg h)) 0
      = ∑ h ∈ s, γ h * ∑ l : Fin (n + 1),
          (postRow u (gap h) w η l - postRow u L w η l) * postForce u (date h) l.val := by
  set f : ℕ → Fin (n + 1) → HField := fun h l => postForce u (date h) l.val with hf
  have load : (fun l : Fin (n + 1) => postForce v a l.val) = ∑ h ∈ s, γ h • f h := by
    funext l
    rw [postForce_line s γ date a le u v line, Finset.sum_apply]
    rfl
  have sol : vec n y - ∑ h ∈ s, γ h • vec n (yg h)
      = ∑ h ∈ s, γ h • (gap h *ᵥ f h - L *ᵥ f h) := by
    rw [continuation_eq hL v y a supp test, load]
    have e : ∀ h ∈ s, γ h • vec n (yg h) = -(γ h • (gap h *ᵥ f h)) := fun h hh => by
      rw [continuation_eq (hg h hh) u (yg h) (date h) (suppg h hh) (testg h hh), smul_neg]
    rw [sum_congr rfl e, sum_neg_distrib, sub_neg_eq_add]
    have d : L *ᵥ ∑ h ∈ s, γ h • f h = ∑ h ∈ s, γ h • (L *ᵥ f h) := by
      rw [← mulVecLin_apply, map_sum]
      exact sum_congr rfl fun h _ => by rw [map_smul, mulVecLin_apply]
    rw [d, neg_add_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun h _ => (smul_sub _ _ _).symm
  set Φ : (Fin (n + 1) → HField) →ₗ[HField] HField :=
    (LinearMap.proj w) ∘ₗ (toep n u⁻¹).mulVecLin - η • LinearMap.proj 0 with hΦ
  have Φa : ∀ x, Φ x = (toep n u⁻¹ *ᵥ x) w - η * x 0 := fun x => rfl
  have row : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (x : Fin (n + 1) → HField),
      Φ (M *ᵥ x) = ∑ l, postRow u M w η l * x l := by
    intro M x
    rw [Φa, mulVec_mulVec]
    change (∑ l, (toep n u⁻¹ * M) w l * x l) - η * ∑ l, M 0 l * x l = _
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by rw [postRow]; ring
  rw [← Φa, sol, map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_smul, smul_eq_mul, map_sub, row, row, ← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun l _ => by rw [sub_mul])

/-- **The upper descent of `eq:all-forces`.**  Levels `j ≤ i ≤ k`, line coefficients
`c_h / c_i`, rows `R_h = H_h - H_*` on the first `m` columns.  If the functional of the top level
vanishes, the rows above the bottom level vanish and the bottom level satisfies the scalar
equation. -/
theorem upper_rows {m j k : ℕ} (hjk : j ≤ k) (c : ℕ → HField) (date : ℕ → ℕ)
    (u : PowerSeries HField) (R : ℕ → Fin m → HField) (u0 : coeff 0 u = 1)
    (hu : ∀ h, j ≤ h → h ≤ k → ∀ t < date h, coeff t u ∈ lettersBefore (date h))
    (c0 : ∀ h, j ≤ h → h ≤ k → c h ≠ 0) (pos : ∀ h, j ≤ h → h ≤ k → 0 < date h)
    (hc : ∀ h i, j < i → i ≤ k → j ≤ h → h ≤ i → c h / c i ∈ lettersBefore (date i))
    (hR : ∀ h i, j < i → i ≤ k → j ≤ h → h ≤ i → ∀ l, R h l ∈ lettersBefore (date i))
    (gap : ∀ h i, j ≤ h → h < i → i ≤ k → date h + m ≤ date i)
    (top : ∑ h ∈ Icc j k, c h / c k * ∑ l, R h l * postForce u (date h) l.val = 0) :
    (∀ i, j < i → i ≤ k → R i = 0) ∧ ∑ l, R j l * postForce u (date j) l.val = 0 := by
  induction k, hjk using Nat.le_induction with
  | base =>
    refine ⟨fun i h1 h2 => by omega, ?_⟩
    rwa [Icc_self, sum_singleton, div_self (c0 j le_rfl le_rfl), one_mul] at top
  | succ k hjk ih =>
    have zero : R (k + 1) = 0 := by
      refine level_step (Icc j (k + 1)) (k + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩) date
        (pos _ (by omega) le_rfl) (fun _ => u) (fun h => c h / c (k + 1)) R u0
        (fun h hh t ht => ?_) (fun h hh => ?_) ?_ (fun h hh => ?_) (fun h hh hne => ?_) top
      · rw [mem_Icc] at hh
        have : date h ≤ date (k + 1) := by
          rcases eq_or_lt_of_le hh.2 with e | e
          · rw [e]
          · have := gap h (k + 1) hh.1 e le_rfl
            omega
        exact lettersBefore_mono this (hu h hh.1 hh.2 t ht)
      · rw [mem_Icc] at hh
        exact hc h (k + 1) (by omega) le_rfl hh.1 hh.2
      · exact div_ne_zero (c0 _ (by omega) le_rfl) (c0 _ (by omega) le_rfl)
      · rw [mem_Icc] at hh
        exact hR h (k + 1) (by omega) le_rfl hh.1 hh.2
      · rw [mem_Icc] at hh
        exact gap h (k + 1) hh.1 (lt_of_le_of_ne hh.2 hne) le_rfl
    have ck : c k ≠ 0 := c0 k hjk (by omega)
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
      (fun h i a b d e => hR h i a (by omega) d e) (fun h i a b d => gap h i a b (by omega)) top'
    refine ⟨fun i h1 h2 => ?_, bottom⟩
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e, zero]
    · exact above i h1 (by omega)

end SkewExistenceAyb.Forces
