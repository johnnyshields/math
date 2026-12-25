/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Transport
import SkewExistenceAyb.FullDiagonal.Strips
import SkewExistenceAyb.Prefix.Post

/-!
# The letters of the differentiated values near the opening

On the lower comparison of `lem:two-cuts` (`subsec:full-ordered`):

* `uA_near_opening`: below `b` the potential at `k` uses only letters below `k + b`.
* `letters_lower`: the individual difference at `(i, N + v - i)`, of cost `v < b`, with `v < i`,
  has no letter `n` with `v + b ≤ n` and `i < n`.
* `child_deriv_near`: near the opening of a wide item the derivatives of these values agree in the
  two domains at every weight index `t ≥ v`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c i k v x j : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- Below `b` the potential at `k` uses only letters below `k + b`: an item covering `k` has width
below `b`, so a cut follows within `b`. -/
theorem uA_near_opening (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (kb : k < b) (n : ℕ+)
    (hn : k + b ≤ n) : dh n (uA h.left k) = 0 := by
  have spF : span F = N := h.span_left
  rcases le_or_gt (span F) n with big | small
  · exact dh_uA h.left big k
  have cut : ∃ e, IsCut F e ∧ k ≤ e ∧ e < n := by
    by_cases hk : heightB F k = 1
    · exact ⟨k, ⟨by omega, hk⟩, le_rfl, by omega⟩
    obtain ⟨s, w, E, hE, pos, sk, ks⟩ := exists_item_cover h.left (m := k) (by omega) hk
    have s1 := hE.one_le
    have wb : w < b := by
      by_contra c'
      obtain ⟨d, -⟩ := wide_alignment L cb least hE pos (by omega)
      have := Nat.le_of_dvd (by omega) d
      omega
    exact ⟨s + w, hE.cut_right, by omega, by omega⟩
  obtain ⟨e, he, ke, en⟩ := cut
  obtain ⟨P, hP, Ps, -, Pu⟩ := exists_prefix h.left he
  rw [← Pu k ke]
  exact dh_uA hP (by omega) k

/-- **The letters of a differentiated value near the opening**: the individual difference of cost
`v < b` at position `i > v` has no letter `n` with `v + b ≤ n` and `i < n`; for `i < v + b` it uses
only letters below `v + b`. -/
theorem letters_lower (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (vb : v < b) (vi : v < i) (iN : i ≤ N) (n : ℕ+)
    (iv : i < n) (hn : v + b ≤ n) : dh n (SkewExistenceAyb.ent h.xM i (N + v - i)) = 0 := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J + v = i := ⟨i - v, by omega⟩
  have J1 : 1 ≤ J := by omega
  have JN : J ≤ N := by omega
  rw [show N + v - i = N - J by omega]
  set δ : ℕ+ → HField := fun ℓ => coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) with hδ
  set Δ : PowerSeries HField := PowerSeries.mk fun K => SkewExistenceAyb.ent h.xM i K with hΔ
  set W : PowerSeries HField := wS h.left with hW
  have cW : PowerSeries.constantCoeff W = 1 := by
    rw [hW, wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk,
      uA_zero, uA_zero, mul_one]
  have row : ∀ K (hK : K + 1 ≤ N), coeff K (Δ * W) = δ ⟨N - K, by omega⟩ := by
    intro K hK
    rw [show δ ⟨N - K, by omega⟩ = _ from
      h.log_row ⟨N - K, by omega⟩ (by change N - K ≤ N; omega) iN]
    change _ = ∑ a ∈ range (N - (N - K) + 1),
      SkewExistenceAyb.ent h.xM i a * coeff (N - (N - K) - a) (wS h.left)
    rw [show N - (N - K) = K by omega, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q => coeff p Δ * coeff q W) K]
    exact sum_congr rfl fun a _ => by rw [hΔ, PowerSeries.coeff_mk]
  have inv : SkewExistenceAyb.ent h.xM i (N - J)
      = ∑ m ∈ range (N - J + 1), coeff m W⁻¹ * coeff (N - J - m) (Δ * W) := by
    have e : W⁻¹ * (Δ * W) = Δ := by
      rw [mul_comm Δ, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [cW]; exact one_ne_zero),
        one_mul]
    rw [show SkewExistenceAyb.ent h.xM i (N - J) = coeff (N - J) Δ by
      rw [hΔ, PowerSeries.coeff_mk]]
    conv_lhs => rw [← e]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q => coeff p W⁻¹ * coeff q (Δ * W)) (N - J)]
  -- beyond the position the rows vanish
  have vX : VanishesBelow (SkewExistenceAyb.ent h.xM) N N := fun p q _ _ c' =>
    hreach p q (by omega)
  have far : ∀ ℓ : ℕ+, i < ℓ → δ ℓ = 0 := by
    intro ℓ hℓ
    rcases le_or_gt (ℓ : ℕ) N with c' | c'
    · exact h.reach_bound vX ℓ c' iN (by omega)
    have z : ∀ {X : Diagram} (hX : IsConnectedSkew X), span X = N → qS hX ℓ = 0 := by
      intro X hX hs
      rw [qS, dS_uS_eq_zero hX (by omega), zero_mul]
    change coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = 0
    rw [z h.right h.span_right, z h.left h.span_left, sub_self]
  -- the letter does not meet the rows
  have dnat : ∀ (a : ℕ+) (m : ℕ), dh a (m : HField) = 0 := fun a m => by
    have := dh_algebraMap a (m : Lambda)
    simpa only [map_natCast, Derivation.map_natCast, map_zero] using this
  have drow : ∀ ℓ : ℕ+, dh n (δ ℓ) = 0 := by
    intro ℓ
    have e : ∀ a : ℕ+, dh a (coeff i (zlog h.right) - coeff i (zlog h.left)) = i * δ a := by
      intro a
      rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, mul_sub]
    have c' := dh_comm n ℓ (coeff i (zlog h.right) - coeff i (zlog h.left))
    rw [e, e, far n (by omega), mul_zero, dh_mul, dnat, zero_mul, zero_add, dh_zero] at c'
    exact (mul_eq_zero.1 c').resolve_left (Nat.cast_ne_zero.2 (by omega))
  -- nor the weights through the cost
  have dW : ∀ m ≤ v, dh n (coeff m W⁻¹) = 0 := by
    have du : (PowerSeries.X : PowerSeries HField) ^ (v + 1) ∣ dS n (uS h.left) := by
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
      rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]
      exact uA_near_opening L cb least (by omega) n (by omega)
    have dv : (PowerSeries.X : PowerSeries HField) ^ (v + 1)
        ∣ dS n (uS (isConnectedSkew_rotate h.left)) := by
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
      rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]
      exact uA_near_opening (h := h.rot) (hreach := reach_rot hreach) L.turned cb
        (fun p hp => least p fun z => neg_injective (hp z)) (by omega) n (by omega)
    have d1 : (PowerSeries.X : PowerSeries HField) ^ (v + 1) ∣ dS n W := by
      rw [hW, wS, dS_mul]
      exact dvd_add (Dvd.dvd.mul_right du _) (Dvd.dvd.mul_left dv _)
    have d2 : (PowerSeries.X : PowerSeries HField) ^ (v + 1) ∣ dS n W⁻¹ := by
      have one : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cW]; exact one_ne_zero)
      have d0 : dS n (1 : PowerSeries HField) = 0 := by
        ext m
        rw [dS, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
        split_ifs
        exacts [dh_one n, dh_zero n]
      have c' := congrArg (dS n) one
      rw [dS_mul, d0] at c'
      have e : dS n W⁻¹ = -(W⁻¹ * (dS n W * W⁻¹)) := by
        have key : W⁻¹ * (dS n W * W⁻¹ + W * dS n W⁻¹) = 0 := by rw [c', mul_zero]
        rw [mul_add, ← mul_assoc W⁻¹ W,
          PowerSeries.inv_mul_cancel _ (by rw [cW]; exact one_ne_zero), one_mul] at key
        exact eq_neg_of_add_eq_zero_right key
      rw [e]
      exact (dvd_neg).2 (Dvd.dvd.mul_left (Dvd.dvd.mul_right d1 _) _)
    intro m hm
    have := PowerSeries.X_pow_dvd_iff.1 d2 m (by omega)
    rwa [dS, PowerSeries.coeff_mk] at this
  -- the sum, term by term
  rw [inv, dh_sum]
  refine sum_eq_zero fun m hm => ?_
  rw [mem_range] at hm
  have r := row (N - J - m) (by omega)
  have z := drow ⟨N - (N - J - m), by omega⟩
  rw [r, dh_mul, z, mul_zero, add_zero]
  rcases le_or_gt m v with c' | c'
  · rw [dW m c', zero_mul]
  have z' := far ⟨N - (N - J - m), by omega⟩ (by change i < N - (N - J - m); omega)
  rw [z', mul_zero]

/-- **Near the opening of a wide item the derivatives of the values of cost `v = x - j < b` agree in
the two domains** at every weight index `t ≥ v`. -/
theorem child_deriv_near (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (xb : x < b) (j0 : 0 < j)
    (jx : j ≤ x) {t : ℕ} (vt : x - j ≤ t) (tl : t ≤ l) :
    (h.board 0 hreach).deriv (a + x) (N - (a + j)) (N - t)
      = (M.coequal.board 0 (item_reach hreach M)).deriv x (l - j) (l - t) := by
  have reach := item_reach hreach M
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, V⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt V cb (funext fun z => ite_eq_left rfl) L.odd hl
  refine child_deriv (L := x - j + b) M ν1 μ1 (by omega) (by omega) j0 (by omega) (by omega) tl
    (by omega) (by omega) fun n hn => ?_
  rw [xM_item_agree hreach M ν1 μ1 (by omega) (by omega) j0 (by omega) (by omega),
    show l - j = l + (x - j) - x by omega]
  have n0 : 0 < n := by omega
  have e : (n.toPNat' : ℕ) = n := by rw [Nat.toPNat'_coe, ite_eq_left n0]
  exact letters_lower L' cb (by omega) least (by omega) (by omega) (by omega) _ (by omega)
    (by omega)

end SkewExistenceAyb.CutDomains
