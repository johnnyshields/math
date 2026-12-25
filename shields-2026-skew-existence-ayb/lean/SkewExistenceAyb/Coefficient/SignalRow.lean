/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Alternating
import SkewExistenceAyb.Coefficient.Signal

/-!
# The first bad date against a physical row

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: at the first bad date `t`, a row
`t` of `[X]` with zero strict part and diagonal one kills the derivatives of `U_G[t] - V_F[t]` in
every letter `h_k`, `k ≥ t`; by the signal calculation the date is then a simultaneous opening of
one width and one monic.
-/

namespace SkewExistenceAyb.Coefficient

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff X)

/-- The coefficient `t` of `z H' / H` has slope `t` in `h_t` and involves no higher letter. -/
theorem dh_coeff_logH (t : ℕ) (k : ℕ+) (hk : t ≤ (k : ℕ)) :
    dh k (coeff t (X * PowerSeries.derivative hS * hS⁻¹))
      = if (k : ℕ) = t then (t : HField) else 0 := by
  have H0 : PowerSeries.constantCoeff (hS : PowerSeries HField) = 1 := by
    rw [hS, PowerSeries.constantCoeff_mk]
    simp [hK]
  set g := X * PowerSeries.derivative hS * (hS : PowerSeries HField)⁻¹ with hg
  have eg : g * hS = X * PowerSeries.derivative hS := by
    rw [hg, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [H0]; exact one_ne_zero), mul_one]
  have g0 : coeff 0 g = 0 := by
    rw [hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, zero_mul]
  have nat : ∀ n : ℕ, dh k (n : HField) = 0 := fun n => by
    simpa using dh_algebraMap k (n : Lambda)
  have hKd : ∀ n : ℕ, dh k (hK n) = if n = k then 1 else 0 := dh_hK k
  have rec_eq : ∀ n, coeff n g = n * hK n - ∑ p ∈ range n, coeff p g * hK (n - p) := by
    intro n
    have e := congrArg (coeff n) eg
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, Nat.sub_self] at e
    have h00 : coeff 0 (hS : PowerSeries HField) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, H0]
    have hs : ∀ m, coeff m (hS : PowerSeries HField) = hK m := fun m => by
      rw [hS, PowerSeries.coeff_mk]
    have rhs : coeff n (X * PowerSeries.derivative (hS : PowerSeries HField)) = n * hK n := by
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hs]
        push_cast
        ring
    rw [rhs, h00, mul_one] at e
    rw [← e]
    simp only [hs]
    ring
  have low : ∀ p, p < (k : ℕ) → dh k (coeff p g) = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rw [rec_eq p, dh_sub, dh_mul, nat, zero_mul, zero_add, hKd, ite_eq_right (by omega),
        mul_zero, zero_sub, neg_eq_zero, dh_sum]
      refine sum_eq_zero fun q hq => ?_
      have := mem_range.mp hq
      rw [dh_mul, ih q this (by omega), zero_mul, zero_add, hKd, ite_eq_right (by omega),
        mul_zero]
  have rest : dh k (∑ p ∈ range t, coeff p g * hK (t - p)) = 0 := by
    rw [dh_sum]
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.mp hp
    rw [dh_mul, low p (by omega), zero_mul, zero_add, hKd]
    rcases Nat.eq_zero_or_pos p with c | c
    · rw [c, g0, zero_mul]
    · rw [ite_eq_right (by omega), mul_zero]
  rw [rec_eq t, dh_sub, dh_mul, nat, zero_mul, zero_add, hKd, rest, sub_zero]
  split_ifs with a b b
  · rw [mul_one]
  · exact absurd a.symm b
  · exact absurd b.symm a
  · rw [mul_zero]

/-- **The first bad date against a row with zero strict part and diagonal one.** -/
theorem first_bad_dh_zero {F G : Diagram} {N : ℕ} (h : Coequal F G N) {t : ℕ} (odd : Odd t)
    (tN : t < N) (before : ∀ s < t, Odd s → vA h.left s = 0 ∧ uA h.right s = 0)
    (strict : ∀ j, t < j → j ≤ N → ent h.xM t (N - j) = 0) (diag : ent h.xM t (N - t) = 1)
    (k : ℕ+) (hk : t ≤ (k : ℕ)) : dh k (uA h.right t - vA h.left t) = 0 := by
  have t0 : 0 < t := odd.pos
  -- letters above the span occur in neither value
  by_cases kN : (k : ℕ) ≤ N
  swap
  · have e1 := h.span_left
    have e2 := h.span_right
    rw [dh_sub, dh_uA h.right (by omega), zero_sub, neg_eq_zero, vA, heat, dh_sum]
    refine sum_eq_zero fun y _ => ?_
    rw [dh_mul, dh_uA h.left (by omega), mul_zero, add_zero, dh_hK, ite_eq_right (by omega),
      zero_mul]
  have F0 : PowerSeries.constantCoeff (uS h.left) ≠ 0 := constantCoeff_uS _
  have H0 : PowerSeries.constantCoeff (hS : PowerSeries HField) ≠ 0 := by
    rw [hS, PowerSeries.constantCoeff_mk]
    simp [hK]
  have bad := Induction.first_bad_log h.left h.right odd before
  have split : PowerSeries.derivative (hS * uS h.left) * (hS * uS h.left)⁻¹
      = PowerSeries.derivative hS * hS⁻¹
        + PowerSeries.derivative (uS h.left) * (uS h.left)⁻¹ := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev]
    have a := PowerSeries.mul_inv_cancel _ F0
    have b := PowerSeries.mul_inv_cancel _ H0
    linear_combination (PowerSeries.derivative (uS h.left) * (uS h.left)⁻¹) * b
      + (PowerSeries.derivative hS * hS⁻¹) * a
  have shift : ∀ f : PowerSeries HField, coeff (t - 1) f = coeff t (X * f) := fun f => by
    obtain ⟨n, hn⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, PowerSeries.coeff_succ_X_mul]
  rw [split, sub_add_eq_sub_sub, sub_right_comm, shift, mul_sub, mul_sub, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, map_sub, map_sub] at bad
  change coeff t (zlog h.right) - coeff t (zlog h.left)
    - coeff t (X * PowerSeries.derivative hS * hS⁻¹) = t * (uA h.right t - vA h.left t) at bad
  have t' : (t : HField) ≠ 0 := Nat.cast_ne_zero.mpr t0.ne'
  have row : dh k (coeff t (zlog h.right) - coeff t (zlog h.left))
      = t * if (k : ℕ) = t then 1 else 0 := by
    have c : coeff t (zlog h.right) - coeff t (zlog h.left)
        = t * ((coeff t (zlog h.right) - coeff t (zlog h.left)) / t) := by
      rw [mul_div_cancel₀ _ t']
    have nat : dh k (t : HField) = 0 := by simpa using dh_algebraMap k (t : Lambda)
    have key : dh k ((coeff t (zlog h.right) - coeff t (zlog h.left)) / t)
        = if (k : ℕ) = t then 1 else 0 := by
      rw [dh_row h k kN tN.le t0 c]
      split_ifs with e
      · rw [sum_eq_single (N - t), e, Nat.sub_self, diag, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
          PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero,
          mul_one]
        · intro b hb hne
          have := mem_range.mp hb
          have z := strict (N - b) (by omega) (by omega)
          rw [show N - (N - b) = b by omega] at z
          rw [z, zero_mul]
        · intro q
          exact absurd (mem_range.mpr (by omega)) q
      · refine sum_eq_zero fun b hb => ?_
        have := mem_range.mp hb
        have z := strict (N - b) (by omega) (by omega)
        rw [show N - (N - b) = b by omega] at z
        rw [z, zero_mul]
    rw [c, dh_mul, nat, zero_mul, zero_add, key]
  have := congrArg (dh k) bad
  rw [dh_sub, row, dh_coeff_logH t k hk, dh_mul] at this
  have nat : dh k (t : HField) = 0 := by simpa using dh_algebraMap k (t : Lambda)
  rw [nat, zero_mul, zero_add] at this
  have z : (t : HField) * dh k (uA h.right t - vA h.left t) = 0 := by
    rw [← this]
    split_ifs <;> ring
  exact (mul_eq_zero.mp z).resolve_left t'

/-- **The first bad date is a simultaneous opening** when the row of the date has zero strict
part and diagonal one. -/
theorem first_bad_opening {F G : Diagram} {N : ℕ} (h : Coequal F G N) {t : ℕ} (odd : Odd t)
    (tN : t < N) (before : ∀ s < t, Odd s → vA h.left s = 0 ∧ uA h.right s = 0)
    (bad : vA h.left t ≠ 0 ∨ uA h.right t ≠ 0)
    (strict : ∀ j, t < j → j ≤ N → ent h.xM t (N - j) = 0) (diag : ent h.xM t (N - t) = 1) :
    ∃ (l : ℕ) (I I' : Diagram) (hI : ItemOf F t l I) (hI' : ItemOf G t l I'), 0 < l ∧
      chi hI'.connected = chi hI.connected := by
  have tF : t < span F := h.span_left.symm ▸ tN
  have tG : t < span G := h.span_right.symm ▸ tN
  rcases slopes_or_opening h.left h.right odd tF tG before bad with ⟨k, hk, ne⟩ | s
  · exact absurd (first_bad_dh_zero h odd tN before strict diag k hk) ne
  · exact s

end SkewExistenceAyb.Coefficient
