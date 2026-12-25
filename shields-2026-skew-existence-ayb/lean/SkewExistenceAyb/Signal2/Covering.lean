/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal2.FirstOffset
import SkewExistenceAyb.Boundary.NativeSupport
import SkewExistenceAyb.Boundary.Width

/-!
# No wide covering at `Q`

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: at the first odd offset
`s < c = N - m` with `α_s ≠ 0`, the covering of `[Q, Q + c]` given by `lem:width` has width exactly
`c`.

**Differs from the paper's route.**  The equality of the two item signals at offset `s` is read off
directly from the slope in the closing letter, without the reciprocal series.
-/

namespace SkewExistenceAyb.Signal2

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Signal Function
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-- The slope of `U_G[t] - V_F[t]` at a date before which no odd date is bad, read from the row `t`
of `[X]`. -/
theorem dh_signal_row (h : Coequal F G N) {t : ℕ} (odd : Odd t) (tN : t < N)
    (before : ∀ s < t, Odd s → vA h.left s = 0 ∧ uA h.right s = 0)
    (k : ℕ+) (hk : t ≤ (k : ℕ)) (kN : (k : ℕ) ≤ N) :
    dh k (uA h.right t - vA h.left t)
      = ∑ b ∈ range (N - k + 1), ent h.xM t b * coeff (N - k - b) (wS h.left)
        - if (k : ℕ) = t then 1 else 0 := by
  have t0 : 0 < t := odd.pos
  have t' : (t : HField) ≠ 0 := Nat.cast_ne_zero.mpr t0.ne'
  have F0 : PowerSeries.constantCoeff (uS h.left) ≠ 0 := constantCoeff_uS _
  have H0 : PowerSeries.constantCoeff (hS : PowerSeries HField) ≠ 0 := by
    rw [hS, PowerSeries.constantCoeff_mk]
    simp [hK]
  have bad := first_bad_log h.left h.right odd before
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
  set H := coeff t (X * PowerSeries.derivative hS * hS⁻¹) with hH
  set c := (uA h.right t - vA h.left t) + H / t with hc
  have e : coeff t (zlog h.right) - coeff t (zlog h.left) = t * c := by
    rw [hc, mul_add, mul_div_cancel₀ _ t', ← bad, sub_add_cancel]
  have row := dh_row h k kN tN.le t0 e
  have nat : dh k (t : HField) = 0 := by simpa using dh_algebraMap k (t : Lambda)
  have dH : dh k (H / t) = if (k : ℕ) = t then 1 else 0 := by
    have m := congrArg (dh k) (mul_div_cancel₀ H t')
    rw [dh_mul, nat, zero_mul, zero_add, hH, dh_coeff_logH t k hk, ← hH] at m
    refine mul_left_cancel₀ t' ?_
    rw [m]
    split_ifs <;> ring
  rw [hc] at row
  have add : dh k (uA h.right t - vA h.left t + H / t)
      = dh k (uA h.right t - vA h.left t) + dh k (H / t) := by
    have s := dh_sub k (uA h.right t - vA h.left t + H / t) (H / t)
    rw [add_sub_cancel_right] at s
    rw [s, sub_add_cancel]
  rw [add, dH] at row
  rw [← row, add_sub_cancel_right]

/-- **A wide item at `Q` is impossible** when the row `Q + s` of `[X]` begins at the column
`m - Q`, with an entry there other than the one of a good date, and no odd date below `Q + s` is
bad. -/
private theorem no_wide (h : Coequal F G N) {m Q s l : ℕ} {D D' : Diagram}
    (even_Q : Even Q) (odd_s : Odd s) (sc : s ≤ N - m) (mN : m < N) (Qm : 2 * Q + 1 ≤ m)
    (before : ∀ r < Q + s, Odd r → vA h.left r = 0 ∧ uA h.right r = 0)
    (zero : ∀ b < m - Q, ent h.xM (Q + s) b = 0)
    (ne : ent h.xM (Q + s) (m - Q) ≠ if s = N - m then 1 else 0)
    (M : Matched (D := D) (D' := D') h Q l) (wide : N - m < l) : False := by
  have s0 : 0 < s := odd_s.pos
  have hI := M.left
  have hI' := M.right
  have lN : Q + l < N := h.span_left ▸ hI.lt_span
  have hDs := hI.span_eq
  have hDs' := hI'.span_eq
  set J : ℕ+ := ⟨Q + l, by omega⟩ with hJ
  have Jv : (J : ℕ) = Q + l := rfl
  -- the closing letter does not separate the two signals at an earlier odd date
  have flat : ∀ r ≤ s, Odd r → vA hI.connected r = uA hI'.connected r := by
    intro r rs or
    have ot : Odd (Q + r) := even_Q.add_odd or
    have row := dh_signal_row h ot (by omega)
      (fun r' lt o => before r' (by omega) o) J (by omega) (by omega)
    rw [ite_eq_right (show ¬ (J : ℕ) = Q + r by omega)] at row
    have z : ∑ b ∈ range (N - J + 1), ent h.xM (Q + r) b * coeff (N - J - b) (wS h.left)
        = 0 := by
      refine sum_eq_zero fun b hb => ?_
      have := mem_range.mp hb
      have bm : b < m - Q := by omega
      rcases rs.lt_or_eq with c | c
      swap
      · rw [c, zero b bm, zero_mul]
      -- earlier rows are the odd rows with diagonal one
      have good := row_of_good h ot (by omega)
        (fun r' le o => before r' (by omega) o) b (by omega)
      rw [good, ite_eq_right (by omega), zero_mul]
    rw [z, sub_zero, dh_sub, sub_eq_zero, slope_uA_item h.right hI' J Jv (by omega),
      slope_vA_item h.left hI J Jv (by omega), M.chi_eq, neg_inj] at row
    exact ((div_left_inj' (chi_ne_zero hI.connected)).mp row).symm
  have vanish : ∀ r ≤ s, Odd r → vA hI.connected r = 0 ∧ uA hI'.connected r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro rs or
      have earlier : ∀ r' < r, Odd r' → vA hI.connected r' = 0 ∧ uA hI'.connected r' = 0 :=
        fun r' lt o => ih r' lt (by omega) o
      have eq := flat r rs or
      by_contra c
      have bad : vA hI.connected r ≠ 0 ∨ uA hI'.connected r ≠ 0 := by
        by_contra q
        push Not at q
        exact c q
      exact signal_fact hI.connected hI'.connected or (by omega) (by omega) earlier bad eq
  obtain ⟨zv, zu⟩ := vanish s le_rfl odd_s
  -- so both values vanish at `Q + s`
  have vF : vA h.left (Q + s) = 0 := by
    have m1 := (vA_eq_zero_iff hI.connected (by omega)).mp zv
    exact vA_test h.left ((hI.mem_boundaryX (by omega)).mp m1)
      (by rw [h.span_left]; omega)
  have uG : uA h.right (Q + s) = 0 := by
    refine (isInput_uA h.right).support _ fun mem => ?_
    exact (uA_ne_zero_iff hI'.connected).mpr ((hI'.mem_boundaryY (by omega)).mpr mem) zu
  -- while the letter `h_{Q+c}` separates them at the leading point
  set J₀ : ℕ+ := ⟨Q + (N - m), by omega⟩ with hJ₀
  have J₀v : (J₀ : ℕ) = Q + (N - m) := rfl
  have ot : Odd (Q + s) := even_Q.add_odd odd_s
  have row := dh_signal_row h ot (by omega) before J₀ (by omega) (by omega)
  rw [uG, vF, sub_zero, dh_zero, show N - (J₀ : ℕ) = m - Q by omega, sum_range_succ, Nat.sub_self,
    sum_eq_zero (fun b hb => by rw [zero b (mem_range.mp hb), zero_mul]), zero_add] at row
  have w0 : coeff 0 (wS h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
  rw [w0, mul_one, eq_comm, sub_eq_zero] at row
  refine ne (row.trans ?_)
  exact if_congr (by omega) rfl rfl

variable {B : Diagram} {m n Q t q₀ s : ℕ} {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField}
  {ε : HField} {φ : PowerSeries HField}

/-- **No wide covering at `Q`**: at a first odd offset `s ≤ N - m` with `α_s ≠ 0`, the item of
`lem:width` at `Q` is `[Q, Q + N - m]`, and it is the only covering. -/
theorem covering_width (d : Offsets h m n Q t q₀ X' Y' ε φ s) (ε0 : ε ≠ 0) (sc : s ≤ N - m)
    (α : coeff (s + 1) φ ≠ 0) :
    h.Covers Q (N - m) Q (Q + (N - m)) ∧
      ∀ b e, h.Covers Q (N - m) b e → b = Q ∧ e = Q + (N - m) := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have s0 : 0 < s := d.odd.pos
  have dg : ∀ i ≤ m, diagList (ent h.xM) m i = ent h.xM i (m - i) := fun i im => by
    rw [diagList, ite_eq_left im]
  obtain ⟨l, hl, -, cov, uniq, ends⟩ := h.width (N := N) (m := m) (H := N - m) (u := Q)
    (by omega) (by omega) d.data.vX (by omega) (by omega)
    (by rw [dg Q (by omega)]; exact d.data.activeX)
    (fun i iQ => by rw [dg i (by omega)]; exact d.data.minX i iQ)
  suffices e : l = N - m by
    rw [e] at cov uniq
    exact ⟨cov, uniq⟩
  by_contra c
  have wide : N - m < l := lt_of_le_of_ne hl (Ne.symm c)
  obtain ⟨D, D', M, -⟩ := ends wide
  obtain ⟨zero, lead⟩ := d.leading_point
  have moved : (Q : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) α) d.data.activeX
  have sN : Q + s < N := by omega
  rcases d.no_bad_date ε0 with ⟨e1, good⟩ | ⟨e1, good⟩
  · refine no_wide h d.even_Q d.odd sc mN Qm (fun r lt o => good r lt (lt.trans sN) o) zero
      (fun q => moved ?_) M wide
    rw [lead, e1] at q
    linear_combination -q
  · refine no_wide h.swap d.even_Q d.odd sc mN Qm
      (fun r lt o => good r lt (lt.trans sN) o) (fun b bm => ?_) (fun q => moved ?_)
      (D := D') (D' := D) ⟨M.right, M.left, M.chi_eq.symm⟩ wide
    · rw [h.ent_swap, zero b bm, neg_zero]
    · rw [h.ent_swap, lead, e1] at q
      split_ifs at q <;> linear_combination q

end SkewExistenceAyb.Signal2
