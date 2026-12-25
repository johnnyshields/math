/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal.Substitution

/-!
# Before the first odd offset

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`.  Let `s ≤ N - m` be odd and let
the odd offsets of the common change of variable below `s` vanish.  Then every odd row of `[X]`
below `Q + s` has zero strict part and diagonal `ε`; no odd date below `Q + s` is bad on the order
with diagonal one; and the entry `(Q + s, m - Q)` of `[X]` is `-Q α_s a_Q`, plus `ε` if
`s = N - m`.  Here `α_s = [z^(s+1)] φ`.
-/

namespace SkewExistenceAyb.Signal2

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Signal Function
open PowerSeries (coeff X)

/-- The data of the alternating layer together with the first `s` odd offsets of the common
change of variable vanishing. -/
structure Offsets {F B : Diagram} {N : ℕ} (h : Coequal F B N) (m n Q t q₀ : ℕ)
    (X' Y' : ℕ → ℕ → HField) (ε : HField) (φ : PowerSeries HField) (s : ℕ) : Prop where
  mN : m < N
  nm : n ≤ m
  data : Entry h m n Q t 1 q₀
  changed : Changed (ent h.xM) (ent h.turn.xM) X' Y'
  even_m : Even m
  odd_deficit : Odd (N - m)
  even_Q : Even Q
  two_dvd : 2 ∣ q₀
  low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < N → X' i j = 0
  slice : ∀ u v : ℕ, 0 < u → u < N → u + v = N → X' u v = (-1) ^ (u + 1) * ε
  tangent : Tangent φ
  rep : ∀ i ≤ N, ∀ j ≤ N, X' i j = substXY φ (ent h.xM) i j
  odd : Odd s
  le : s ≤ N - m
  below : ∀ r < s, Odd r → coeff (r + 1) φ = 0

variable {F B : Diagram} {N m n Q t q₀ s : ℕ} {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField}
  {ε : HField} {φ : PowerSeries HField}

namespace Offsets

theorem two_le_Q (d : Offsets h m n Q t q₀ X' Y' ε φ s) : 2 ≤ Q := by
  have : Q ≠ 0 := by
    intro c
    apply d.data.activeX
    rw [c]
    unfold ent
    split_ifs
    exacts [h.xM_zero_row _, rfl]
  obtain ⟨k, hk⟩ := d.even_Q
  omega

private theorem row_zero (j : ℕ) : ent h.xM 0 j = 0 := by
  unfold ent
  split_ifs
  exacts [h.xM_zero_row _, rfl]

open private powC_overZ coeff_pow_odd constantCoeff_overZ subst_split
  from SkewExistenceAyb.Signal.Substitution

private theorem before (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    ∀ r < s, Odd r → coeff r (overZ φ) = 0 := fun r rs or => by
  rw [overZ, PowerSeries.coeff_mk]
  exact d.below r rs or

/-- An odd offset of the substitution below `s` vanishes. -/
private theorem powC_below (d : Offsets h m n Q t q₀ X' Y' ε φ s) {i p : ℕ} (pi : p ≤ i)
    (o : Odd (i - p)) (lt : i - p < s) : powC φ i p = 0 := by
  have w0 := constantCoeff_overZ d.tangent
  rw [powC_overZ d.tangent pi]
  exact (coeff_pow_odd w0 d.odd d.before p).2 _ lt o

/-- The first odd offset of `φ^p` is `p α_s`. -/
private theorem powC_first (d : Offsets h m n Q t q₀ X' Y' ε φ s) {i p : ℕ} (e : i = p + s) :
    powC φ i p = p * coeff (s + 1) φ := by
  have w0 := constantCoeff_overZ d.tangent
  rw [powC_overZ d.tangent (by omega), show i - p = s by omega,
    (coeff_pow_odd w0 d.odd d.before p).1, overZ, PowerSeries.coeff_mk]

/-- The odd rows below `Q + s`. -/
theorem odd_rows (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    ∀ p, Odd p → p < Q + s → p < N → ∀ b ≤ N - p,
      ent h.xM p b = if b = N - p then ε else 0 := by
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => d.data.vX i j hi hj c
  have keep := changed_low d.changed vX
  have low_row : ∀ p, 0 < p → p < Q → ∀ b ≤ N - p,
      ent h.xM p b = if b = N - p then (-1) ^ (p + 1) * ε else 0 :=
    fun p p0 pQ => low_rows d.mN d.data d.changed d.low d.slice p0 pQ
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro op pQ pN b
    induction b using Nat.strong_induction_on with
    | _ b ihb =>
      intro bN
      have p0 : 0 < p := op.pos
      rcases lt_trichotomy p Q with c | c | c
      · have := low_row p p0 c b bN
        rwa [(op.add_odd odd_one).neg_one_pow, one_mul] at this
      · exact absurd (c ▸ d.even_Q) (Nat.not_even_iff_odd.mpr op)
      -- the earlier rows do not enter
      have rest : ∑ p' ∈ range p, ∑ q ∈ range (b + 1),
          powC φ p p' * powC φ b q * ent h.xM p' q = 0 := by
        refine sum_eq_zero fun p' hp => sum_eq_zero fun q hq => ?_
        have pp := mem_range.mp hp
        have qb := mem_range.mp hq
        rcases Nat.even_or_odd p' with ep | op'
        · have od : Odd (p - p') := Nat.Odd.sub_even pp.le op ep
          rcases lt_or_ge (p - p') s with c' | c'
          · rw [d.powC_below pp.le od c', zero_mul, zero_mul]
          · rcases Nat.eq_zero_or_pos p' with z | pos
            · rw [z, row_zero, mul_zero]
            · rw [low_row p' pos (by omega) q (by omega), ite_eq_right (by omega), mul_zero]
        · rw [ih p' pp op' (by omega) (by omega) q (by omega), ite_eq_right (by omega),
            mul_zero]
      have split := subst_split φ (ent h.xM) (i := p) (j := b)
        (powC_self d.tangent.1 d.tangent.2 p)
      rw [← d.rep p pN.le b (by omega), rest, add_zero, sum_range_succ,
        powC_self d.tangent.1 d.tangent.2, one_mul] at split
      have earlier : ∑ q ∈ range b, powC φ b q * ent h.xM p q = 0 := by
        refine sum_eq_zero fun q hq => ?_
        have := mem_range.mp hq
        rw [ihb q this (by omega), ite_eq_right (by omega), mul_zero]
      rw [earlier, zero_add] at split
      rw [← split]
      split_ifs with c'
      · have := d.slice p b p0 pN (by omega)
        rwa [(op.add_odd odd_one).neg_one_pow, one_mul] at this
      · have lt : p + b < N := by omega
        have := d.mN
        rcases lt_trichotomy (p + b) m with c'' | c'' | c''
        · rw [keep p b (by omega) (by omega) c''.le]
          exact vX p b (by omega) (by omega) c''
        · rw [keep p b (by omega) (by omega) c''.le, show b = m - p by omega]
          by_contra ne
          exact Nat.not_even_iff_odd.mpr op (source_even d.data d.two_dvd p (by omega) ne)
        · exact d.low p (by omega) b (by omega) c'' lt

/-- The row `Q`, after the substitution: only the source survives before the total `N`. -/
private theorem changed_row_Q (d : Offsets h m n Q t q₀ X' Y' ε φ s) {j : ℕ} (lt : Q + j < N) :
    ∑ q ∈ range (j + 1), powC φ j q * ent h.xM Q q
      = if j = m - Q then ent h.xM Q (m - Q) else 0 := by
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => d.data.vX i j hi hj c
  have keep := changed_low d.changed vX
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have rest : ∑ p ∈ range Q, ∑ q ∈ range (j + 1),
      powC φ Q p * powC φ j q * ent h.xM p q = 0 := by
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    have pQ := mem_range.mp hp
    have qj := mem_range.mp hq
    rcases Nat.eq_zero_or_pos p with z | pos
    · rw [z, row_zero, mul_zero]
    · rw [low_rows d.mN d.data d.changed d.low d.slice pos pQ q (by omega),
        ite_eq_right (by omega), mul_zero]
  have split := subst_split φ (ent h.xM) (i := Q) (j := j)
    (powC_self d.tangent.1 d.tangent.2 Q)
  rw [rest, add_zero, ← d.rep Q (by omega) j (by omega)] at split
  rw [← split]
  rcases lt_trichotomy (Q + j) m with c | c | c
  · rw [ite_eq_right (by omega), keep Q j (by omega) (by omega) c.le]
    exact vX Q j (by omega) (by omega) c
  · rw [ite_eq_left (by omega), keep Q j (by omega) (by omega) c.le, show j = m - Q by omega]
  · rw [ite_eq_right (by omega)]
    exact d.low Q (by omega) j (by omega) c lt

/-- **The leading point**: the row `Q + s` of `[X]` begins at the column `m - Q`, with the entry
`-Q α_s a_Q`, to which `ε` is added if `s = N - m`. -/
theorem leading_point (d : Offsets h m n Q t q₀ X' Y' ε φ s) :
    (∀ b < m - Q, ent h.xM (Q + s) b = 0) ∧
      ent h.xM (Q + s) (m - Q)
        = (if s = N - m then ε else 0) - Q * coeff (s + 1) φ * ent h.xM Q (m - Q) := by
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have Q2 := d.two_le_Q
  have mN := d.mN
  have sle := d.le
  have s0 : 0 < s := d.odd.pos
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => d.data.vX i j hi hj c
  have keep := changed_low d.changed vX
  set i := Q + s with hi
  have oi : Odd i := d.even_Q.add_odd d.odd
  have iN : i < N := by omega
  -- the row `i` after the substitution
  have row : ∀ j ≤ m - Q, ∑ q ∈ range (j + 1), powC φ j q * ent h.xM i q
      + Q * coeff (s + 1) φ * (if j = m - Q then ent h.xM Q (m - Q) else 0) = X' i j := by
    intro j jm
    have rest : ∑ p ∈ range i, ∑ q ∈ range (j + 1), powC φ i p * powC φ j q * ent h.xM p q
        = powC φ i Q * ∑ q ∈ range (j + 1), powC φ j q * ent h.xM Q q := by
      rw [sum_eq_single Q]
      · rw [mul_sum]
        exact sum_congr rfl fun q _ => mul_assoc _ _ _
      · intro p hp pQ
        have pi := mem_range.mp hp
        refine sum_eq_zero fun q hq => ?_
        have qj := mem_range.mp hq
        rcases Nat.even_or_odd p with ep | op
        · have od : Odd (i - p) := Nat.Odd.sub_even pi.le oi ep
          rcases lt_trichotomy (i - p) s with c | c | c
          · rw [d.powC_below pi.le od c, zero_mul, zero_mul]
          · exact absurd (show p = Q by omega) pQ
          · rcases Nat.eq_zero_or_pos p with z | pos
            · rw [z, row_zero, mul_zero]
            · rw [low_rows d.mN d.data d.changed d.low d.slice pos (by omega) q (by omega),
                ite_eq_right (by omega), mul_zero]
        · rw [d.odd_rows p op (by omega) (by omega) q (by omega), ite_eq_right (by omega),
            mul_zero]
      · exact fun c => absurd (mem_range.mpr (by omega)) c
    have split := subst_split φ (ent h.xM) (i := i) (j := j) (powC_self d.tangent.1 d.tangent.2 i)
    rw [← d.rep i iN.le j (by omega), rest, d.changed_row_Q (by omega),
      d.powC_first (show i = Q + s from hi)] at split
    exact split.symm
  have zero : ∀ b < m - Q, ent h.xM i b = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro bm
      have e := row b bm.le
      rw [ite_eq_right bm.ne, mul_zero, add_zero, sum_range_succ,
        powC_self d.tangent.1 d.tangent.2, one_mul, sum_eq_zero, zero_add] at e
      swap
      · intro q hq
        have := mem_range.mp hq
        rw [ih q this (by omega), mul_zero]
      rw [e]
      have lt : i + b < N := by omega
      rcases lt_trichotomy (i + b) m with c | c | c
      · rw [keep i b (by omega) (by omega) c.le]
        exact vX i b (by omega) (by omega) c
      · rw [keep i b (by omega) (by omega) c.le, show b = m - i by omega]
        by_contra ne
        exact Nat.not_even_iff_odd.mpr oi (source_even d.data d.two_dvd i (by omega) ne)
      · exact d.low i (by omega) b (by omega) c lt
  refine ⟨zero, ?_⟩
  have e := row (m - Q) le_rfl
  rw [ite_eq_left rfl, sum_range_succ, powC_self d.tangent.1 d.tangent.2, one_mul, sum_eq_zero,
    zero_add] at e
  swap
  · intro q hq
    have := mem_range.mp hq
    rw [zero q this, mul_zero]
  have value : X' i (m - Q) = if s = N - m then ε else 0 := by
    split_ifs with c
    · have := d.slice i (m - Q) oi.pos iN (by omega)
      rwa [(oi.add_odd odd_one).neg_one_pow, one_mul] at this
    · exact d.low i iN.le (m - Q) (by omega) (by omega) (by omega)
  rw [← value, ← e, add_sub_cancel_right]

open private sign_of_row_one from SkewExistenceAyb.Signal.Reduction

/-- **No bad date before `Q + s`**: `ε = ±1`, and on the order with diagonal one both tested
signals vanish at every odd date below `Q + s`. -/
theorem no_bad_date (d : Offsets h m n Q t q₀ X' Y' ε φ s) (ε0 : ε ≠ 0) :
    (ε = 1 ∧ ∀ r < Q + s, r < N → Odd r → vA h.left r = 0 ∧ uA h.right r = 0) ∨
      (ε = -1 ∧ ∀ r < Q + s, r < N → Odd r → vA h.right r = 0 ∧ uA h.left r = 0) := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have s0 : 0 < s := d.odd.pos
  have N2 : 2 ≤ N := by omega
  have rows : ∀ r, Odd r → r < Q + s → r < N →
      ∀ b ≤ N - r, ent h.xM r b = if b = N - r then ε else 0 := d.odd_rows
  have one := rows 1 odd_one (by omega) (by omega)
  have noOpen : ∀ (r : ℕ), Odd r → r < Q + s → r < N → ∀ (l : ℕ) (I I' : Diagram),
      ItemOf F r l I → ItemOf B r l I' → 0 < l → ∀ (hI : IsConnectedSkew I)
        (hI' : IsConnectedSkew I'), chi hI' = chi hI → False := by
    intro r or rQ rN l I I' hI hI' l0 cI cI' monic
    have box := opening_box h hI hI' l0 monic ε0 one (rows r or rQ rN)
    have rl : r + l < N := h.span_left ▸ hI.lt_span
    have changed := changed_box d.changed box (r + 1) le_rfl (N - r - 1) le_rfl
    rw [ite_eq_left ⟨rfl, rfl⟩, d.slice (r + 1) (N - r - 1) (by omega) (by omega) (by omega),
      show r + 1 + 1 = r + 2 by omega, (or.add_even even_two).neg_one_pow] at changed
    have : (2 : HField) * ε = 0 := by linear_combination -changed
    exact mul_ne_zero two_ne_zero ε0 this
  have sign := sign_of_row_one h N2 ε0 one fun hI hI' l0 cI cI' e =>
    noOpen 1 odd_one (by omega) (by omega) _ _ _ hI hI' l0 cI cI' e
  have good : ∀ {F' B' : Diagram} (h' : Coequal F' B' N),
      (∀ r, Odd r → r < Q + s → r < N → ∀ b ≤ N - r,
        ent h'.xM r b = if b = N - r then 1 else 0) →
      (∀ (r : ℕ), Odd r → r < Q + s → r < N → ∀ (l : ℕ) (I I' : Diagram) (hI : ItemOf F' r l I)
        (hI' : ItemOf B' r l I'), 0 < l → chi hI'.connected = chi hI.connected → False) →
      ∀ r < Q + s, r < N → Odd r → vA h'.left r = 0 ∧ uA h'.right r = 0 := by
    intro F' B' h' row no r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro rQ rN or
      by_contra c
      have bad : vA h'.left r ≠ 0 ∨ uA h'.right r ≠ 0 := by
        by_contra q
        push Not at q
        exact c q
      have rr := row r or rQ rN
      obtain ⟨l, I, I', hI, hI', l0, monic⟩ := first_bad_opening h' or rN
        (fun r' lt o => ih r' lt (by omega) (by omega) o) bad
        (fun j hj jN => by rw [rr (N - j) (by omega), ite_eq_right (by omega)])
        (by rw [rr (N - r) le_rfl, ite_eq_left rfl])
      exact no r or rQ rN l I I' hI hI' l0 monic
  rcases sign with e | e
  · refine Or.inl ⟨e, good h (fun r or rQ rN b hb => by rw [rows r or rQ rN b hb, e]) ?_⟩
    intro r or rQ rN l I I' hI hI' l0 monic
    exact noOpen r or rQ rN l I I' hI hI' l0 _ _ monic
  · refine Or.inr ⟨e, good h.swap (fun r or rQ rN b hb => ?_) ?_⟩
    · rw [h.ent_swap, rows r or rQ rN b hb, e]
      split_ifs
      · rw [neg_neg]
      · rw [neg_zero]
    · intro r or rQ rN l I I' hI hI' l0 monic
      exact noOpen r or rQ rN l I' I hI' hI l0 _ _ monic.symm

end Offsets

end SkewExistenceAyb.Signal2
