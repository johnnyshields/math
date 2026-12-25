/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapRegular
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The singular classes at `H < t`

The paragraph around `eq:singular-old` in `subsec:later-measure`, at a cost `s = H - δ + γ ≠ t`
with the proved regular steps of `Cycle.regular_multiple`.

* `Sites` : `Q`, the first site of the older leading carrier;
* `Cycle.singular` : `eq:singular-old`;
* `Cycle.exists_anchor` : the postcomposition setting `B^β_{H+Q} = B^β_H`;
* `Cycle.Q_step` : from that anchor, the true `Q`-step of `C^s`;
* `Cycle.interior` : `B^β_{H+x} = B^β_H` for the multiples `x` of `p` up to `n - H - p`, by the
  mean over the lifts of an active level;
* `Cycle.interior_reflected` : the same on the class of `-β`;
* `sites_witness` : the sites on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]

/-- `Q` is the first site of the older leading carrier `a_x = X (n - H - x) x`. -/
structure Sites (X : ℕ → ℕ → K) (n H p Q : ℕ) : Prop where
  Q_pos : 0 < Q
  p_Q : p ∣ Q
  big : 2 * Q + p ≤ n - H
  lead : X (n - H - Q) Q ≠ 0
  first : ∀ x, 0 < x → x < Q → X (n - H - x) x = 0

namespace Cycle

variable {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s γ : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- **`eq:singular-old`**, with the regular steps of `Cycle.regular_multiple`. -/
theorem singular [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ)
    (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ) {x : ℕ} (x0 : 0 < x)
    (px : p ∣ x) {j k : ℤ} (j0 : -(e : ℤ) ≤ j) (j1 : j + x ≤ n) (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n)
    (Hx : (H : ℤ) + x ≤ n) (sum : j + k = n - H - (γ - δ) - x) (oj : ¬(p : ℤ) ∣ j - H)
    (ok : ¬(p : ℤ) ∣ k - H) :
    tabX X n H 0 (H + x) * (tabC Y n s j - tabC Y n s (j + x))
      + (tabC Y n 0 j - tabC Y n 0 (j + s))
          * (tabX X n H s (H + x) - tabX X n H s H) = 0 :=
  S.toSigned.singular_old hs st E.ih E.Cper E.Bper x0 px
    (fun _ y0 y1 y2 oH oβ => S.regular_multiple hs st ne E px y0 y1 y2 oH oβ)
    j0 j1 k0 k1 Hx sum oj ok

/-- **The postcomposition at order `s`** sets `B^β_{H+Q} = B^β_H`: the slope is `Q a_Q`, and the
other source is off the carrier since `0 < s < p`. -/
theorem exists_anchor [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (hs : s = H - δ + γ) (st : s ≤ t + e) :
    ∃ θ : K, tabX (substXY (shift θ s) X) n H s (H + Q)
      = tabX (substXY (shift θ s) X) n H s H := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have s0 : 0 < s := by omega
  have sp : s < p := by omega
  have src : ∀ q, p ∣ q → q + s ≤ n - H → X (n - H - q - s) (q + s) = 0 := by
    intro q pq _
    by_contra c
    rw [Nat.sub_sub] at c
    have h := (Nat.dvd_add_right pq).1 (S.col_supp _ c)
    have := Nat.le_of_dvd s0 h
    omega
  have value : ∀ (θ : K) (q : ℕ), p ∣ q → q + s ≤ n - H →
      tabX (substXY (shift θ s) X) n H s (H + q)
        = tabX X n H s (H + q) + θ * q * X (n - H - q) q := by
    intro θ q pq hq
    have F' := substXY_fresh (φ := shift θ s) (ψ := PowerSeries.X) (constantCoeff_shift θ s)
      PowerSeries.constantCoeff_X (coeff_one_shift θ (show 1 ≤ s from s0))
      PowerSeries.coeff_one_X (r := s) s0 (δ := θ)
      (fun k hk => by
        rw [coeff_shift, PowerSeries.coeff_X, ite_eq_right (show k ≠ s + 1 by omega), add_zero])
      (by rw [coeff_shift, PowerSeries.coeff_X, ite_eq_right (show s + 1 ≠ 1 by omega),
        ite_eq_left rfl])
      (M := X) (m := n - H) (Q := q) (by omega) S.band.X_low (fun _ => src q pq hq)
    rw [substXY_X, sub_eq_iff_eq_add'] at F'
    have e1 : ∀ M : ℕ → ℕ → K, tabX M n H s (H + q) = M (n - H - q) (q + s) := by
      intro M
      unfold tabX zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    rw [e1, e1, F']
  have HL := S.HL
  have h0 : ∀ θ : K, tabX (substXY (shift θ s) X) n H s H = tabX X n H s H := by
    intro θ
    have h := value θ 0 (dvd_zero p) (by omega)
    simpa only [Nat.cast_zero, add_zero, mul_zero, zero_mul] using h
  have slope : (Q : K) * X (n - H - Q) Q ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 T.Q_pos.ne') T.lead
  refine ⟨(tabX X n H s H - tabX X n H s (H + Q)) / (Q * X (n - H - Q) Q), ?_⟩
  rw [h0, value _ Q T.p_Q (by omega), mul_assoc, div_mul_cancel₀ _ slope, add_sub_cancel]

/-- The facts about a moved active level `j` which the `Q`-step and the mean use: all its lifts
by multiples of `p` are off `H` and `-s`, and the leading multiplier is the same on them. -/
private theorem lift_facts (S : Cycle X Y n e H δ d t p L f F) (hs : s = H - δ + γ)
    (st : s ≤ t + e) {j : ℕ} (tj : t ≤ j) (jup : j + t ≤ L + H)
    (off : (j : ZMod L) + (s : ZMod L) ≠ 0) (κ : ℕ) :
    ¬(p : ℤ) ∣ ((j + κ * p : ℕ) : ℤ) - H ∧ ¬(p : ℤ) ∣ ((j + κ * p : ℕ) : ℤ) + (s : ℤ) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have pk : (p : ℤ) ∣ (κ : ℤ) * p := dvd_mul_left _ _
  constructor
  · intro c
    have h := c.sub pk
    rw [show ((j + κ * p : ℕ) : ℤ) - H - (κ : ℤ) * p = j - H by push_cast; ring] at h
    have := Int.le_of_dvd (by omega) h
    omega
  · intro c
    have h := c.sub pk
    rw [show ((j + κ * p : ℕ) : ℤ) + s - (κ : ℤ) * p = ((j + s : ℕ) : ℤ) by push_cast; ring] at h
    have h' : (L : ℤ) ∣ ((j + s : ℕ) : ℤ) := (Int.natCast_dvd_natCast.2 S.L_p).trans h
    have h'' := (ZMod.natCast_eq_zero_iff (j + s) L).2 (Int.natCast_dvd_natCast.1 h')
    rw [Nat.cast_add] at h''
    exact off h''

/-- **The `Q`-step.**  With `B^β_{H+Q} = B^β_H`, `eq:singular-old` at `x = Q` is a true step of
`C^s`. -/
theorem Q_step [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) {y : ℤ} (y0 : -(e : ℤ) ≤ y)
    (y1 : y + Q ≤ (n : ℤ) - H - (γ - δ) + e) (oH : ¬(p : ℤ) ∣ y - H)
    (os : ¬(p : ℤ) ∣ y + (s : ℤ)) : tabC Y n s (y + Q) = tabC Y n s y := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have Q0 := T.Q_pos
  have pQ := Nat.le_of_dvd Q0 T.p_Q
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have pQ' : (p : ℤ) ∣ Q := Int.natCast_dvd_natCast.2 T.p_Q
  set k : ℤ := (n : ℤ) - H - (γ - δ) - Q - y with hk
  have ok : ¬(p : ℤ) ∣ k - H := fun c => os (by
    have h := (pm.sub pQ').sub c
    rwa [show (n : ℤ) - H - Q - (k - H) = y + s by omega] at h)
  have P := S.singular hs st ne E Q0 T.p_Q (j := y) (k := k) y0 (by omega) (by omega)
    (by omega) (by omega) (by omega) oH ok
  rw [anchor, sub_self, mul_zero, add_zero] at P
  have a0 : tabX X n H 0 (H + Q) ≠ 0 := by
    have e1 : tabX X n H 0 (H + Q) = X (n - H - Q) Q := by
      unfold tabX zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    rw [e1]
    exact T.lead
  exact (sub_eq_zero.1 ((mul_eq_zero.1 P).resolve_left a0)).symm

/-- **Interior constancy on the class of `H`**: average `eq:singular-old` over the lifts below `Q`
of an active level moved by `s`.  The current terms cancel by the `Q`-step.  An active `x` is at
most `n - H - Q`, so all lifts fit; at an inactive `x` the first lift is enough. -/
theorem interior [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t) (E : Earlier X Y n e H δ d t p s γ)
    (anchor : tabX X n H s (H + Q) = tabX X n H s H) {x : ℕ} (x0 : 0 < x) (px : p ∣ x)
    (xm : x + p ≤ n - H) : tabX X n H s (H + x) = tabX X n H s H := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have Q0 := T.Q_pos
  have pQ := Nat.le_of_dvd Q0 T.p_Q
  have p0 : 0 < p := by omega
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have : NeZero L := ⟨by omega⟩
  have s0 : (s : ZMod L) ≠ 0 := fun c => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s L).1 c)
    omega
  obtain ⟨j, jL, tj, jup, Cj, moved, off, -⟩ := S.exists_moved s0
  -- the leading multiplier is the same on the lifts
  have land : tabC Y n 0 ((j : ℤ) + s) = F ((j : ZMod L) + s) := by
    rw [← Nat.cast_add, S.cycle _ (by omega), Nat.cast_add]
  have mult : tabC Y n 0 j - tabC Y n 0 ((j : ℤ) + s) ≠ 0 := by
    rw [land, Cj]
    exact sub_ne_zero.2 moved
  have C_lift : ∀ κ : ℕ, j + κ * p + s ≤ n → tabC Y n 0 ((j + κ * p : ℕ) : ℤ)
      - tabC Y n 0 (((j + κ * p : ℕ) : ℤ) + s)
      = tabC Y n 0 j - tabC Y n 0 ((j : ℤ) + s) := by
    intro κ h
    have h1 := S.C_mul (x := (j : ℤ)) (by omega) κ (by exact_mod_cast (by omega : j + κ * p ≤ n))
    have h2 := S.C_mul (x := (j : ℤ) + s) (by omega) κ
      (by exact_mod_cast (by omega : j + s + κ * p ≤ n))
    rw [show ((j + κ * p : ℕ) : ℤ) = (j : ℤ) + κ * p by push_cast; ring, h1,
      show (j : ℤ) + κ * p + s = j + s + κ * p by ring, h2]
  -- `eq:singular-old` at a lift
  have at_lift : ∀ κ : ℕ, j + κ * p + x + t ≤ n →
      j + κ * p + s ≤ n → tabX X n H 0 (H + x)
        * (tabC Y n s ((j + κ * p : ℕ) : ℤ) - tabC Y n s (((j + κ * p : ℕ) : ℤ) + x))
      + (tabC Y n 0 j - tabC Y n 0 ((j : ℤ) + s))
          * (tabX X n H s (H + x) - tabX X n H s H) = 0 := by
    intro κ jx fs
    obtain ⟨oH, os⟩ := S.lift_facts hs st tj jup off κ
    set y : ℤ := ((j + κ * p : ℕ) : ℤ) with hy
    set k : ℤ := (n : ℤ) - H - (γ - δ) - x - y with hk
    have ok : ¬(p : ℤ) ∣ k - H := fun c => os (by
      have h := (pm.sub (Int.natCast_dvd_natCast.2 px)).sub c
      rwa [show (n : ℤ) - H - x - (k - H) = y + s by omega] at h)
    have P := S.singular hs st ne E x0 px (j := y) (k := k) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) oH ok
    rwa [C_lift κ fs] at P
  -- conclude from the vanishing of the sum of the current differences
  have finish : ∀ N : ℕ, 0 < N → (∀ κ < N, j + κ * p + x + t ≤ n) →
      (∀ κ < N, j + κ * p + s ≤ n) →
      tabX X n H 0 (H + x) * ∑ κ ∈ range N,
        (tabC Y n s ((j + κ * p : ℕ) : ℤ) - tabC Y n s (((j + κ * p : ℕ) : ℤ) + x)) = 0 →
      tabX X n H s (H + x) = tabX X n H s H := by
    intro N N0 fit fs zero
    have total := sum_eq_zero (s := range N) fun κ hκ =>
      at_lift κ (fit κ (mem_range.1 hκ)) (fs κ (mem_range.1 hκ))
    rw [sum_add_distrib, ← mul_sum, zero, zero_add, sum_const, card_range, nsmul_eq_mul] at total
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 total).resolve_left
      (Nat.cast_ne_zero.2 N0.ne'))).resolve_left mult)
  by_cases active : tabX X n H 0 (H + x) = 0
  · have one : ∀ κ < 1, κ * p = 0 := fun κ hκ => by rw [show κ = 0 by omega, zero_mul]
    exact finish 1 Nat.one_pos (fun κ hκ => by have := one κ hκ; omega)
      (fun κ hκ => by have := one κ hκ; omega) (by rw [active, zero_mul])
  -- an active `x` is at most `n - H - Q`
  have xQ : x + Q ≤ n - H := by
    have e1 : tabX X n H 0 (H + x) = X (n - H - x) x := by
      unfold tabX zent
      rw [ite_eq_left (by omega)]
      congr 1 <;> omega
    rw [e1, S.band.X_skew] at active
    by_contra c
    rcases Nat.eq_zero_or_pos (n - H - x) with h | h
    · omega
    have h1 := T.first (n - H - x) h (by omega)
    rw [show n - H - (n - H - x) = x by omega] at h1
    exact active (by rw [h1, neg_zero])
  set N : ℕ := Q / p with hN
  have Np : N * p = Q := Nat.div_mul_cancel T.p_Q
  have N0 : 0 < N := Nat.div_pos pQ p0
  have lift : ∀ κ < N, κ * p + p ≤ Q := fun κ hκ => by
    have := Nat.mul_le_mul_right p (show κ + 1 ≤ N from hκ)
    rwa [add_mul, one_mul, Np] at this
  refine finish N N0 (fun κ hκ => by have := lift κ hκ; omega)
    (fun κ hκ => by have := lift κ hκ; omega) (mul_eq_zero_of_right _ ?_)
  -- shifting the lifts by `x` permutes them modulo `Q`
  obtain ⟨m, hm⟩ := px
  rw [mul_comm] at hm
  set h : ℕ → K := fun κ => tabC Y n s ((j + κ * p : ℕ) : ℤ) with hh
  have shifted : ∀ κ, tabC Y n s (((j + κ * p : ℕ) : ℤ) + x) = h (κ + m) := fun κ => by
    rw [hh]
    change _ = tabC Y n s ((j + (κ + m) * p : ℕ) : ℤ)
    congr 1
    rw [hm]
    push_cast
    ring
  have per : ∀ κ < m, h (N + κ) = h κ := fun κ hκ => by
    have h1 : κ * p + p ≤ x := by
      have := Nat.mul_le_mul_right p (show κ + 1 ≤ m from hκ)
      rwa [add_mul, one_mul, ← hm] at this
    obtain ⟨oH, os⟩ := S.lift_facts hs st tj jup off κ
    have step := S.Q_step T hs st ne E anchor (y := ((j + κ * p : ℕ) : ℤ)) (by omega)
      (by omega) oH os
    change tabC Y n s ((j + (N + κ) * p : ℕ) : ℤ) = tabC Y n s ((j + κ * p : ℕ) : ℤ)
    rw [← step]
    congr 1
    rw [← Np]
    push_cast
    ring
  have rotate : ∀ a ≤ m, ∑ κ ∈ range N, h (κ + a) = ∑ κ ∈ range N, h κ := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
      intro am
      have h1 := sum_range_succ' (fun κ => h (κ + a)) N
      rw [sum_range_succ] at h1
      simp only [zero_add] at h1
      rw [per a (by omega)] at h1
      rw [← ih (by omega)]
      simp only [show ∀ κ, κ + (a + 1) = κ + 1 + a from fun κ => by ring]
      exact (add_right_cancel h1).symm
  rw [sum_sub_distrib, sum_congr rfl fun κ _ => shifted κ, rotate m le_rfl]
  exact sub_self _

/-- **The class of `-β`**, by the reflection `B^β_i = -B^β_{n-β-i}`. -/
theorem interior_reflected [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (hs : s = H - δ + γ) (st : s ≤ t + e) (ne : s ≠ t)
    (E : Earlier X Y n e H δ d t p s γ) (anchor : tabX X n H s (H + Q) = tabX X n H s H) {x : ℕ}
    (x0 : 0 < x) (px : p ∣ x) (xm : x + p ≤ n - H) :
    tabX X n H s ((n : ℤ) - (γ - δ) - H - x) = -tabX X n H s H := by
  have conv : ∀ y : ℤ, tabX X n δ γ y = tabX X n H s y := fun y => by
    have := S.band.δ_le
    have := S.R_gt
    unfold tabX
    congr 1
    omega
  have h := S.band.Z_skew γ ((H : ℤ) + x)
  rw [conv, conv, S.interior T hs st ne E anchor x0 px xm,
    show (n : ℤ) + δ - γ - (H + x) = n - (γ - δ) - H - x by ring] at h
  rw [h, neg_neg]

end Cycle

open SignedWitness in
/-- **Non-vacuity of the sites** on the tables of `signed_witness`: `Q = 20`. -/
theorem sites_witness : Sites X 65 5 20 20 := by
  have col : ∀ x, x ≤ 20 → X (65 - 5 - x) x = a x := by
    intro x hx
    unfold X LagWitness.tab
    rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
  refine ⟨by omega, dvd_rfl, by omega, ?_, fun x x0 xQ => ?_⟩
  · rw [col 20 le_rfl]
    exact one_ne_zero
  · rw [col x xQ.le]
    unfold a
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end SkewExistenceAyb.TermWindows
