/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsFixedArms

/-! # The actual terminal contact in the two-caps test

At the closing of the second arm its multiplier vanishes by skewness. The
true closing entry is retained; it is not identified with an initial column.
-/

namespace SkewExistenceAyb.Placements.TwoCapsContact

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- At `J+s+v=l` in `eq:cap-arms`, the two actual profile values in the
second moving multiplier are skew mates. -/
theorem terminal_multiplier (B : Board HField) {J q s v : ℕ}
    (hq : q = B.e+s) (hJ : J ≤ B.l) (hqfit : q ≤ B.l)
    (terminal : J+s+v = B.l) :
    B.arm v (B.l-J) + B.arm v (B.l-q) = 0 := by
  have H := B.arm_skew (u := v) (i := B.l-J) (j := B.l-q) (by omega)
  rw [H, neg_add_cancel]

/-- At the opening of the first arm, `x-v=0`, the first multiplier also
vanishes by the actual skew profile. -/
theorem opening_multiplier (B : Board HField) {I q s v : ℕ}
    (hq : q = B.e+s) (hI : I = s+v) (hqfit : q ≤ B.l) :
    B.arm v I + B.arm v (B.l-q) = 0 := by
  have H := B.arm_skew (u := v) (i := I) (j := B.l-q) (by omega)
  rw [H, neg_add_cancel]

/-- At the true terminal the entire second moving term is zero, while the
actual terminal entry itself is not modified. -/
theorem terminal_second_term (B : Board HField) {I J q s v : ℕ}
    (hq : q = B.e+s) (hJ : J ≤ B.l) (hqfit : q ≤ B.l)
    (terminal : J+s+v = B.l) :
    (B.arm v (B.l-J) + B.arm v (B.l-q)) *
      B.ent I (J+s+v) = 0 := by
  rw [terminal_multiplier B hq hJ hqfit terminal, zero_mul]

/-- In the final-head contact range, the second moving interval can reach the
true terminal exactly; its coefficient then vanishes, with the closing entry
left untouched. -/
theorem final_head_contact (B : Board HField) {t c J q s v : ℕ}
    (span : B.l = t+c) (hq : q = B.e+s) (hqfit : q ≤ B.l)
    (_inHead : t ≤ J) (beforeClose : J < t+c) (landing : J+s+v = t+c) :
    B.arm v (B.l-J) + B.arm v (B.l-q) = 0 := by
  exact terminal_multiplier B hq (by omega) hqfit (by omega)

/-- At any contact grade with `q<T+v`, both fixed intervals really clip. Thus
only the grades `T+v≤q` can require a low-factor fixed-arm comparison. -/
theorem contact_negative_grade_clips (B : Board HField) {q T v : ℕ}
    (negative : q < T+v) :
    B.ent ((q : ℤ)-T-v) q = 0 ∧
    B.ent ((B.l : ℤ)-q) ((B.l : ℤ)-q+T+v) = 0 := by
  constructor
  · unfold Board.ent cint
    rw [ite_eq_right (by omega)]
  · unfold Board.ent cint
    rw [ite_eq_right (by omega)]

/-- Actual fixed-entry comparison inside a matched item. The two genuine row
and column factors agree in the indicated ranges by the reach theorem; the
only remaining input is equality of the two intrinsic kernels on the exact
finite block consumed by local-block conjugation. -/
theorem matched_fixed_entry {F G D D' : Diagram} {N A L e x y : ℕ}
    {h : Coequal F G N} (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE e) (xfit : x+e < L) (yfit : y+e < L)
    (common : ∀ p ≤ x, ∀ q ≤ y, ent M.coequal.xM p q = 0) :
    ent (cM h.right h.span_right) (A+x) (N-(A+L-y)) =
      ent (cM h.left h.span_left) (A+x) (N-(A+L-y)) := by
  have H := M.diff (x := x) (y := y) (by omega) (by omega)
    (fun i hi => M.reach_nu reach i (by omega))
    (fun i hi => M.reach_mu reach i (by omega))
  have Hzero : (∑ p ∈ Finset.range (x+1), ∑ q ∈ Finset.range (y+1),
      coeff (x-p) (M.left.nu h.left) * coeff (y-q) (M.left.mu h.left) *
        ent M.coequal.xM p q) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Finset.sum_eq_zero
    intro q hq
    rw [common p (by have := Finset.mem_range.mp hp; omega) q
      (by have := Finset.mem_range.mp hq; omega), mul_zero]
  rw [Hzero, h.ent_xM, sub_eq_zero] at H
  exact H

/-- The first fixed arm `(q-T-v,q)` is comparable by the actual low
item factors exactly when its two endpoints lie in a common matched item,
the indicated offsets fit, and the finite intrinsic block is common. -/
theorem opening_fixed_from_common_item {F G D D' : Diagram}
    {N A L e q T v : ℕ} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A L) (reach : h.ReachLE e)
    (nonnegative : T+v ≤ q) (left : A ≤ q-T-v) (right : q ≤ A+L)
    (xfit : q-T-v-A+e < L) (yfit : A+L-q+e < L)
    (common : ∀ p ≤ q-T-v-A, ∀ j ≤ A+L-q, ent M.coequal.xM p j = 0) :
    ent (cM h.right h.span_right) (q-T-v) (N-q) =
      ent (cM h.left h.span_left) (q-T-v) (N-q) := by
  have H := matched_fixed_entry M reach xfit yfit common
  have hN : A+L < N := h.span_left ▸ M.left.lt_span
  convert H using 1 <;> congr 2 <;> omega

/-- The other fixed arm `(N-q,N-q+T+v)` has its own condition: its endpoints
must lie in an actual common item near the opposite end. The theorem does not
infer that condition from the opening fixed-arm comparison. -/
theorem closing_fixed_from_common_item {F G D D' : Diagram}
    {N A L e q T v : ℕ} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A L) (reach : h.ReachLE e)
    (qfit : q ≤ N) (left : A ≤ N-q) (right : N-q+T+v ≤ A+L)
    (xfit : N-q-A+e < L) (yfit : A+L-(N-q+T+v)+e < L)
    (common : ∀ p ≤ N-q-A, ∀ j ≤ A+L-(N-q+T+v), ent M.coequal.xM p j = 0) :
    ent (cM h.right h.span_right) (N-q) (N-(N-q+T+v)) =
      ent (cM h.left h.span_left) (N-q) (N-(N-q+T+v)) := by
  have H := matched_fixed_entry M reach xfit yfit common
  have hN : A+L < N := h.span_left ▸ M.left.lt_span
  convert H using 1 <;> congr 2 <;> omega

/-- The real low-unit identity from `eq:cap-compensator`. It is an equality of
series coefficients below `t`, not an equality of terminal kernel columns. -/
theorem cap_low_units {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (first : ∀ a < N-(t+c), ent E.pair.xM t a = 0) :
    ∀ k < t, coeff k (wS E.left * (wS E.pair.left)⁻¹) =
      coeff k (uS (isConnectedSkew_rotate E.right) * (uS E.left)⁻¹) := by
  obtain ⟨_, α, _, _, _, _, low⟩ := Layers.cap_input E
  exact (low first).1

/-- Any common low-degree convolution may use either of the two real units in
`eq:cap-compensator`; no equality beyond the cap's measured range is asserted. -/
theorem cap_low_units_convolved {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (first : ∀ a < N-(t+c), ent E.pair.xM t a = 0)
    (g : PowerSeries HField) {k : ℕ} (hk : k < t) :
    coeff k ((wS E.left * (wS E.pair.left)⁻¹) * g) =
      coeff k ((uS (isConnectedSkew_rotate E.right) * (uS E.left)⁻¹) * g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [cap_low_units E first ij.1 (by omega)]

/-- `ReachLE` supplies exactly the nonnegative board reach test when the
measured reach fits the actual span. -/
theorem board_reach_of_actual {F G : Diagram} {N e : ℕ} {h : Coequal F G N}
    (reach : h.ReachLE e) (fit : e ≤ N) :
    ∀ i j, i+j+e < N → ent h.xM i j = 0 := by
  intro i j hij
  exact reach i j (by omega) (by omega) (by omega)

/-- The before-cut of the ambient natural head is also an actual cut in its
end cap, because their words agree strictly before `t`. -/
theorem cap_before_cut {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) : IsCut P (t-1) := by
  have ht := E.capF.pos
  refine ⟨?_, ?_⟩
  · rw [E.capF.span_P]
    omega
  · rw [← E.capF.cut_before]
    unfold heightB wordHeight
    apply Finset.sum_congr rfl
    intro i hi
    have ilt := Finset.mem_range.mp hi
    rw [(E.capF.agree i (by omega)).1, (E.capF.agree i (by omega)).2]

/-- In the actual cap, the first moving interval crosses the genuine before-cut
and the second reaches the genuine terminal with zero multiplier. -/
theorem actual_contact_moving_terms
    {F G P Zs : Diagram} {N t c a : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (reach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    {x s J v : ℕ} (before : x+s < t) (inHead : t ≤ J)
    (beforeClose : J < t+c) (dirfit : (c-a)+s ≤ t+c)
    (landing : J+s+v = t+c) :
    let hr := board_reach_of_actual reach (by omega)
    let B := (Layers.cap_input E).1.turn.board (c-a) hr
    B.ent ((x : ℤ)-v) J = 0 ∧
      B.arm v (B.l-J) + B.arm v (B.l-((c-a)+s)) = 0 := by
  constructor
  · apply TwoCapsEndTests.clipped_crossing
      (q := t) _ E.capF.pos (cap_before_cut E) <;> omega
  · apply final_head_contact
    · rfl
    · rfl
    · exact dirfit
    · exact inHead
    · exact beforeClose
    · exact landing

/-- At the contact grade the actual four-arm expression reduces to its two
fixed terms: the first moving entry crosses the cap cut, and the second
multiplier vanishes at the true closing. -/
theorem actual_contact_arms
    {F G P Zs : Diagram} {N t c a : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (reach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (dirfit : (c-a)+s ≤ t+c)
    (landing : x+T+s+v = t+c) :
    let hr := board_reach_of_actual reach (by omega)
    let B := (Layers.cap_input E).1.turn.board (c-a) hr
    B.arms x T ((c-a)+s) (x+s) (x+T) v =
      TwoCapsFixedArms.fixedTerm B (x+s) (x+T) ((c-a)+s) T v := by
  have H := actual_contact_moving_terms E reach before inHead beforeClose dirfit landing
  dsimp only at H ⊢
  unfold Board.arms TwoCapsFixedArms.fixedTerm
  rw [H.1, H.2, mul_zero, zero_mul]
  simp

/-- The real final-head contact for a matched end cap: both leaf gauges are
calibrated, the second moving multiplier is zero at its true closing, and the
actual low units may be convolved below `t`. No equality of closing columns is
used. -/
theorem actual_terminal_contact
    {F G P Zs D D' : Diagram} {N t b c d a A : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (f : ℕ → ZMod b → HField)
    (C : CapLists (Layers.cap_input E).1 t b c d a f)
    (M : Matched (D := D) (D' := D') (Layers.cap_input E).1.turn A (b+c))
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (aligned : d ∣ A) (pitch : b ∣ t)
    (first : ∀ x < N-(t+c), ent E.pair.xM t x = 0)
    {J s v : ℕ} (inHead : t ≤ J) (beforeClose : J < t+c)
    (dirfit : (c-a)+s ≤ t+c) (landing : J+s+v = t+c) :
    let hr := board_reach_of_actual capReach (by omega)
    let B := (Layers.cap_input E).1.turn.board (c-a) hr
    (coeff 0 (M.left.nu (Layers.cap_input E).1.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu (Layers.cap_input E).1.turn.left) = 0) ∧
    (coeff 0 (M.left.mu (Layers.cap_input E).1.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.mu (Layers.cap_input E).1.turn.left) = 0) ∧
    (B.arm v (B.l-J) + B.arm v (B.l-((c-a)+s)) = 0) ∧
    (∀ g : PowerSeries HField, ∀ k < t,
      coeff k ((wS E.left * (wS E.pair.left)⁻¹) * g) =
        coeff k ((uS (isConnectedSkew_rotate E.right) * (uS E.left)⁻¹) * g)) := by
  have gauges := TwoCapsTurnedGauge.both_end_parent_gauges f C M capReach aligned rfl pitch
  refine ⟨gauges.1, gauges.2, ?_, ?_⟩
  · apply final_head_contact
    · rfl
    · rfl
    · exact dirfit
    · exact inHead
    · exact beforeClose
    · exact landing
  · intro g k hk
    exact cap_low_units_convolved E first g hk

end SkewExistenceAyb.Placements.TwoCapsContact
