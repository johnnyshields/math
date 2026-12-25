/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.Alignment

/-!
# Proper alignment when the leading cycle has full period

Formalizes both assertions of `lem:proper-alignment` of
`shields-2026-skew-existence-ayb.tex` in the case `d = b`, where no growth is needed.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e b c : ℕ}

/-- The lists `f_u(i) = [X]_{i, i+e-u}`, `u < b`, on the proper pairs: each is given by a
function on `ℤ / b`, except at the inputs `0 mod b` when `b ∣ r + u`, `r = c - e`. -/
def FullLists {F G : Diagram} (h : Coequal F G N) (e b c : ℕ) (g : ℕ → ZMod b → HField) : Prop :=
  ∀ u < b, ∀ i, 1 ≤ i → u < i + e → i + e < N + u → i ≤ N →
    ¬ ((c : ZMod b) - e + u = 0 ∧ (i : ZMod b) = 0) → h.rx i (i + e - u) = g u i

theorem FullLists.turn {F G : Diagram} {h : Coequal F G N} {g : ℕ → ZMod b → HField}
    (H : FullLists h e b c g) : FullLists h.rot e b c (-g) := fun u hu i hi hue hiN hle hex => by
  rw [h.rx_rot, H u hu i hi hue hiN hle hex]; rfl

namespace LeadingCycle

variable {F G D D' : Diagram} {h : Coequal F G N} {B : ZMod b → HField}
  {g : ℕ → ZMod b → HField}

/-- **The row gauge is one through order `b - 1`.** -/
theorem nu_eq_one (H : LeadingCycle h e b c b B) (L : FullLists h e b c g)
    (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a) (hl : 2 * b + c ≤ l) :
    ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0 := by
  have heb := H.lt_step
  have : NeZero b := ⟨by omega⟩
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have haZ : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs0 hsb
  have sZ : (s : ZMod b) ≠ 0 := fun c0 => by
    have := Nat.le_of_dvd hs0 ((ZMod.natCast_eq_zero_iff _ _).mp c0)
    omega
  -- the one residue to be avoided
  set z₀ : ZMod b := if c < e then 0 else if c = e then -(s : ZMod b) else (c : ZMod b) - e
    with hz₀
  obtain ⟨ρ, hρ, hBρ, hmove⟩ : ∃ ρ, ρ ≠ z₀ ∧ B ρ ≠ 0 ∧ B (ρ + s) ≠ B ρ := by
    by_contra none
    push Not at none
    exact sZ (H.least _ (periodic_of_one_exception B _ (s : ZMod b) z₀ H.odd
      fun x hx hBx => none x hx hBx))
  have notblank : ∀ k, 1 ≤ k → k ≤ e → ρ ≠ -(k : ZMod b) := fun k hk hke c0 =>
    hBρ (c0 ▸ H.blank k hk hke)
  -- its representative
  obtain ⟨j, hj0, hjZ, hjb, hjr⟩ : ∃ j : ℕ, 0 < j ∧ (j : ZMod b) = ρ ∧ j ≤ b ∧
      (c < e → j + e < b + c) := by
    have val := ZMod.natCast_zmod_val ρ
    have lt := ZMod.val_lt ρ
    by_cases h0 : ρ.val = 0
    · refine ⟨b, by omega, ?_, le_rfl, fun hce => ?_⟩
      · rw [ZMod.natCast_self, ← val, h0, Nat.cast_zero]
      · refine absurd ?_ hρ
        rw [hz₀, ite_eq_left hce, ← val, h0, Nat.cast_zero]
    refine ⟨ρ.val, by omega, val, lt.le, fun _ => ?_⟩
    have : ρ.val + e < b := by
      by_contra c0
      refine notblank (b - ρ.val) (by omega) (by omega) ?_
      rw [Nat.cast_sub lt.le, ZMod.natCast_self, zero_sub, neg_neg, val]
    omega
  have hjs : j + s + e < l := by
    by_cases hce : c < e
    · have := hjr hce; omega
    · omega
  -- the two excluded movements
  have ex0 : ∀ t : ℕ, (t : ZMod b) = ρ ∨ (t : ZMod b) = ρ + s →
      ¬ (c = e ∧ b ∣ t) := by
    rintro t ht ⟨hce, hbt⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hbt] at ht
    rcases ht with ht | ht
    · refine hBρ ?_
      have := H.odd 0
      rw [hce, sub_self, sub_zero] at this
      have h2 : (2 : HField) * B 0 = 0 := by linear_combination this
      rw [← ht]
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · refine hρ ?_
      rw [hz₀, ite_eq_right (by omega), ite_eq_left hce]
      exact eq_neg_of_add_eq_zero_left ht.symm
  have exs : ¬ ((c : ZMod b) - e + s = 0 ∧ (j : ZMod b) + s = 0) := by
    rintro ⟨h1, h2⟩
    rw [hjZ] at h2
    have hρr : ρ = (c : ZMod b) - e := by linear_combination h2 - h1
    rcases lt_trichotomy c e with hce | hce | hce
    · refine notblank (e - c) (by omega) (by omega) ?_
      rw [hρr, Nat.cast_sub hce.le, neg_sub]
    · rw [hce, sub_self, zero_add] at h1
      exact sZ h1
    · refine hρ ?_
      rw [hz₀, ite_eq_right (by omega), ite_eq_right (by omega), hρr]
  have conj := M.kernel_conjugation H.reach (j := j) (w := s) hj0 hjs
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0] at conj
  swap
  · intro t ht ht0
    have := Finset.mem_range.mp ht
    rw [ih t this (by omega) (by omega), zero_mul]
  swap
  · exact fun c0 => absurd (Finset.mem_range.mpr hs0) c0
  -- the term `t = 0` is the difference of `f_s` at two equal inputs
  have fs : h.rx (a + j + s) (a + j + e + 0) = h.rx (j + s - 0) (j + e) := by
    have cast1 : ((a + j + s : ℕ) : ZMod b) = (j : ZMod b) + s := by
      rw [Nat.cast_add, Nat.cast_add, haZ, zero_add]
    have cast2 : ((j + s : ℕ) : ZMod b) = (j : ZMod b) + s := Nat.cast_add _ _
    have v1 := L s hsb (a + j + s) (by omega) (by omega) (by omega) (by omega)
      (fun c0 => exs ⟨c0.1, cast1 ▸ c0.2⟩)
    have v2 := L s hsb (j + s) (by omega) (by omega) (by omega) (by omega)
      (fun c0 => exs ⟨c0.1, cast2 ▸ c0.2⟩)
    rw [Nat.add_zero, Nat.sub_zero, show a + j + e = a + j + s + e - s by omega,
      show j + e = j + s + e - s by omega, v1, v2, cast1, cast2]
  have f0a : h.rx (a + j + s) (a + j + e + s) = B (ρ + s) := by
    have cast1 : ((a + j + s : ℕ) : ZMod b) = ρ + s := by
      rw [Nat.cast_add, Nat.cast_add, haZ, zero_add, hjZ]
    rw [show a + j + e + s = a + j + s + e by omega,
      H.values _ (by omega) (by omega) (ex0 _ (Or.inr cast1)), cast1]
  have f0 : h.rx (j + s - s) (j + e) = B ρ := by
    rw [Nat.add_sub_cancel, H.values _ hj0 (by omega) (ex0 _ (Or.inl hjZ)), hjZ]
  rw [fs, sub_self, mul_zero, zero_add, f0a, f0] at conj
  exact (mul_eq_zero.mp conj).resolve_right (sub_ne_zero.mpr hmove)

/-- **`lem:proper-alignment` for `d = b`**: a positive item `[a, a+l]` with `l > b + c` has
`b ∣ a`, `l ≡ c (mod b)`, `l ≥ 2 b + c`, and both gauges of `eq:local-block` are one through
order `b - 1`. -/
theorem proper_alignment_full (H : LeadingCycle h e b c b B) (L : FullLists h e b c g)
    (hD : ItemOf F a l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (hD.nu h.left) = 0) ∧
      ∀ s, 0 < s → s < b → coeff s (hD.mu h.left) = 0 := by
  have heb := H.lt_step
  obtain ⟨ha, hlc⟩ := H.proper_alignment hD hpos (by omega)
  have h2 : 2 * b + c ≤ l := by
    have e1 : ((l - c : ℕ) : ZMod b) = 0 := by rw [Nat.cast_sub (by omega), hlc, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp e1
    have : 1 < k := by
      by_contra c0
      have := Nat.mul_le_mul_left b (Nat.not_lt.mp c0)
      omega
    have := Nat.mul_le_mul_left b (show 2 ≤ k by omega)
    omega
  obtain ⟨D', M, -⟩ := h.reach_match_item H.reach hD hpos (by omega)
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  refine ⟨ha, hlc, h2, H.nu_eq_one L M ha h2, ?_⟩
  have haT : b ∣ N - (a + l) := by
    have := H.turn.dvd_start M.turn (by omega)
    exact this
  exact H.turn.nu_eq_one L.turn M.turn haT h2

end LeadingCycle

end SkewExistenceAyb
