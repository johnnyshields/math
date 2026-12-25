/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsLeafGauge

/-! # Turned gauge of a two-caps leaf

The turned left gauge is the original right gauge. Rotated measurements retain
actual rows, including the true closing border; no proper-axis completion is
used.
-/

namespace SkewExistenceAyb.Placements.TwoCapsTurnedGauge

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {N A L : ℕ} {F G D D' : Diagram} {h : Coequal F G N}

/-- The row gauge of the true turned item is the column gauge of the original. -/
theorem turned_gauge (M : Matched (D := D) (D' := D') h A L) :
    M.turn.left.nu h.rot.left = M.left.mu h.left := by
  rfl

/-- The actual turned item has opening `N-(A+L)`; its closing is `N-A`. -/
theorem turned_positions (M : Matched (D := D) (D' := D') h A L) :
    0 < N-(A+L) ∧ (N-(A+L))+L = N-A ∧ N-A < N := by
  have ha := M.left.one_le
  have hN : A+L < N := h.span_left ▸ M.left.lt_span
  omega

/-- Rotate both words: their difference changes sign at the same actual
positions, so every measured cap row, omitted grid, reflection and blank is
preserved with all profile values negated. -/
theorem capLists_rot {t b c d a : ℕ} (f : ℕ → ZMod b → HField)
    (C : CapLists h t b c d a f) :
    CapLists h.rot t b c d a (-f) := by
  have eqpair : h.rot.turn = h.turn.rot := Subsingleton.elim _ _
  refine {
    pos := C.pos
    le := C.le
    lt := C.lt
    dvd := C.dvd
    room := C.room
    reach := ?_
    lists := ?_
    reflect := ?_
    lead_period := ?_
    lead_least := ?_
    lead_blank := ?_
    lower_blank := ?_ }
  · intro i T hi ht hT hfit
    rw [eqpair, h.turn.ent_rot, C.reach i T hi ht hT hfit, neg_zero]
  · intro v hv i hi ht low fit safe row
    rw [eqpair, h.turn.ent_rot, C.lists v hv i hi ht low fit safe row]
    rfl
  · intro v hv z
    simp only [Pi.neg_apply, C.reflect v hv z, neg_neg]
  · intro z
    simp only [Pi.neg_apply, C.lead_period z]
  · intro p hp
    apply C.lead_least p
    intro z
    have H := hp z
    simp only [Pi.neg_apply, neg_inj] at H
    exact H
  · intro z hz
    simp only [Pi.neg_apply, C.lead_blank z hz, neg_zero]
  · intro v hv z hz
    simp only [Pi.neg_apply, C.lower_blank v hv z hz, neg_zero]

/-- The true initial width-c mask on the turned leaf is the reflected,
complemented closing mask of the original leaf. -/
theorem turned_closing_mask {b c i : ℕ} (x : Bool)
    (M : Matched (D := D) (D' := D') h A (b+c)) (hi : i ≤ c) :
    (i,x) ∈ Caps.labels (rotate F) (N-(A+(b+c))) c ↔
      (c-i,!x) ∉ Caps.labels F (A+b) c := by
  have hN : A+(b+c) < N := h.span_left ▸ M.left.lt_span
  have fit : N-(A+(b+c))+c ≤ span F := by rw [h.span_left]; omega
  have H := Caps.mem_labels_rotate h.left fit hi x
  rw [h.span_left, show N - (N-(A+(b+c))+c) = A+b by omega] at H
  exact H

/-- The true closing width-c mask on the turned leaf is the reflected,
complemented opening mask of the original leaf. -/
theorem turned_opening_mask {b c i : ℕ} (x : Bool)
    (M : Matched (D := D) (D' := D') h A (b+c)) (hi : i ≤ c) :
    (i,x) ∈ Caps.labels (rotate F) (N-(A+c)) c ↔
      (c-i,!x) ∉ Caps.labels F A c := by
  have hN : A+(b+c) < N := h.span_left ▸ M.left.lt_span
  have fit : N-(A+c)+c ≤ span F := by rw [h.span_left]; omega
  have H := Caps.mem_labels_rotate h.left fit hi x
  rw [h.span_left, show N - (N-(A+c)+c) = A by omega] at H
  exact H

/-- d-alignment survives turning when the parent span has residue c modulo d. -/
theorem turned_alignment {b c d : ℕ} (M : Matched (D := D) (D' := D') h A (b+c))
    (hdb : d ∣ b) (hA : d ∣ A) (span : (N : ZMod d) = c) :
    d ∣ N-(A+(b+c)) := by
  have hN : A+(b+c) < N := h.span_left ▸ M.left.lt_span
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hN.le, span, Nat.cast_add, Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr hA, (ZMod.natCast_eq_zero_iff _ _).mpr hdb]
  simp

/-- The turned window is governed by the true far opening and closing, not by
the original near margin. -/
theorem turned_window {b c t : ℕ} (M : Matched (D := D) (D' := D') h A (b+c)) :
    N-(A+(b+c))+c ≤ t ↔ N-(A+b) ≤ t := by
  have hN : A+(b+c) < N := h.span_left ▸ M.left.lt_span
  omega

/-- Both actual gauges of a width-`b+c` leaf are one through `c`, provided
the positive-row measurement window covers both true openings. The turned
measurements and reach are derived from the original comparison, not assumed. -/
theorem both_gauges {t b c d a : ℕ} [NeZero b]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A (b+c))
    (reach : h.turn.ReachLE (c-a)) (hA : d ∣ A)
    (span : (N : ZMod d) = c)
    (nearWindow : A+c ≤ t) (farWindow : N-(A+b) ≤ t) :
    (coeff 0 (M.left.nu h.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu h.turn.left) = 0) ∧
    (coeff 0 (M.left.mu h.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.mu h.turn.left) = 0) := by
  have eqpair : h.rot.turn = h.turn.rot := Subsingleton.elim _ _
  have Mturn : Matched (D := rotate D) (D' := rotate D') h.rot.turn
      (N-(A+(b+c))) (b+c) := by
    rw [eqpair]
    exact M.turn
  have reachturn : h.rot.turn.ReachLE (c-a) := by
    rw [eqpair]
    exact Coequal.reachLE_rot reach
  have align := turned_alignment M C.dvd hA span
  have window : N-(A+(b+c))+c ≤ t := (turned_window M).mpr farWindow
  have right := TwoCapsLeafGauge.one_sided_measured (-f) (capLists_rot f C)
    Mturn reachturn align window
  have gauge : Mturn.left.nu h.rot.turn.left = M.left.mu h.turn.left := by
    rw [eqpair]
    exact turned_gauge M
  rw [gauge] at right
  exact ⟨TwoCapsLeafGauge.one_sided_measured f C M reach hA nearWindow, right⟩

/-- For the actual end comparison of span `t+c` at pitch `b ∣ t`, both
measurement windows and the turned alignment follow from the matched leaf
itself. The only remaining geometric inputs are the parent reach and the
original d-alignment. -/
theorem both_end_parent_gauges {t b c d a : ℕ} [NeZero b]
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (M : Matched (D := D) (D' := D') h.turn A (b+c))
    (reach : h.turn.ReachLE (c-a)) (hA : d ∣ A)
    (span : N = t+c) (pitch : b ∣ t) :
    (coeff 0 (M.left.nu h.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.nu h.turn.left) = 0) ∧
    (coeff 0 (M.left.mu h.turn.left) = 1 ∧
      ∀ w, 0 < w → w ≤ c → coeff w (M.left.mu h.turn.left) = 0) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have dbound := Nat.le_of_dvd bpos C.dvd
  have cd := C.lt
  have cb : c < b := by omega
  have hN : A+(b+c) < N := h.turn.span_left ▸ M.left.lt_span
  have hspan : (N : ZMod d) = c := by
    rw [span, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (C.dvd.trans pitch), zero_add]
  apply both_gauges f C M reach hA hspan
  · omega
  · omega

end SkewExistenceAyb.Placements.TwoCapsTurnedGauge
