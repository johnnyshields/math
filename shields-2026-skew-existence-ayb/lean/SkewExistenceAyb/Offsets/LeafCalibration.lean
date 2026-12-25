/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.RetainedDiagonal
import SkewExistenceAyb.Offsets.LeafGauge
import SkewExistenceAyb.Offsets.Strips
import SkewExistenceAyb.Reach.FullStep

/-!
# Calibration of a width-`(b+c)` leaf

For the least step `b`, the physical shorter lists of `lem:two-offsets` align the leaf and
calibrate both gauges through `c`, including when the coincident grade is positive.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G E : Diagram} {N b c H a : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}

omit [NeZero b] in
private theorem measure_leaf (h : Coequal F G N) (S : ShorterLists h H b c b Fu) :
    FullLists h.turn (H + c) b c Fu := by
  intro u ub i i0 ui iN ile off
  unfold Coequal.rx
  rw [show N - (i + (H + c) - u) = N + u - (H + c) - i by omega]
  refine S.lists u ub i i0 (by omega) iN (fun uH bid => off ⟨?_, ?_⟩) ile
  · rw [uH, Nat.cast_add]
    ring
  · exact (ZMod.natCast_eq_zero_iff _ _).2 bid

private theorem lead_leaf (h : Coequal F G N) (S : ShorterLists h H b c b Fu) :
    LeadingCycle h.turn (H + c) b c b (Fu 0) := by
  have hb := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  refine ⟨fun i j _ _ e => S.reach i j (by omega), by omega, dvd_rfl, hb, phase,
    ?_, ?_, ?_, ?_⟩
  · intro i i0 ile ex
    have v := measure_leaf h S 0 hb i i0 (by omega) (by omega) (by omega) ?_
    · simpa only [Nat.sub_zero] using v
    · intro bad
      have u := bad.1
      rw [Nat.cast_zero, add_zero, Nat.cast_add] at u
      have hH : (H : ZMod b) = 0 := by linear_combination -u
      have H0 : H = 0 := by
        by_contra! e
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero e) ((ZMod.natCast_eq_zero_iff _ _).1 hH)
        omega
      exact ex ⟨by omega, (ZMod.natCast_eq_zero_iff _ _).1 bad.2⟩
  · intro k _ ke
    simpa only [Int.cast_neg, Int.cast_natCast] using S.lead_blank (-(k : ℤ))
      (by push_cast; omega) (by omega)
  · intro z
    have e := S.reflect 0 hb z
    simpa only [Nat.cast_zero, zero_sub, Nat.cast_add, sub_add_eq_sub_sub, sub_sub_cancel_left]
      using e
  · intro t per
    have hd := S.lead_least t (fun x => per x)
    rw [← ZMod.natCast_zmod_val t, ZMod.natCast_eq_zero_iff]
    exact hd

private theorem leaf_left_gauge (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    {E' : Diagram} (M : Matched (D := E) (D' := E') h.turn a (b + c)) (ab : b ∣ a) :
    ∀ s, 0 < s → s ≤ c → coeff s (M.left.nu h.left) = 0 := by
  have lead := lead_leaf h S
  have step := S.step
  have hc := S.width
  have hw : a + (b + c) < N := h.span_left ▸ M.left.lt_span
  have a0 : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ab
  have blank : ∀ x : ℤ, -(c : ℤ) ≤ x → x ≤ c → Fu 0 x = 0 :=
    fun x lo hi => S.lead_blank x (by push_cast; omega) hi
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro s0 sc
    obtain ⟨j, jc, jb, nz, moved⟩ := exists_moved_value (Fu 0) (by omega) s0 sc blank
      (fun z per => lead.least z (fun x => by rw [add_comm]; exact per x))
    have room : j + (H + c) < b := by
      by_contra! big
      apply nz
      have eq := S.lead_blank ((j : ℤ) - b) (by push_cast; omega) (by omega)
      rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero] at eq
    have conj := M.kernel_conjugation lead.reach (j := j) (w := s) (by omega) (by omega)
    rw [sum_range_succ, sum_eq_single 0] at conj
    rotate_left
    · intro u uu u0
      have ul := mem_range.mp uu
      rw [ih u ul (Nat.pos_of_ne_zero u0) (by omega), zero_mul]
    · intro no
      exact (no (mem_range.mpr s0)).elim
    have f : ∀ u ≤ s, ∀ z ∈ ({j, j + s, a + (j + s)} : Finset ℕ),
        h.turn.rx z (z + (H + c) - u) = Fu u z := by
      intro u us z hz
      have zb : (z : ZMod b) ≠ 0 := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact fun e => Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
            ((ZMod.natCast_eq_zero_iff _ _).1 e)
        · exact fun e => Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
            ((ZMod.natCast_eq_zero_iff _ _).1 e)
        · rw [Nat.cast_add, a0, zero_add]
          exact fun e => Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
            ((ZMod.natCast_eq_zero_iff _ _).1 e)
      have bounds : 0 < z ∧ z + (H + c) < N := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> omega
      exact measure_leaf h S u (by omega) z bounds.1 (by omega) (by omega) (by omega)
        (fun e => zb e.2)
    have sA := f s le_rfl (a + (j + s)) (by simp)
    have sj := f s le_rfl (j + s) (by simp)
    have zA := f 0 (Nat.zero_le _) (a + (j + s)) (by simp)
    have zj := f 0 (Nat.zero_le _) j (by simp)
    rw [show a + (j + s) + (H + c) - s = a + j + (H + c) + 0 by omega] at sA
    rw [show j + s + (H + c) - s = j + (H + c) by omega] at sj
    rw [show a + (j + s) + (H + c) - 0 = a + j + (H + c) + s by omega] at zA
    rw [Nat.sub_zero] at zj
    simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.add_assoc] at conj sA sj zA zj
    rw [sA, sj, zA, zj,
      Nat.cast_add a (j + s), a0, zero_add, sub_self, mul_zero, zero_add] at conj
    exact (mul_eq_zero.mp conj).resolve_right (sub_ne_zero.mpr moved)

/-- A width-`(b+c)` leaf of the actual word is aligned and both gauges are one through `c`. -/
theorem leaf_calibration (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (I : ItemOf F a (b + c) E) (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) :
    b ∣ a ∧ (∀ s, 0 < s → s ≤ c → coeff s (I.nu h.left) = 0) ∧
      ∀ s, 0 < s → s ≤ c → coeff s (I.mu h.left) = 0 := by
  have hd := S.step
  have L := lead_leaf h S
  have a0 := (L.proper_alignment I pos (by omega)).1
  obtain ⟨E', M, -⟩ := h.turn.reach_match_item L.reach I pos (by omega)
  have left := leaf_left_gauge h S M a0
  have ab := h.span_left ▸ I.lt_span
  have ar : b ∣ N - (a + (b + c)) := by
    have e : N - (a + (b + c)) = N - c - (a + b) := by omega
    rw [e]
    exact Nat.dvd_sub S.span.2 (Nat.dvd_add a0 dvd_rfl)
  exact ⟨a0, left, leaf_left_gauge h.rot (shorter_lists_rot h S) M.turn ar⟩

/-- The calibrated leaf has the actual root end masks and the two intrinsic slab cuts.
This compares words, not entries on the omitted opening and closing axes. -/
theorem leaf_calibrated_heads (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (I : ItemOf F a (b + c) E) (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    (first_cut : IsCut F c) (first_cut' : IsCut (rotate F) c) :
    (∀ j ≤ c, wordX E j = wordX F j ∧ wordY E j = wordY F j) ∧
      (∀ j ≤ c, wordX (rotate E) j = wordX (rotate F) j ∧
        wordY (rotate E) j = wordY (rotate F) j) ∧ IsCut E c ∧ IsCut E (b - 1) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have item_fit := h.span_left ▸ I.lt_span
  obtain ⟨-, nu, mu⟩ := leaf_calibration h S I pos
  have laws := commonUnits_item (g := c + 1) (n := c + 1) I h.left
    (fun s s0 sc => nu s s0 (by omega)) (fun s s0 sc => mu s s0 (by omega)) le_rfl
  obtain ⟨P, hp, -, -, words⟩ := exists_common_prefix (g := c + 1) h.left I.connected
    h.span_left I.span_eq (by omega) (by omega) (fun m hm => (laws.left m hm).symm)
  have a : ∀ j ≤ c, wordX E j = wordX F j ∧ wordY E j = wordY F j :=
    fun j hj => words j (by omega)
  obtain ⟨P', hp', -, -, words'⟩ := exists_common_prefix (g := c + 1)
    (isConnectedSkew_rotate h.left) (isConnectedSkew_rotate I.connected)
    (span_rotate.trans h.span_left) (span_rotate.trans I.span_eq) (by omega) (by omega)
    (fun m hm => (laws.right m hm).symm)
  have z : ∀ j ≤ c, wordX (rotate E) j = wordX (rotate F) j ∧
      wordY (rotate E) j = wordY (rotate F) j := fun j hj => words' j (by omega)
  have hh : ∀ {D D' : Diagram},
      (∀ j ≤ c, wordX D j = wordX D' j ∧ wordY D j = wordY D' j) → heightB D c = heightB D' c := by
    intro D D' words
    unfold heightB wordHeight
    exact sum_congr rfl fun j hj => by
      have e := words j (by have := mem_range.mp hj; omega)
      rw [e.1, e.2]
  have cE : c < span E := by rw [I.span_eq]; omega
  have back := (hh z).trans first_cut'.2
  rw [Induction.heightB_rotate I.connected cE, I.span_eq,
    show b + c - 1 - c = b - 1 by omega] at back
  exact ⟨a, z, ⟨cE, (hh a).trans first_cut.2⟩, ⟨by rw [I.span_eq]; omega, back⟩⟩

/-- Before removing the calibrated leaf's own change of units, its entire strict private slab
has the same inclusive upper triangle as the reference on the ambient word. -/
theorem leaf_ambient_triangle {Q : ℕ} (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c))
    (I : ItemOf F a (b + c) E) (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c)))
    {i j : ℕ} (ci : c < i) (ij : i ≤ j) (jb : j < b) :
    ent (cM h.left h.span_left) (a + i) (N - (a + j)) =
      ent (cM h.left h.span_left) i (N - j) := by
  have hx := h.span_left ▸ I.lt_span
  have a0 : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (leaf_calibration h S I pos).1
  have same : ((a + i : ℕ) : ZMod b) = i := by rw [Nat.cast_add, a0, zero_add]
  have op : (i : ZMod b) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((ZMod.natCast_eq_zero_iff _ _).1 e)
  have notc : ∀ k, c < k → k < b → (k : ZMod b) ≠ c := by
    intro k ck kb e
    have eq := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt kb, ZMod.val_natCast_of_lt (by omega)] at eq
    omega
  have gr : OffsetGrowth Fu H b b := .base
  let T := j - i
  have comp : entryAt h.left h.span_left T (a + i) = entryAt h.left h.span_left T i := by
    by_cases t0 : T = 0
    · exact t0 ▸ natural_diagonal_private_phases h S head head' bQ dvd room short gr
        (by omega) (by omega) same (by rwa [same]) (by rw [same]; exact notc i ci (by omega))
    · have close : ((a + i : ℕ) : ZMod b) + T ≠ c := by
        rw [same, ← Nat.cast_add, show i + T = j by dsimp [T]; omega]
        exact notc j (by omega) jb
      exact natural_retained_private_any h S head head' bQ dvd room short gr
        (Nat.pos_of_ne_zero t0) (by omega) (by omega) same (by rwa [same])
        (fun _ => ⟨Or.inl (by rwa [same]), fun e => (close e).elim,
          fun e => (close (by rwa [same])).elim⟩)
  rw [entryAt_eq h.left h.span_left (by dsimp [T]; omega),
    entryAt_eq h.left h.span_left (by dsimp [T]; omega),
    show a + i + T = a + j by dsimp [T]; omega, show i + T = j by dsimp [T]; omega] at comp
  exact comp

/-- At the least step the first slab is never spanned by a proper leaf, since every leaf starts
at a positive multiple of `b`. Its two cuts are therefore genuine even when later slabs are in
leaves. -/
theorem least_step_initial_slab_cuts {Q : ℕ} (h : Coequal F G N)
    (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) : IsCut F c ∧ IsCut F (b - 1) := by
  have step := S.step
  have cb : c < b := by omega
  have free : ∀ k ≤ b - 1, ∀ a, a + (b + c) < N → a ≤ k →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
    intro k kb a fit ak pos
    obtain ⟨E, I⟩ := exists_itemOf h.left pos (by rw [h.span_left]; exact fit)
    rw [Nat.add_sub_cancel_left] at I
    have dv := (leaf_calibration h S I pos).1
    have ab := Nat.le_of_dvd pos.one_le dv
    omega
  obtain ⟨a, z⟩ := natural_free_slab_cuts h S head head' bQ dvd room short OffsetGrowth.base
    (s := c) rfl (by omega) (fun k side a fit ak _ =>
      free k (by rcases side with rfl | rfl <;> omega) a fit ak)
  rw [show c + (b - c - 1) = b - 1 by omega] at z
  exact ⟨a, z⟩

end SkewExistenceAyb.Offsets
