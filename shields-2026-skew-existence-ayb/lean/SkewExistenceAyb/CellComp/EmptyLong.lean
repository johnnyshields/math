/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.Strips
import SkewExistenceAyb.Placements.CellSimultaneous
import SkewExistenceAyb.Slab.FirstStrip
import SkewExistenceAyb.Wide.Cross
import SkewExistenceAyb.Wide.Idem
import SkewExistenceAyb.Wide.Diagonal
import SkewExistenceAyb.WideCross.Column
import SkewExistenceAyb.WideCross.Idem

/-!
# End-strip transfers at empty width

For the long-item alternative of `subsec:empty-colors`, the first and last strips of the
word copy into the corresponding strips of one proper long item. The entries are read in
the smallest domain; in particular an opening or closing of that domain is not an entry
on the same row or column of the ambient word.
-/

namespace SkewExistenceAyb.CellComp

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

variable {A B D : Diagram} {N a l b d : ℕ} [NeZero b]
  {h : Coequal A B N} {Φ : ℕ → ZMod b → HField} {B₀ : ZMod d → HField}

omit [NeZero b] in
private theorem domC_nat (hA : IsConnectedSkew A) {x T : ℕ} (fit : x + T ≤ N) :
    domC b N A hA T (x : ℤ) = domEntry b A hA x (x + T) := by
  rw [domC, ite_eq_left (by omega), Int.toNat_natCast]

/-- A first-strip interval copies into the first strip of the actual item. The width bound
on each touched positive item is obtained from inherited alignment, not from a post input. -/
theorem empty_long_first (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {x T : ℕ} (xb : x < b) (T0 : 0 < T) (Tb : T ≤ b) :
    domC b N A h.left T (x : ℤ) = domC b N A h.left T ((a + x : ℕ) : ℤ) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have xT : x + T < l := by omega
  have gl : b < l := by omega
  have nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  rw [domC_nat h.left (by omega), domC_nat h.left (by omega), Nat.add_assoc]
  rcases Nat.eq_zero_or_pos x with rfl | x0
  · have w : Wide A b (a + 0) (a + (0 + T)) a l :=
      ⟨pos, I.lt_span, gl, by omega, by omega⟩
    rw [domEntry_opening, domEntry_item h.left (by omega) w,
      show a + 0 - a = 0 by omega, domEntry_opening]
  have root : domEntry b A h.left x (x + T) = ent (cM h.left h.span_left) x (N - (x + T)) := by
    refine domEntry_root h.left h.span_left fun s w W => ?_
    have ds := ((L.alignedItems C bN) s w W.1 W.2.1 W.2.2.1).1
    have := Nat.le_of_dvd (by have := W.1.one_le; omega) ds
    have := W.2.2.2.1
    omega
  obtain ⟨_, _, _, ν, μ, _⟩ := L.wide C nz I pos gl
  have U := SkewExistenceAyb.Offsets.commonUnits_item (g := b) (n := b) I h.left ν μ le_rfl
  have width : ∀ s j, IsPositiveItem (wordX D) (wordY D) s j → s < b → j < l → j - s ≤ b := by
    intro s j J sb jl
    have js := J.lt
    by_contra nb
    have ej : s + (j - s) = j := by omega
    have J' : IsPositiveItem (wordX D) (wordY D) s (s + (j - s)) := by rwa [ej]
    have proper : s + (j - s) < span D := by rw [ej, I.span_eq]; exact jl
    have ds := (L.aligned_inside C nz I pos gl J' proper (by omega)).1
    have := Nat.le_of_dvd (by have := J.one_le; omega) ds
    omega
  rw [root, L.near_end C nz I pos gl x0 (by omega : x < x + T) xT (Or.inl xb)]
  simpa only [Nat.add_assoc] using SkewExistenceAyb.Slab.first_strip_copy h.left h.span_left I
    (by omega : b ≤ l) (fun k hk => (U.left k hk).symm) (fun k hk => (U.right k hk).symm)
    width x0 xb T0 (by omega : b < b + T) xT

/-- The final strip copies into the last strip of the same item, by the true turn. -/
theorem empty_long_last (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {x T : ℕ} (fit : x + T ≤ N) (near : N - (x + T) < b) (T0 : 0 < T) (Tb : T ≤ b) :
    domC b N A h.left T (x : ℤ) = domC b N A h.left T ((x : ℤ) - (N - (a + l) : ℕ)) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have w : Wide A b a (a + l) a l := ⟨pos, I.lt_span, by omega, le_rfl, le_rfl⟩
  have turned := w.turn h.left h.span_left
  have e := empty_long_first (Wide.lists_rot L) (Wide.chain_neg C) bN (I.turn h.left h.span_left)
    turned.1 long near T0 Tb
  rw [← turn_domC h.left h.span_left T0, ← turn_domC h.left h.span_left T0] at e
  unfold FullDiagonal.turn at e
  rw [show (N : ℤ) - (↑(N - (x + T)) : ℤ) - T = x by omega,
    show (N : ℤ) - (↑(N - (a + l) + (N - (x + T))) : ℤ) - T
      = (x : ℤ) - (N - (a + l) : ℕ) by omega] at e
  exact e

/-- Both end-strip transfers supply the interior placement for every interval contained in
the word. The positions at distance less than `b` move to the same long item, not to a scalar. -/
theorem empty_long_placement (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {T : ℕ} {y : ℤ} (T0 : 0 < T) (Tb : T ≤ b) (fit : FullDiagonal.Valid N T y) :
    ∃ z, Cut.Inner b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧
      domC b N A h.left T z = domC b N A h.left T y := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos (by omega)
  have be : b ∣ N - (a + l) := Nat.dvd_sub bN (dvd_add ba bl)
  have ab : b ≤ a := Nat.le_of_dvd (by have := I.one_le; omega) ba
  have eb : b ≤ N - (a + l) := Nat.le_of_dvd (by omega) be
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le fit.1
  have xf : x + T ≤ N := by have := fit.2; omega
  by_cases xb : x < b
  · refine ⟨((a + x : ℕ) : ℤ), ⟨by omega, by omega⟩, ?_,
      (empty_long_first L C bN I pos long xb T0 Tb).symm⟩
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).2 ba, zero_add]
  by_cases near : N - (x + T) < b
  · refine ⟨(x : ℤ) - (N - (a + l) : ℕ), ⟨by omega, by omega⟩, ?_,
      (empty_long_last L C bN I pos long xf near T0 Tb).symm⟩
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).2 be, sub_zero]
  exact ⟨x, ⟨by omega, by omega⟩, rfl, rfl⟩

omit [NeZero b] in
private theorem domC_cut (hA : IsConnectedSkew A) (hN : span A = N)
    {k x T : ℕ} (cut : IsCut A k) (xk : x ≤ k) (kt : k < x + T) (fit : x + T ≤ N) :
    domC b N A hA T (x : ℤ) = 0 := by
  rw [domC_nat hA fit, domEntry_root hA hN, cM_eq_zero_of_cut hA hN cut xk kt fit]
  intro s w W
  have K := W.1.above k (W.2.2.2.1.trans xk) (lt_of_lt_of_le kt W.2.2.2.2)
  change 1 < heightB A k at K
  exact K.ne' cut.2

omit [NeZero b] in
private theorem domC_item_boundary (hA : IsConnectedSkew A) (hN : span A = N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : b < l)
    {T : ℕ} (T0 : 0 < T) (Tl : T ≤ l) :
    domC b N A hA T (a : ℤ) = 0 ∧
      domC b N A hA T ((a + l - T : ℕ) : ℤ) = 0 := by
  have fit : a + l < N := hN ▸ I.lt_span
  have left : Wide A b a (a + T) a l := ⟨pos, I.lt_span, long, le_rfl, by omega⟩
  have right : Wide A b (a + l - T) (a + l - T + T) a l :=
    ⟨pos, I.lt_span, long, by omega, by omega⟩
  constructor
  · rw [domC_nat hA (by omega), domEntry_item hA (by omega) left, Nat.sub_self, domEntry_opening]
  · rw [domC_nat hA (by omega), domEntry_item hA (by omega) right,
      show a + l - T + T - a = span (itemWord hA right.1 right.2.1) by
        rw [(itemWord_spec hA right.1 right.2.1).span_eq]; omega, domEntry_closing]

/-- When either outer margin of the long item is at least `2b`, every clipped interval has
a zero representative at the corresponding real cut. An interval ending exactly at the
opening-side or closing-side grid is read at the appropriate intrinsic endpoint. -/
theorem empty_long_clipped (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (room : 2 * b ≤ a ∨ a + l + 2 * b ≤ N)
    {T : ℕ} {y : ℤ} (T0 : 0 < T) (Tb : T ≤ b) (valid : Cut.Valid N T y)
    (clipped : y < 0 ∨ (N : ℤ) < y + T) :
    ∃ z, Cut.Inner b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧ domC b N A h.left T z = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos (by omega)
  have be : b ∣ N - (a + l) := Nat.dvd_sub bN (dvd_add ba bl)
  have ab : b ≤ a := Nat.le_of_dvd (by have := I.one_le; omega) ba
  have eb : b ≤ N - (a + l) := Nat.le_of_dvd (by omega) be
  have av : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ba
  have ev : ((a + l : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add ba bl)
  have Nv : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  have ends := domC_item_boundary h.left h.span_left I pos (by omega : b < l) T0 (by omega : T ≤ l)
  have left := I.cut_left
  have right := I.cut_right
  obtain ⟨vy, vy'⟩ := valid
  have lclip : ∀ (k : ℕ), 2 * b ≤ k → k + 2 * b ≤ N → (k : ZMod b) = 0 →
      (∀ x : ℕ, (x : ℤ) = k + y → x + T ≤ N → domC b N A h.left T (x : ℤ) = 0) →
      y < 0 → ∃ z, Cut.Inner b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧
        domC b N A h.left T z = 0 := by
    intro k kl kr kz hz yn
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (k : ℤ) + y by omega)
    refine ⟨x, ⟨by omega, by omega⟩, ?_, hz x hx.symm (by omega)⟩
    rw [← hx, Int.cast_add, Int.cast_natCast, kz, zero_add]
  have rclip : ∀ (k : ℕ), 2 * b ≤ k → k + 2 * b ≤ N → (k : ZMod b) = 0 →
      (∀ x : ℕ, (x : ℤ) = k + (y - N) → x + T ≤ N → domC b N A h.left T (x : ℤ) = 0) →
      (N : ℤ) < y + T → ∃ z, Cut.Inner b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧
        domC b N A h.left T z = 0 := by
    intro k kl kr kz hz yp
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (k : ℤ) + (y - N) by omega)
    refine ⟨x, ⟨?_, by omega⟩, ?_, hz x hx.symm (by omega)⟩
    · omega
    · rw [← hx, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, kz, Nv,
        sub_zero, zero_add]
  rcases room with al | er
  · rcases clipped with yn | yp
    · refine lclip a al (by omega) av (fun x hx xf => ?_) yn
      exact domC_cut h.left h.span_left left (by omega) (by omega) xf
    · refine rclip a al (by omega) av (fun x hx xf => ?_) yp
      by_cases xeq : x = a
      · simpa only [xeq] using ends.1
      exact domC_cut h.left h.span_left left (by omega) (by omega) xf
  · rcases clipped with yn | yp
    · refine lclip (a + l) (by omega) er ev (fun x hx xf => ?_) yn
      by_cases xe : x + T = a + l
      · simpa only [show a + l - T = x by omega] using ends.2
      exact domC_cut h.left h.span_left right (by omega) (by omega) xf
    · refine rclip (a + l) (by omega) er ev (fun x hx xf => ?_) yp
      exact domC_cut h.left h.span_left right (by omega) (by omega) xf

private theorem empty_long_endpoint (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {T : ℕ} {y : ℤ} (T0 : 0 < T) (Tb : T ≤ b) (endpt : y + T = 0 ∨ y = N) :
    ∃ z, Cut.Inner b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧ domC b N A h.left T z = 0 := by
  have ht : a + l < N := h.span_left ▸ I.lt_span
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos
    (by have := Nat.pos_of_ne_zero (NeZero.ne b); omega)
  have ab : b ≤ a := Nat.le_of_dvd (by have := I.one_le; omega) ba
  have eb : b ≤ N - (a + l) := Nat.le_of_dvd (by omega) (Nat.dvd_sub bN (dvd_add ba bl))
  have ends := domC_item_boundary (b := b) h.left h.span_left I pos
    (by have := Nat.pos_of_ne_zero (NeZero.ne b); omega) T0 (by omega : T ≤ l)
  rcases endpt with front | rfl
  · refine ⟨((a + l - T : ℕ) : ℤ), ⟨by omega, by omega⟩, ?_, ends.2⟩
    have e : ((a + l - T : ℕ) : ℤ) = (a + l : ℕ) + y := by omega
    rw [e, Int.cast_add, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add ba bl),
      zero_add]
  · refine ⟨a, ⟨by omega, by omega⟩, ?_, ends.1⟩
    rw [Int.cast_natCast, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 ba,
      (ZMod.natCast_eq_zero_iff _ _).2 bN]

/-- A genuine clipped crossing copies to the cut at the corresponding end of the long
item. Both actual derivative positions fit for every positive shift below `b`. -/
theorem empty_long_crossing_copy (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {T : ℕ} {y : ℤ} (Tb : T ≤ b)
    (cross : (y < 0 ∧ 0 < y + T) ∨ (y < N ∧ (N : ℤ) < y + T)) :
    ∃ z : ℤ, Wide.Placement true b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧
      domC b N A h.left T z = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have Nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C Nz I pos (by omega : b < l)
  have ab := Nat.le_of_dvd (show 0 < a by have := I.one_le; omega) ba
  have eb := Nat.le_of_dvd (show 0 < N - (a + l) by omega) (Nat.dvd_sub bN (dvd_add ba bl))
  rcases cross with ⟨yn, yt⟩ | ⟨yn, yt⟩
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((a + l : ℕ) : ℤ) + y by omega)
    refine ⟨x, by unfold Wide.Placement; simp only [ite_true]; omega, ?_,
      domC_cut h.left h.span_left I.cut_right (by omega) (by omega) (by omega)⟩
    rw [← hx, Int.cast_add, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add ba bl),
      zero_add]
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (a : ℤ) + (y - N) by omega)
    refine ⟨x, by unfold Wide.Placement; simp only [ite_true]; omega, ?_,
      domC_cut h.left h.span_left I.cut_left (by omega) (by omega) (by omega)⟩
    rw [← hx, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 ba, Nz, sub_zero, zero_add]

/-- The strict difference and contact argument using a proper long item, with no
margin beyond the alignment of the two ends. -/
theorem empty_long_strict [NeZero d] (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l) :
    ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T := by
  have proper : a + l < N := h.span_left ▸ I.lt_span
  have nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  obtain ⟨Ψ, _, L', C', refl⟩ := Wide.exists_reflected L C (by omega) bN
  let c := domC b N A h.left
  let cr := domC b N (rotate A) h.rot.left
  have E := Wide.window_domC_empty L' C' (by omega) refl bN
  have Er : Wide.Window C.dvd 0 N Ψ cr true :=
    Wide.window_neg (Wide.window_domC_empty (Wide.lists_rot L') (Wide.chain_neg C') (by omega)
      (fun u hu z => by rw [refl u hu z]) bN)
  have turn : ∀ T, 0 < T → ∀ y, Cut.turn N c T y = cr T y :=
    fun T hT y => turn_domC h.left h.span_left hT y
  have sums (T : ℕ) (t0 : 0 < T) (y y' s : ℤ) :
      Cut.wsum1 Ψ (Cut.turn N c) T y y' s = Cut.wsum1 Ψ cr T y y' s ∧
        Cut.wsum2 0 Ψ (Cut.turn N c) T y y' s = Cut.wsum2 0 Ψ cr T y y' s := by
    constructor <;> refine Finset.sum_congr rfl fun u _ => ?_ <;>
      rw [turn (T + u) (by omega), turn (T + u) (by omega)]
  have Et : Wide.Window C.dvd 0 N Ψ (Cut.turn N c) true := by
    constructor
    · intro T y y' s t1 tb s1 sb iy iy' ey y0 ys yt
      rw [(sums T (by omega) y y' s).1, (sums T (by omega) y y' s).2]
      exact Er.difference T y y' s t1 tb s1 sb iy iy' ey y0 ys yt
    · intro T y y' s t1 tb s1 sb iy iy' ey y0 ys yt p q next
      rw [(sums T (by omega) y y' s).1]
      refine Er.contact T y y' s t1 tb s1 sb iy iy' ey y0 ys yt
        (by rwa [turn _ (by omega), turn _ (by omega)] at p)
        (by rwa [turn _ (by omega), turn _ (by omega)] at q) fun u hu su nz => ?_
      have v := next u hu su nz
      rwa [turn _ (by omega), turn _ (by omega), turn _ (by omega)] at v
  have widen {T : ℕ} {z : ℤ} (t1 : 1 ≤ T) (iz : Cut.Inner b N T z) :
      Wide.Placement true b N T z := by
    have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
    unfold Cut.Inner at iz
    change 0 < z ∧ z + b < N ∧ (b : ℤ) < z + T ∧ z + T < N
    omega
  have move (T : ℕ) (y : ℤ) (t1 : 1 ≤ T) (tb : T ≤ b) (v : Cut.Valid N T y) :
      ∃ z, Wide.Placement true b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧ c T z = c T y := by
    by_cases fit : FullDiagonal.Valid N T y
    · obtain ⟨z, iz, cz, e⟩ := empty_long_placement L C bN I pos long (by omega) tb fit
      exact ⟨z, widen t1 iz, cz, e⟩
    have zeros : ∃ z, Wide.Placement true b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧ c T z = 0 := by
      by_cases endpoint : y + T = 0 ∨ y = N
      · obtain ⟨z, iz, cz, hz⟩ := empty_long_endpoint L C bN I pos long (by omega) tb endpoint
        exact ⟨z, widen t1 iz, cz, hz⟩
      unfold FullDiagonal.Valid at fit
      obtain ⟨lo, hi⟩ := v
      exact empty_long_crossing_copy L C bN I pos long tb (by omega)
    obtain ⟨z, iz, cz, hz⟩ := zeros
    exact ⟨z, iz, cz, hz.trans (ite_eq_right fit).symm⟩
  have big (T : ℕ) (y : ℤ) (hT : b < T) : c T y = 0 := by
    unfold c domC
    split_ifs with fit
    · exact domEntry_large h.left (by have := h.span_left; omega) (by omega)
    · rfl
  obtain ⟨n, δ, G⟩ := C'.growth
  have δb (i : ℕ) (hi : i ≤ n) : δ i ∣ b := G.dvd_top hi
  have val (i : ℕ) (hi : i ≤ n) (w : ZMod b) :
      ZMod.castHom (δb i hi) (ZMod (δ i)) w = (w.val : ZMod (δ i)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w]
    rw [map_natCast]
  refine Wide.wzero_off_g C.dvd B₀ C.lt C'.lead C.odd C.blank C.least refl nz E big Et move
    (fun _ t t1 tb ih y y' iy iy' e p q => by
      change 0 < y ∧ y + b < N ∧ (b : ℤ) < y + t ∧ y + t < N at iy
      change 0 < y' ∧ y' + b < N ∧ (b : ℤ) < y' + t ∧ y' + t < N at iy'
      exact Wide.idem_domC_at L C bN (by omega) t1 tb ih y y'
        (by omega) (by omega) e p q)
    n δ G.base G.top δb G.dvd_next ?_ ?_
  · intro i hi s hs z w hw _
    have dw : δ (i + 1) ∣ w.val :=
      (ZMod.natCast_eq_zero_iff _ _).1 ((val _ hi w).symm.trans hw)
    rcases Nat.eq_zero_or_pos s with rfl | s0
    · have dz : ZMod.castHom C.dvd (ZMod d) w = 0 := by
        rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff]
        exact (G.base_dvd hi).trans dw
      rw [C'.lead, C'.lead, map_add, dz, add_zero]
    obtain ⟨k, hk⟩ := dw
    have wk : w = k • (δ (i + 1) : ZMod b) := by
      rw [← ZMod.natCast_zmod_val w, hk, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    have repeat' (m : ℕ) : Ψ s (z + m • (δ (i + 1) : ZMod b)) = Ψ s z := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [succ_nsmul, ← add_assoc, G.keeps i hi s s0 hs _ ?_, ih]
        simp only [Nat.cast_zero, sub_zero, zero_add]
        intro bad
        have bad' := (ZMod.natCast_eq_zero_iff _ _).1 bad.1
        exact s0.ne' (Nat.eq_zero_of_dvd_of_lt bad' hs)
    rw [wk]
    exact repeat' k
  · intro i hi w hw keep
    have dw : δ i ∣ w.val := (ZMod.natCast_eq_zero_iff _ _).1 ((val _ hi.le w).symm.trans hw)
    rw [val _ hi, ZMod.natCast_eq_zero_iff]
    refine G.least i hi w.val dw fun v v0 hv z _ => ?_
    rw [ZMod.natCast_zmod_val]
    exact keep v v0 hv z (Or.inr v0.ne')

/-- With one extra outer cell, the long-item alternative gives `P(b)` without post data
or a lower hypothesis on the direct comparison. -/
theorem empty_long_strict_of_room [NeZero d] (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (bN : b ∣ N) (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (long : 2 * b ≤ l) (_room : 2 * b ≤ a ∨ a + l + 2 * b ≤ N) :
    ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T :=
  empty_long_strict L C bN I pos long

omit [NeZero b] in
/-- A strict interval meeting a grid site, with a private endpoint, is zero after the
strict reading. The comparison is with an actual empty entry at the root opening. -/
theorem empty_long_grid_zero (hA : IsConnectedSkew A) (hN : span A = N)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A hA) T)
    {p q k : ℕ} (pq : p < q) (qN : q ≤ N) (pk : p ≤ k) (kq : k ≤ q) (bk : b ∣ k)
    (off : ¬b ∣ p ∨ ¬b ∣ q) : domEntry b A hA p q = 0 := by
  by_cases len : q - p ≤ b
  swap
  · exact domEntry_large hA (hN.symm ▸ qN) (by omega)
  set T := q - p
  have pt : p + T = q := by omega
  have residue : (((p : ℤ) - k : ℤ) : ZMod b) = (p : ℤ) := by
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).2 bk, sub_zero]
  have diff := P T (by omega) len (p : ℤ) ((p : ℤ) - k) (by unfold Cut.Valid; omega)
    (by unfold Cut.Valid; omega) residue.symm
  rw [ZMod.castHom_self, RingHom.id_apply, Int.cast_natCast, ← Nat.cast_add, pt] at diff
  have he := diff (off.imp (fun not_d e => not_d ((ZMod.natCast_eq_zero_iff _ _).1 e))
    (fun not_d e => not_d ((ZMod.natCast_eq_zero_iff _ _).1 e)))
  rw [domC_nat hA (by omega), pt] at he
  rw [he, domC]
  by_cases pe : p = k
  · rw [pe, sub_self, ite_eq_left (by omega), Int.toNat_zero, zero_add, domEntry_opening]
  · exact ite_eq_right (by omega)

/-- The whole terminal private square of a long item is copied into the ambient word.
This includes the lower entries: only the far terms in the left gauge need the strict
grid comparison, and those terms cross the preceding grid with a private column. -/
theorem empty_long_last_square (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {x j : ℕ} (x1 : l - b < x) (xl : x < l) (j1 : l - b < j) (jl : j < l) :
    ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
      ent (cM I.connected I.span_eq) x (l - j) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have gl : b < l := by omega
  have Nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  obtain ⟨ba, bl, _, ν, μ, _, _⟩ := L.wide C Nz I pos gl
  have grid : b ∣ a + (l - b) := dvd_add ba (Nat.dvd_sub bl (dvd_refl b))
  have off : ¬b ∣ a + j := fun d => by
    have d' := Nat.dvd_sub d grid
    have := Nat.le_of_dvd (by omega) d'
    omega
  have itemFit : a + l < span A := I.lt_span
  have far (p : ℕ) (hp : p + b ≤ x) : ent (cM I.connected I.span_eq) p (l - j) = 0 := by
    have W : Wide A b (a + p) (a + j) a l := ⟨pos, itemFit, gl, by omega, by omega⟩
    have cut := empty_long_grid_zero h.left h.span_left P (k := a + (l - b)) (p := a + p)
      (q := a + j) (by omega) (by omega) (by omega) (by omega) grid (Or.inr off)
    rw [domEntry_item h.left (by omega) W, show a + p - a = p by omega,
      show a + j - a = j by omega] at cut
    have agr : ∀ k ≤ l, wordX (itemWord h.left pos itemFit) k = wordX D k ∧
        wordY (itemWord h.left pos itemFit) k = wordY D k := fun k hk =>
      ⟨((itemWord_spec h.left pos itemFit).wordX_eq k hk).trans (I.wordX_eq k hk).symm,
        ((itemWord_spec h.left pos itemFit).wordY_eq k hk).trans (I.wordY_eq k hk).symm⟩
    rw [domEntry_congr _ I.connected (itemWord_spec h.left pos itemFit).span_eq I.span_eq agr
      (by omega)] at cut
    rw [domEntry_root I.connected I.span_eq] at cut
    · exact cut
    · intro s w S
      have lb := S.2.1
      rw [I.span_eq] at lb
      have dw := L.aligned_inside C Nz I pos gl S.1 S.2.1 S.2.2.1
      have ds := Nat.dvd_sub bl (dvd_add dw.1 dw.2)
      have := Nat.le_of_dvd (by omega) ds
      have := S.2.2.2.2
      omega
  have block := I.local_block h.left h.span_left (x := x) (y := l - j) (by omega) (by omega)
  rw [show a + l - (l - j) = a + j by omega] at block
  have one := constantCoeff_nu I h.left
  rw [block, Finset.sum_eq_single_of_mem x (Finset.self_mem_range_succ _),
    Finset.sum_eq_single_of_mem (l - j) (Finset.self_mem_range_succ _), Nat.sub_self, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    one.1, one.2,
    one_mul, one_mul, ite_eq_right (by omega), sub_zero]
  · intro q hq ne
    have := Finset.mem_range.1 hq
    rw [μ (l - j - q) (by omega) (by omega), mul_zero, zero_mul]
  · intro p hp ne
    have := Finset.mem_range.1 hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.1 hq
    by_cases close : x - p < b
    · simp only [ν (x - p) (by omega) close, zero_mul]
    rcases eq_or_ne q (l - j) with rfl | qne
    · rw [ite_eq_right (by omega), sub_zero, far p (by omega), mul_zero]
    · rw [μ (l - j - q) (by omega) (by omega), mul_zero, zero_mul]

/-- Columns private to the last cell of a long item have zero entries before that cell,
also in the root. At the item's opening this uses its actual gauge, not a padded zero. -/
theorem empty_long_before_last (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {p j : ℕ} (hp : p ≤ a + (l - b)) (j1 : l - b < j) (jl : j < l) :
    ent (cM h.left h.span_left) p (N - (a + j)) = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have Nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  obtain ⟨ba, bl, _, _, μ, _, _⟩ := L.wide C Nz I pos (by omega : b < l)
  rcases lt_trichotomy p a with left | eq | right
  · exact cM_eq_zero_of_cut h.left h.span_left I.cut_left (by omega) (by omega) (by omega)
  · rw [eq]
    have e := I.opening_row h.left h.span_left (y := l - j) (by omega)
    rw [show a + l - (l - j) = a + j by omega, μ _ (by omega) (by omega), zero_mul, neg_zero] at e
    exact e
  have grid : b ∣ a + (l - b) := dvd_add ba (Nat.dvd_sub bl (dvd_refl b))
  have off : ¬b ∣ a + j := fun d => by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d grid)
    omega
  have z := empty_long_grid_zero h.left h.span_left P (p := p) (q := a + j) (by omega)
    (by omega) hp (by omega) grid (Or.inr off)
  have move := L.near_end C Nz I pos (by omega) (x := p - a) (j := j) (by omega)
    (by omega) jl (Or.inr (by omega))
  rw [show a + (p - a) = p by omega, z] at move
  exact move.symm

/-- The first private square is intrinsic as well, by the true turn of the same comparison. -/
theorem empty_long_first_square (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {x j : ℕ} (x0 : 0 < x) (xb : x < b) (j0 : 0 < j) (jb : j < b) :
    ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
      ent (cM I.connected I.span_eq) x (l - j) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have w : Wide A b a (a + l) a l := ⟨pos, I.lt_span, by omega, le_rfl, le_rfl⟩
  have Pr : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N (rotate A) h.rot.left) T := by
    intro T t1 tb y y' iy iy' e off
    rw [← turn_domC h.left h.span_left (by omega : 0 < T),
      ← turn_domC h.left h.span_left (by omega : 0 < T)]
    exact Cut.same_turn (dvd_refl b) ((ZMod.natCast_eq_zero_iff _ _).2 bN) (P T t1 tb)
      y y' iy iy' e off
  have sq := empty_long_last_square (Wide.lists_rot L) (Wide.chain_neg C) bN
    (I.turn h.left h.span_left) (w.turn h.left h.span_left).1 long Pr
    (x := l - j) (j := l - x) (by omega) (by omega) (by omega) (by omega)
  rw [show N - (a + l) + (l - j) = N - (a + j) by omega,
    show N - (N - (a + l) + (l - x)) = a + x by omega, show l - (l - x) = x by omega,
    Placements.cM_rotate_ent h.left h.span_left,
    Placements.cM_rotate_ent I.connected I.span_eq] at sq
  exact sq

/-- In the long-item alternative of `subsec:empty-colors`, a discrepancy in the
terminal square can be moved to the root before a genuine following cell. -/
theorem empty_long_move_last_change (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (bN : b ∣ N) (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (long : 2 * b ≤ l)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {r j : ℕ} (r0 : 0 < r) (rb : r < b) (j0 : 0 < j) (jb : j < b)
    (changed : ent (cM I.connected I.span_eq) (l - b + r) (l - (l - b + j)) ≠
      ent (cM h.left h.span_left) r (N - j)) :
    ∃ s, b ∣ s ∧ s + 2 * b ≤ N ∧
      (∀ p ≤ s, ent (cM h.left h.span_left) p (N - (s + j)) = 0) ∧
      ent (cM h.left h.span_left) (s + r) (N - (s + j)) ≠
        ent (cM h.left h.span_left) r (N - j) := by
  have st : a + l < N := h.span_left ▸ I.lt_span
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos
    (by omega : b < l)
  have room := Nat.le_of_dvd (show 0 < N - (a + l) by omega) (Nat.dvd_sub bN (dvd_add ba bl))
  refine ⟨a + (l - b), dvd_add ba (Nat.dvd_sub bl (dvd_refl b)), by omega, ?_, ?_⟩
  · intro p hp
    rw [Nat.add_assoc]
    exact empty_long_before_last L C bN I pos long P hp (by omega) (by omega)
  rw [Nat.add_assoc, Nat.add_assoc, empty_long_last_square L C bN I pos long P (by omega)
    (by omega) (by omega) (by omega)]
  exact changed

/-- Continue a column from the moved last cell through a common weak prefix after the
following grid. The grid values are not identified. The prefix must supply the actual
holes and tests of `eq:hole-force`, and the source columns must agree on the private cell. -/
theorem empty_long_column_cross (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {E : Diagram} {hE : IsConnectedSkew E} {m e c J r : ℕ} {hm : span E = m}
    (W : Slab.Window hE hm e c) (em : e + c < m) (cb : c < b)
    (J0 : 0 < J) (Jb : J < b) (r0 : 0 < r) (rc : r ≤ c)
    (ref : ∀ σ, 0 < σ → σ ≤ c →
      (wordX E (e + σ) = 1 ↔ wordX A (b + σ) = 1) ∧
      (wordY E (e + σ) = 1 ↔ wordY A (b + σ) = 1))
    (next : ∀ σ, 0 < σ → σ ≤ c →
      (wordX E (e + σ) = 1 ↔ wordX A (a + l + σ) = 1) ∧
      (wordY E (e + σ) = 1 ↔ wordY A (a + l + σ) = 1))
    (inputs : ∀ σ, 0 < σ → σ ≤ c → wordY A σ = 1 → wordY A (b + σ) = 1)
    (tests : ∀ σ, 0 < σ → σ ≤ c → wordX A (b + σ) = 1 → wordX A σ = 1)
    (before : ∀ x, 0 < x → x < b →
      ent (cM I.connected I.span_eq) (l - b + x) (l - (l - b + J)) =
        ent (cM h.left h.span_left) x (N - J)) :
    ent (cM h.left h.span_left) (a + l + r) (N - (a + (l - b) + J)) =
      ent (cM h.left h.span_left) (b + r) (N - J) := by
  have hN : a + l < N := h.span_left ▸ I.lt_span
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C ((ZMod.natCast_eq_zero_iff _ _).2 bN) I pos
    (by omega : b < l)
  have room := Nat.le_of_dvd (show 0 < N - (a + l) by omega) (Nat.dvd_sub bN (dvd_add ba bl))
  let s := a + (l - b)
  have sg : s + b = a + l := by dsimp [s]; omega
  have eq := WideCross.column_cross h.left h.left (p₁ := 0) (p₂ := s) (J := J)
    h.span_left h.span_left W em (by omega) (by omega) J0 Jb
    (by simpa only [Nat.zero_add] using ref) (by simpa only [sg] using next)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by simpa only [Nat.zero_add] using inputs) (by simpa only [Nat.zero_add] using tests)
    (fun x hx xb => ?_) (fun x hx => ?_) (fun x hx => ?_) r0 rc
  · unfold WideCross.gridCol at eq
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show ((s : ℤ) + (↑(b + r) : ℤ)).toNat = a + l + r by omega] at eq
    simp only [Nat.cast_zero, zero_add, Int.toNat_natCast] at eq
    exact eq.symm
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx.le
    unfold WideCross.gridCol
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show ((s : ℤ) + x).toNat = a + (l - b + x) by dsimp [s]; omega,
      show s + J = a + (l - b + J) by dsimp [s]; omega,
      empty_long_last_square L C bN I pos long P (by omega) (by omega) (by omega) (by omega)]
    simp only [Nat.cast_zero, zero_add, Int.toNat_natCast]
    exact (before x (by omega) (by omega)).symm
  · unfold WideCross.gridCol
    split_ifs
    · rw [Nat.cast_zero, zero_add, Int.toNat_of_nonpos hx]
      exact ent_cM_row_zero _ _ _
    · rfl
  · unfold WideCross.gridCol
    split_ifs
    · rw [show s + J = a + (l - b + J) by dsimp [s]; omega]
      exact empty_long_before_last L C bN I pos long P (by change _ ≤ s; omega)
        (by omega) (by omega)
    · rfl

/-- A genuine clipped crossing has a full-margin zero representative if there is an
interior grid cut of the intrinsic long item, either immediately before or after its site. -/
theorem empty_long_crossing_of_inner_cut (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (bN : b ∣ N)
    (I : ItemOf A a l D) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    {k : ℕ} (kb : b ≤ k) (kl : k + b ≤ l) (bk : b ∣ k)
    (cut : IsCut D (k - 1) ∨ IsCut D k)
    {T : ℕ} {y : ℤ} (Tb : T ≤ b)
    (cross : (y < 0 ∧ 0 < y + T) ∨ (y < N ∧ (N : ℤ) < y + T)) :
    ∃ z, Cut.Inner b N T z ∧ (z : ZMod b) = (y : ZMod b) ∧ domC b N A h.left T z = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : a + l < N := h.span_left ▸ I.lt_span
  have Nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C Nz I pos (by omega : b < l)
  have ab := Nat.le_of_dvd (show 0 < a by have := I.one_le; omega) ba
  have eb := Nat.le_of_dvd (show 0 < N - (a + l) by omega) (Nat.dvd_sub bN (dvd_add ba bl))
  have ks : ((a + k : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add ba bk)
  have cutEntry (x : ℕ) (xk : x < k) (kx : k < x + T) (xl : x + T ≤ l) :
      domC b N A h.left T ((a + x : ℕ) : ℤ) = 0 := by
    have w : Wide A b (a + x) (a + x + T) a l := ⟨pos, I.lt_span, by omega, by omega, by omega⟩
    let spec := itemWord_spec h.left w.1 w.2.1
    have agree : ∀ t ≤ l, wordX (itemWord h.left w.1 w.2.1) t = wordX D t ∧
        wordY (itemWord h.left w.1 w.2.1) t = wordY D t := fun t ht =>
      ⟨(spec.wordX_eq t ht).trans (I.wordX_eq t ht).symm,
        (spec.wordY_eq t ht).trans (I.wordY_eq t ht).symm⟩
    rw [domC_nat h.left (by omega), domEntry_item h.left (by omega) w,
      show a + x - a = x by omega, show a + x + T - a = x + T by omega,
      domEntry_congr spec.connected I.connected spec.span_eq I.span_eq agree (by omega)]
    rcases cut with pre | post
    · exact domEntry_cut I.connected pre (by omega) (by omega) (I.span_eq.symm ▸ xl)
    · exact domEntry_cut I.connected post (by omega) (by omega) (I.span_eq.symm ▸ xl)
  rcases cross with ⟨yn, yt⟩ | ⟨yn, yt⟩
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (k : ℤ) + y by omega)
    refine ⟨((a + x : ℕ) : ℤ), ⟨by omega, by omega⟩, ?_,
      cutEntry x (by omega) (by omega) (by omega)⟩
    rw [show ((a + x : ℕ) : ℤ) = ((a + k : ℕ) : ℤ) + y by omega,
      Int.cast_add, Int.cast_natCast, ks, zero_add]
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (k : ℤ) + (y - N) by omega)
    refine ⟨((a + x : ℕ) : ℤ), ⟨by omega, by omega⟩, ?_,
      cutEntry x (by omega) (by omega) (by omega)⟩
    rw [show ((a + x : ℕ) : ℤ) = ((a + k : ℕ) : ℤ) + (y - N) by omega,
      Int.cast_add, Int.cast_natCast, ks, Int.cast_sub, Int.cast_natCast, Nz, sub_zero, zero_add]

/-- In a smallest cell domain the strict comparisons supply both mixed contacts, hence
the weak-or-leaf classification. The zero reference is the genuine root opening. -/
theorem empty_cell_local (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i : Wide.CellDomain h 0 Φ) :
    ∃ k M, k * b = i.k * b - i.a ∧ Wide.Local b k M i.dom.pair ∧
      ∀ p q, p < q → q ≤ i.l → p < k * b + b → k * b < q →
        ent (cM i.dom.pair.left i.dom.pair.span_left) p (i.l - q)
          = domEntry b A h.left (i.a + p) (i.a + q) := by
  have da := i.dom.dvd_offset
  have lo := i.low
  have hi := i.high
  have span := i.dom.pair.span_left
  have room := i.dom.fit
  obtain ⟨k, hk⟩ := Nat.dvd_sub (dvd_mul_left b i.k) da
  obtain ⟨M, hM⟩ := i.dom.dvd_span
  have ek : k * b = i.k * b - i.a := by rw [hk, mul_comm]
  have eb : k * b + b ≤ i.l := by omega
  have eM : i.l = M * b := by rw [hM, mul_comm]
  have kM : k < M := Nat.lt_of_mul_lt_mul_right (by omega : k * b < M * b)
  have no (s w : ℕ) (J : IsPositiveItem (wordX i.D) (wordY i.D) s (s + w))
      (proper : s + w < i.l) (wide : b < w) (hx : s < k * b + b) (hy : k * b < s + w) : False := by
    have hb : s + w < SkewGluing.span i.D := span.symm ▸ proper
    obtain ⟨ds, dw, _⟩ := i.dom.lists.wide C ((ZMod.natCast_eq_zero_iff _ _).2 i.dom.dvd_span)
      (itemWord_spec i.dom.pair.left J hb) J wide
    have left : s ≤ k * b := by
      by_contra! late
      have gap := Nat.le_of_dvd (show 0 < s - k * b by omega) (Nat.dvd_sub ds (dvd_mul_left b k))
      omega
    have right : k * b + b ≤ s + w := by
      by_contra! early
      have dkb : b ∣ k * b + b := dvd_add (dvd_mul_left b k) (dvd_refl b)
      have gap := Nat.le_of_dvd (show 0 < k * b + b - (s + w) by omega)
        (Nat.dvd_sub dkb (dvd_add ds dw))
      omega
    exact i.small s w J proper wide ⟨by omega, by omega⟩
  have own (p q : ℕ) (pq : p < q) (ql : q ≤ i.l) (o1 : p < k * b + b) (o2 : k * b < q) :
      ent (cM i.dom.pair.left i.dom.pair.span_left) p (i.l - q)
        = domEntry b A h.left (i.a + p) (i.a + q) := by
    rw [i.dom.inside p q pq ql, domEntry_root i.dom.pair.left span]
    intro s w W
    exact no s w W.1 (span ▸ W.2.1) W.2.2.1
      (by have := W.2.2.2.1; omega) (by have := W.2.2.2.2; omega)
  refine ⟨k, M, ek, ⟨b2, eM, kM, ?_, ?_⟩, own⟩
  · intro s q J qs h1 h2
    by_contra! wide
    have e : s + (q - s) = q := by have := J.lt; omega
    exact no s (q - s) (by rwa [e]) (by rw [e]; exact span ▸ qs)
      (by omega) h1 (by rwa [e])
  · intro p T j t1 _ p1 p2 pl o1 o2 off
    rw [own p (p + T) (by omega) pl o1 o2]
    have off' : ¬b ∣ i.a + p ∨ ¬b ∣ i.a + (p + T) :=
      off.imp (fun c h => c ((Nat.dvd_add_right da).1 h))
        (fun c h => c ((Nat.dvd_add_right da).1 h))
    exact empty_long_grid_zero h.left h.span_left P (k := i.a + j * b)
      (by omega) (by omega) (by omega) (by omega) (dvd_add da (dvd_mul_left b j)) off'

/-- The complete square in the smallest domain is a weak window with the root's low units.
For a leaf its gauges are paid by the two strict grid contacts. -/
theorem empty_cell_window (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i : Wide.CellDomain h 0 Φ) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E) (m : ℕ) (hm : span E = m)
      (s : ℕ) (_ : Slab.Window hE hm s (b - 1)),
      (∀ x, 0 < x → x < b → s + x < m ∧
        wordX E (s + x) = wordX i.D (i.k * b - i.a + x) ∧
        wordY E (s + x) = wordY i.D (i.k * b - i.a + x)) ∧
      (∀ x y, 0 < x → x < b → 0 < y → y < b →
        ent (cM hE hm) (s + x) (m - (s + y)) =
          ent (cM i.dom.pair.left i.dom.pair.span_left) (i.k * b - i.a + x)
            (i.l - (i.k * b - i.a + y))) ∧
      Slab.CommonUnits hE h.left (b - 1) ∧
      ∀ x y, 0 < x → x < y → y < b →
        ent (cM hE hm) (s + x) (m - (s + y)) = domEntry b A h.left (i.k * b + x) (i.k * b + y) := by
  obtain ⟨k, M, ek, loc, own⟩ := empty_cell_local C b2 P i
  obtain ⟨E, hE, m, hm, s, w, labels, ker, units, _⟩ := loc.cell_data
  have low := i.low
  have high := i.high
  refine ⟨E, hE, m, hm, s, w, fun x x0 xb => by rw [← ek]; exact labels x x0 xb,
    fun x y x0 xb y0 yb => by rw [← ek]; exact ker x y x0 xb y0 yb,
    ⟨fun j jb => (units.left j jb).trans ?_, fun j jb => (units.right j jb).trans ?_⟩,
    fun x y x0 xy yb => ?_⟩
  · simpa only [uS, PowerSeries.coeff_mk] using i.dom.units j (by omega)
  · simpa only [uS, PowerSeries.coeff_mk] using i.dom.turned j (by omega)
  · rw [ker x y x0 (by omega) (by omega) yb, own _ _ (by omega) (by omega) (by omega) (by omega),
      show i.a + (k * b + x) = i.k * b + x by omega,
      show i.a + (k * b + y) = i.k * b + y by omega]

omit [NeZero b] in
private theorem empty_private_eq (hA : IsConnectedSkew A)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A hA) T)
    {k k' x y : ℕ} (xy : x < y) (x0 : 0 < x) (yb : y < b)
    (kb : k * b + y ≤ N) (kb' : k' * b + y ≤ N) :
    domEntry b A hA (k * b + x) (k * b + y) =
      domEntry b A hA (k' * b + x) (k' * b + y) := by
  have cast (j : ℕ) : (((j * b + x : ℕ) : ℤ) : ZMod b) = x := by
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  have diff := P (y - x) (by omega) (by omega) ((k * b + x : ℕ) : ℤ) ((k' * b + x : ℕ) : ℤ)
    (by unfold Cut.Valid; omega) (by unfold Cut.Valid; omega) ((cast k).trans (cast k').symm)
  rw [ZMod.castHom_self, RingHom.id_apply, cast] at diff
  have p : (x : ZMod b) ≠ 0 := fun e => by
    have := Nat.le_of_dvd x0 ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  have same := diff (Or.inl p)
  rwa [domC_nat hA (by omega), domC_nat hA (by omega),
    show k * b + x + (y - x) = k * b + y by omega,
    show k' * b + x + (y - x) = k' * b + y by omega] at same

/-- Block triangularity and `eq:one-change` for the actual empty-width cells.
The reference is the initial cell of the root. -/
theorem empty_cell_blocks (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (bN : b ∣ N) (two : 2 * b ≤ N)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i : Wide.CellDomain h 0 Φ) :
    (∀ r j, 0 < j → j ≤ r → r < b → Wide.cellChange i r j ≠ 0 →
      ∃ z, j ≤ z ∧ z ≤ r ∧ Wide.cellChange i z z ≠ 0) ∧
    ∀ m r j, 0 < j → j ≤ r → r < b → r - j < m → Wide.cellChange i r j ≠ 0 →
      (∀ z, 0 < z → z < b → Wide.cellChange i z z ≠ 0 → m ∣ z) →
      ∀ z, j ≤ z → z ≤ r → Wide.cellChange i z z ≠ 0 →
        Wide.cellChange i r j * Wide.cellChange i z z =
          Wide.cellChange i r z * Wide.cellChange i z j := by
  let root : Wide.CellDomain h 0 Φ :=
    { k := 0
      inside := by omega
      a := 0
      l := N
      D := A
      D' := B
      dom := Domain.root L bN two
      low := Nat.zero_le _
      high := by omega
      small := fun a' l' It _ _ c => by have := It.one_le; omega }
  obtain ⟨E, hE, m, hm, s, w, _, ker, units, vis⟩ := empty_cell_window C b2 P i
  obtain ⟨E₀, hE₀, m₀, hm₀, s₀, w₀, _, ker₀, units₀, vis₀⟩ := empty_cell_window C b2 P root
  have rootKer (x y : ℕ) (x0 : 0 < x) (xb : x < b) (y0 : 0 < y) (yb : y < b) :
      ent (cM hE₀ hm₀) (s₀ + x) (m₀ - (s₀ + y)) = ent (cM h.left h.span_left) x (N - y) := by
    simpa only [root, Domain.root, Nat.zero_mul, Nat.sub_zero, Nat.zero_add] using
      ker₀ x y x0 xb y0 yb
  have common : Slab.CommonUnits hE hE₀ (b - 1) :=
    ⟨fun t ht => (units.left t ht).trans (units₀.left t ht).symm,
      fun t ht => (units.right t ht).trans (units₀.right t ht).symm⟩
  have square (x y : ℕ) (x0 : 0 < x) (xb : x < b) (y0 : 0 < y) (yb : y < b) :
      ent (cM hE hm) (s + x) (m - (s + y)) - ent (cM hE₀ hm₀) (s₀ + x) (m₀ - (s₀ + y))
        = Wide.cellChange i x y := by
    rw [ker x y x0 xb y0 yb, rootKer x y x0 xb y0 yb]
    rfl
  refine Wide.block_of_windows w w₀ common (Wide.cellChange i) (fun x y => ?_)
    fun x y x0 xy yb => ?_
  · have hx := x.isLt
    have hy := y.isLt
    change ent (cM hE hm) (s + 1 + x.val) (m - (s + 1 + y.val))
      - ent (cM hE₀ hm₀) (s₀ + 1 + x.val) (m₀ - (s₀ + 1 + y.val)) = _
    simp only [add_right_comm _ 1, add_assoc]
    exact square _ _ (by omega) (by omega) (by omega) (by omega)
  · rw [← square x y x0 (by omega) (by omega) yb, vis x y x0 xy yb, vis₀ x y x0 xy yb, sub_eq_zero]
    exact empty_private_eq h.left P xy x0 yb (by have := i.inside; omega)
      (by have := root.inside; omega)

/-- The delay induction on the actual long-item cells, after their strict comparison and
single-change identities. Only the positive-delay and zero-delay physical equations remain. -/
theorem empty_long_diagonal_of_rows [NeZero d] (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) (I : ItemOf A a l D)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (row : let F := fun v (t : ZMod b) => Φ v (t + v)
      ∀ (o : Bool) (i : Wide.CellDomain h 0 Φ) (n : ℕ), 0 < n → n < b →
        (∀ (i' : Wide.CellDomain h 0 Φ) r j, 0 < j → j ≤ r → r < b → Wide.cellChange i' r j ≠ 0 →
          n ≤ r - j + min (Placements.delayAt F r) (Placements.delayAt F j)) →
        ∀ x, 0 < x → x + n < b → Placements.oriented b Wide.cellChange o i x x ≠ 0 →
          ∀ t : ℕ, 0 < t → t + n < b → ¬(∀ v < n, Function.Periodic (F v) ((t : ZMod b) + n)) →
            Placements.oriented b Wide.cellChange o i x x * (F n (t + x) - F n t)
              + ∑ v ∈ Finset.range n, Placements.oriented b Wide.cellChange o i (x + n - v) x
                * (F v (t + (n - v : ℕ)) - F v t) = 0)
    (zero : ∀ (i : Wide.CellDomain h 0 Φ) x, 0 < x → x < b → Wide.cellChange i x x ≠ 0 →
      Function.Periodic (Φ 0) (x : ZMod b)) : Wide.CellDiagonal h 0 Φ := by
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have two : 2 * b ≤ N := by omega
  have P := empty_long_strict L C bN I pos long
  have refl : ∀ u < b, ∀ z : ZMod b, Φ u ((u : ZMod b) - z) = -Φ u z := by
    obtain ⟨Ψ, off, _, CΨ, r⟩ := Wide.exists_reflected L C two bN
    have same : Ψ = Φ := by
      funext u z
      by_cases atZero : u = 0 ∧ z = 0
      · rw [atZero.1, atZero.2, CΨ.lead, C.lead]
      · exact off u z (not_and_or.1 atZero)
    intro u hu z
    have e := r u hu z
    rwa [same, Nat.cast_zero, sub_zero] at e
  have skew (v : ℕ) (vb : v < b) (t : ZMod b) :
      Φ v (-v - t + v) = -Φ v (t + v) := by
    rw [show -v - t + v = (v : ZMod b) - (t + v) by ring]
    exact refl v vb _
  have block := empty_cell_blocks L C b2 bN two P
  have vanish := Placements.delay_stationary (fun v (t : ZMod b) => Φ v (t + v))
    (Wide.cellChange (h := h) (H := 0) (Φ := Φ)) skew (Wide.lists_grow C).1 (Wide.lists_grow C).2
    (fun i => (block i).1)
    (fun i m r j _ => (block i).2 m r j) row (by simpa only [Nat.cast_zero, add_zero] using zero)
  intro k kN a l E E' S low high small x x0 xb
  exact sub_eq_zero.1 (vanish ⟨k, kN, a, l, E, E', S, low, high, small⟩ x x0 xb)

/-- Once the diagonal equations close, the actual long-item reading supplies both labels,
by `eq:flag-count` applied to the whole individual windows. -/
theorem empty_long_stationary_of_diagonal [NeZero d] (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) (I : ItemOf A a l D)
    (pos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (long : 2 * b ≤ l)
    (diag : Wide.CellDiagonal h 0 Φ) : Induction.StationaryPrivate A b := by
  have fit : a + l < N := h.span_left ▸ I.lt_span
  have two : 2 * b ≤ N := by omega
  have P := empty_long_strict L C bN I pos long
  have cell (k : ℕ) (hk : k * b + b ≤ N) :
      ∃ (E : Diagram) (hE : IsConnectedSkew E) (m : ℕ) (hm : span E = m)
        (s : ℕ) (_ : Slab.Window hE hm s (b - 1)),
        (∀ x, 0 < x → x < b → s + x < m ∧
          wordX E (s + x) = wordX A (k * b + x) ∧ wordY E (s + x) = wordY A (k * b + x)) ∧
        (∀ x, 0 < x → x < b →
          ent (cM hE hm) (s + x) (m - (s + x)) = ent (cM h.left h.span_left) x (N - x)) ∧
        ∀ x y, 0 < x → x < y → y < b →
          ent (cM hE hm) (s + x) (m - (s + y)) = domEntry b A h.left (k * b + x) (k * b + y) := by
    obtain ⟨o, w, F, F', S, lo, hi, words, small⟩ :=
      Wide.exists_cell_domain L C bN two (I := k * b) (J := k * b + b) hk (by omega)
    let i : Wide.CellDomain h 0 Φ := ⟨k, hk, o, w, F, F', S, lo, hi, small⟩
    obtain ⟨E, hE, m, hm, s, win, labels, ker, _, vis⟩ := empty_cell_window C b2 P i
    refine ⟨E, hE, m, hm, s, win, fun x x0 xb => ?_, fun x x0 xb => ?_, vis⟩
    · obtain ⟨xm, wx, wy⟩ := labels x x0 xb
      have word := words (k * b - o + x) (by omega)
      rw [show o + (k * b - o + x) = k * b + x by omega] at word
      exact ⟨xm, wx.trans word.1, wy.trans word.2⟩
    · rw [ker x x x0 xb x0 xb]
      exact diag k hk o w F F' S lo hi small x x0 xb
  intro label x k x0 xb xN
  have xN' : k * b + x ≤ N := h.span_left ▸ xN
  have kb : k * b + b ≤ N := by
    have d := Nat.le_of_dvd (show 0 < N - k * b by omega) (Nat.dvd_sub bN (dvd_mul_left b k))
    omega
  obtain ⟨E, hE, m, hm, s, w, labels, dia, vis⟩ := cell k kb
  obtain ⟨F, hF, n, hn, t, w₀, labels₀, dia₀, vis₀⟩ := cell 0 (by omega)
  have masks := Placements.masks_of_visible w w₀ fun i j ij => by
    have hi := i.isLt
    have hj := j.isLt
    have le := Fin.le_def.1 ij
    change ent (cM hE hm) (s + 1 + i.val) (m - (s + 1 + j.val)) =
      ent (cM hF hn) (t + 1 + i.val) (n - (t + 1 + j.val))
    simp only [add_right_comm _ 1, add_assoc]
    rcases eq_or_lt_of_le le with eq | lt
    · rw [← eq, dia _ (by omega) (by omega), dia₀ _ (by omega) (by omega)]
    · rw [vis _ _ (by omega) (by omega) (by omega), vis₀ _ _ (by omega) (by omega) (by omega)]
      exact empty_private_eq h.left P (by omega) (by omega) (by omega) (by omega) (by omega)
  let i : Fin (b - 1) := ⟨x - 1, by omega⟩
  have membership : ∀ {E : Diagram} {hE : IsConnectedSkew E} {m s : ℕ} {hm : span E = m}
      (W : Slab.Window hE hm s (b - 1)), s + x < m →
      (i ∈ Slab.wS W ↔ wordY E (s + x) = 1) ∧
      (i ∈ Slab.wP W ↔ wordX E (s + x) = 1) := by
    intro E hE m s hm W ok
    have idx : (Slab.pos W i).val = s + x := by
      rw [Slab.pos_val]
      change s + 1 + (x - 1) = s + x
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, idx, hm]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, idx, hm]
      exact ⟨fun h => h.2.1.2, fun h => ⟨Finset.mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  obtain ⟨lt, wx, wy⟩ := labels x x0 xb
  obtain ⟨lt₀, wx₀, wy₀⟩ := labels₀ x x0 xb
  simp only [Nat.zero_mul, Nat.zero_add] at wx₀ wy₀
  have ms := (membership w lt).1.symm.trans
    ((show i ∈ Slab.wS w ↔ i ∈ Slab.wS w₀ by rw [masks.1]).trans (membership w₀ lt₀).1)
  have mp := (membership w lt).2.symm.trans
    ((show i ∈ Slab.wP w ↔ i ∈ Slab.wP w₀ by rw [masks.2]).trans (membership w₀ lt₀).2)
  rw [wx, wx₀] at mp
  rw [wy, wy₀] at ms
  have cw := closedWord_wordX_wordY h.left
  have hb := cw.binary (k * b + x) (by omega) (by rw [h.span_left]; omega)
  have hb₀ := cw.binary x x0 (by rw [h.span_left]; omega)
  cases label
  · change wordX A (k * b + x) = wordX A x
    rcases hb.1 with c | c <;> rcases hb₀.1 with e | e <;> omega
  · change wordY A (k * b + x) = wordY A x
    rcases hb.2 with c | c <;> rcases hb₀.2 with e | e <;> omega

/-- A column within `n` of the end of the cell has the same private values as its
reference, if every change of a diagonal position has delay at least `n`. -/
theorem empty_cell_tail_agrees [NeZero d] (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) (two : 2 * b ≤ N)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i : Wide.CellDomain h 0 Φ) {n J : ℕ} (n0 : 0 < n) (nb : n < b)
    (J0 : 0 < J) (Jb : J < b) (near : b ≤ J + n)
    (minimal : ∀ z, 0 < z → z < b → Wide.cellChange i z z ≠ 0 →
      ∀ v < n, Function.Periodic (fun t : ZMod b => Φ v (t + v)) (z : ZMod b)) :
    ∀ x, 0 < x → x < b → Wide.cellChange i x J = 0 := by
  intro x x0 xb
  rcases lt_or_ge x J with lt | le
  · obtain ⟨E, hE, m, hm, s, w, _, ker, _, vis⟩ := empty_cell_window C b2 P i
    have small : domEntry b A h.left x J = ent (cM h.left h.span_left) x (N - J) := by
      refine domEntry_root h.left h.span_left fun p q W => ?_
      have d := (L.alignedItems C bN p q W.1 W.2.1 W.2.2.1).1
      have := Nat.le_of_dvd (by have := W.1.one_le; omega) d
      have := W.2.2.2.1
      omega
    have exact' := empty_private_eq h.left P (k := i.k) (k' := 0) lt x0 Jb
      (by have := i.inside; omega) (by omega)
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, small] at exact'
    unfold Wide.cellChange
    rw [← ker x J x0 xb J0 Jb, vis x J x0 lt Jb, exact', sub_self]
  · by_contra ne
    obtain ⟨z, jz, zx, change⟩ := (empty_cell_blocks L C b2 bN two P i).1 x J J0 le xb ne
    have zval : (z : ZMod b).val = z := ZMod.val_natCast_of_lt (by omega)
    have nz : (z : ZMod b) ≠ 0 := fun e => by rw [e, ZMod.val_zero] at zval; omega
    have : NeZero (z : ZMod b) := ⟨nz⟩
    have h := (Wide.lists_grow C).1 n n0 nb _ (neg_ne_zero.2 nz)
      (fun v hv => (minimal z (by omega) (by omega) change v hv).neg)
    rw [ZMod.val_neg_of_ne_zero, zval] at h
    omega

/-- At minimum delay, the actual terminal column supplies the incoming comparison for
`empty_long_column_cross`. Alignment guarantees that no child contains the terminal cell. -/
theorem empty_long_terminal_tail [NeZero d] (L : Lists h 0 b Φ) (C : Chain 0 d b B₀ Φ)
    (b2 : 2 ≤ b) (bN : b ∣ N) (pos : IsPositiveItem (wordX A) (wordY A) a (a + l))
    (proper : a + l < span A) (long : 2 * b ≤ l) {n J : ℕ}
    (n0 : 0 < n) (nb : n < b) (J0 : 0 < J) (Jb : J < b) (near : b ≤ J + n)
    (minimal : ∀ (i : Wide.CellDomain h 0 Φ) z, 0 < z → z < b → Wide.cellChange i z z ≠ 0 →
      ∀ v < n, Function.Periodic (fun t : ZMod b => Φ v (t + v)) (z : ZMod b)) :
    let I := itemWord_spec h.left pos proper
    ∀ x, 0 < x → x < b →
      ent (cM I.connected I.span_eq) (l - b + x) (l - (l - b + J)) =
        ent (cM h.left h.span_left) x (N - J) := by
  intro I x x0 xb
  have fit : a + l < N := h.span_left ▸ proper
  have two : 2 * b ≤ N := by omega
  have Nz : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bN
  have gl : b < l := by omega
  obtain ⟨ba, bl, _, _, _, _⟩ := L.wide C Nz I pos gl
  obtain ⟨E', ⟨S⟩⟩ := Wide.child_words (Domain.root L bN two) C pos proper gl
  have S' : Domain h 0 b Φ a l (itemWord h.left pos proper) E' := by
    simpa only [Nat.zero_add] using S
  obtain ⟨k, hk⟩ := dvd_add ba (Nat.dvd_sub bl (dvd_refl b))
  have ek : k * b = a + (l - b) := by rw [hk, mul_comm]
  let i : Wide.CellDomain h 0 Φ :=
    { k := k
      inside := by omega
      a := a
      l := l
      D := itemWord h.left pos proper
      D' := E'
      dom := S'
      low := by omega
      high := by omega
      small := fun p q J' pq bq claims => by
        have s : p + q < span (itemWord h.left pos proper) := I.span_eq.symm ▸ pq
        obtain ⟨dp, dq⟩ := L.aligned_inside C Nz I pos gl J' s bq
        have := Nat.le_of_dvd (by omega) (Nat.dvd_sub bl (dvd_add dp dq))
        omega }
  have P := empty_long_strict L C bN I pos long
  have same := sub_eq_zero.1
    (empty_cell_tail_agrees L C b2 bN two P i n0 nb J0 Jb near (minimal i) x x0 xb)
  change ent (cM (itemWord_spec h.left pos proper).connected
      (itemWord_spec h.left pos proper).span_eq) (k * b - a + x) (l - (k * b - a + J)) =
        ent (cM h.left h.span_left) x (N - J) at same
  rwa [show k * b - a = l - b by omega] at same

/-- The whole individual square of a cell in its smallest domain. -/
noncomputable def emptyCellSq (i : Wide.CellDomain h 0 Φ) (x y : ℕ) : HField :=
  ent (cM i.dom.pair.left i.dom.pair.span_left) (i.k * b - i.a + x) (i.l - (i.k * b - i.a + y))

/-- Strict grid zeros wall the complete square in the cell's own smallest domain, including
when the cell itself is a width-`b` leaf. -/
theorem empty_cell_walls (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i : Wide.CellDomain h 0 Φ) :
    ∃ k, k * b = i.k * b - i.a ∧ k * b + b ≤ i.l ∧
      Wide.LeftWall (Wide.domBoard i.dom) b k ∧ Wide.RightWall (Wide.domBoard i.dom) b k := by
  obtain ⟨k, _, ek, loc, own⟩ := empty_cell_local C b2 P i
  have fit := loc.room
  have df := i.dom.fit
  have da := i.dom.dvd_offset
  have d (j : ℕ) : b ∣ i.a + j * b := dvd_add da (dvd_mul_left b j)
  have off {p : ℕ} (p1 : k * b < p) (pb : p < k * b + b) : ¬b ∣ i.a + p := fun dp => by
    have len := Nat.le_of_dvd (show 0 < i.a + p - (i.a + k * b) by omega)
      (Nat.dvd_sub dp (d k))
    omega
  refine ⟨k, ek, fit, ?_, ?_⟩
  · intro p q pk kq qb
    by_cases valid : 0 ≤ p ∧ q ≤ i.l
    swap
    · exact Wide.domBoard_out i.dom valid
    obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le valid.1
    obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    rw [Wide.domBoard_nat i.dom (by omega), own _ _ (by omega) (by omega) (by omega) (by omega)]
    exact empty_long_grid_zero h.left h.span_left P (k := i.a + k * b)
      (by omega) (by omega) (by omega) (by omega) (d k) (Or.inr (off (by omega) (by omega)))
  · intro p q kp pb bq
    by_cases valid : 0 ≤ p ∧ q ≤ i.l
    swap
    · exact Wide.domBoard_out i.dom valid
    obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le valid.1
    obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    rw [Wide.domBoard_nat i.dom (by omega), own _ _ (by omega) (by omega) (by omega) (by omega)]
    have dk : b ∣ i.a + (k * b + b) := dvd_add da (dvd_add (dvd_mul_left b k) (dvd_refl b))
    exact empty_long_grid_zero h.left h.span_left P (k := i.a + (k * b + b))
      (by omega) (by omega) (by omega) (by omega) dk (Or.inl (off (by omega) (by omega)))

/-- Compensated idempotence annihilates the actual diagonal discrepancy of two cells
at any phase with nonzero leading profile. -/
theorem empty_cells_idempotence (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i j : Wide.CellDomain h 0 Φ) {r : ℕ} (r0 : 0 < r) (rb : r < b) :
    Φ 0 r * (emptyCellSq i r r - emptyCellSq j r r) = 0 := by
  have line (i' : Wide.CellDomain h 0 Φ) :
      WideCross.cellTrace (wS h.left * hS) Φ (emptyCellSq i') r = Φ 0 r + Φ 0 r * Φ 0 r := by
    obtain ⟨k, ek, fit, lw, rw⟩ := empty_cell_walls C b2 P i'
    refine WideCross.cell_line_of_walls i'.dom fit lw rw (emptyCellSq i') ?_ r0 rb
    intro x y x0 xb y0 yb
    rw [Wide.domBoard_nat i'.dom (by omega), ek]
    rfl
  have strict (i' : Wide.CellDomain h 0 Φ) {x y : ℕ} (x0 : 0 < x) (xy : x < y) (yb : y < b) :
      emptyCellSq i' x y = domEntry b A h.left (i'.k * b + x) (i'.k * b + y) := by
    obtain ⟨E, hE, m, hm, s, w, _, ker, _, vis⟩ := empty_cell_window C b2 P i'
    rw [emptyCellSq, ← ker x y x0 (by omega) (by omega) yb]
    exact vis x y x0 xy yb
  refine WideCross.idem_of_cell_traces (h := h) r0 rb _ _ (fun x y x0 xy yb => ?_)
    ((line i).trans (line j).symm)
  rw [strict i x0 xy yb, strict j x0 xy yb]
  exact empty_private_eq h.left P xy x0 yb (by have := i.inside; omega)
    (by have := j.inside; omega)

private theorem empty_cell_model (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i : Wide.CellDomain h 0 Φ) :
    ∃ κ, ∃ W : Wide.CellWin i.dom.pair b κ, κ * b = i.k * b - i.a ∧
      (∀ x y, 0 < x → x < b → 0 < y → y < b → W.sq x y = emptyCellSq i x y) ∧
      Slab.CommonUnits W.hE h.left (b - 1) := by
  obtain ⟨κ, _, ek, loc, _⟩ := empty_cell_local C b2 P i
  obtain ⟨E, hE, m, hm, s, w, labels, ker, units, inside⟩ := loc.cell_data
  exact ⟨κ, ⟨E, hE, m, hm, s, w, labels, units, inside⟩, ek,
    fun x y x0 xb y0 yb => by
      change ent (cM hE hm) (s + x) (m - (s + y)) = emptyCellSq i x y
      rw [ker x y x0 xb y0 yb, emptyCellSq, ek],
    ⟨fun j jb => (units.left j jb).trans (by
        simpa only [uS, PowerSeries.coeff_mk] using i.dom.units j (by omega)),
      fun j jb => (units.right j jb).trans (by
        simpa only [uS, PowerSeries.coeff_mk] using i.dom.turned j (by omega))⟩⟩

private theorem empty_cell_strict_eq (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i j : Wide.CellDomain h 0 Φ) {x y : ℕ} (x0 : 0 < x) (xy : x < y) (yb : y < b) :
    emptyCellSq i x y = emptyCellSq j x y := by
  have read (i' : Wide.CellDomain h 0 Φ) :
      emptyCellSq i' x y = domEntry b A h.left (i'.k * b + x) (i'.k * b + y) := by
    obtain ⟨_, _, _, _, _, _, _, ker, _, vis⟩ := empty_cell_window C b2 P i'
    rw [emptyCellSq, ← ker x y x0 (by omega) (by omega) yb]
    exact vis x y x0 xy yb
  rw [read i, read j]
  exact empty_private_eq h.left P xy x0 yb (by have := i.inside; omega)
    (by have := j.inside; omega)

omit [NeZero b] in
private theorem prefix_labels_of_visible {E E' : Diagram} {e : IsConnectedSkew E}
    {e' : IsConnectedSkew E'} {m m' s s' c : ℕ} {hm : span E = m} {hm' : span E' = m'}
    (W : Slab.Window e hm s c) (W' : Slab.Window e' hm' s' c)
    (sm : s + c < m) (sm' : s' + c < m')
    (vis : ∀ x y, 0 < x → x ≤ y → y ≤ c →
      ent (cM e hm) (s + x) (m - (s + y)) = ent (cM e' hm') (s' + x) (m' - (s' + y))) :
    ∀ t, 0 < t → t ≤ c →
      (wordX E (s + t) = 1 ↔ wordX E' (s' + t) = 1) ∧
      (wordY E (s + t) = 1 ↔ wordY E' (s' + t) = 1) := by
  have masks := Placements.masks_of_visible W W' fun i j ij => by
    have hj := j.isLt
    have le := Fin.le_def.1 ij
    change ent (cM e hm) (s + 1 + i.val) (m - (s + 1 + j.val)) =
      ent (cM e' hm') (s' + 1 + i.val) (m' - (s' + 1 + j.val))
    simp only [add_right_comm _ 1, add_assoc]
    exact vis _ _ (by omega) (by omega) (by omega)
  intro t t0 tc
  let i : Fin c := ⟨t - 1, by omega⟩
  have mem {F : Diagram} {hF : IsConnectedSkew F} {L p : ℕ} {hL : span F = L}
      (w : Slab.Window hF hL p c) (fit : p + c < L) :
      (i ∈ Slab.wP w ↔ wordX F (p + t) = 1) ∧ (i ∈ Slab.wS w ↔ wordY F (p + t) = 1) := by
    have pval : (Slab.pos w i).val = p + t := by
      rw [Slab.pos_val]
      change p + 1 + (t - 1) = p + t
      omega
    constructor
    · unfold Slab.wP boundaryX
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, pval, hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨Finset.mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    · unfold Slab.wS boundaryY
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, pval, hL]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, by omega, h⟩⟩
  exact ⟨by rw [← (mem W sm).1, ← (mem W' sm').1, masks.2],
    by rw [← (mem W sm).2, ← (mem W' sm').2, masks.1]⟩

/-- At positive minimum delay, any two actual successors and the input cell have a common
weak prefix through a real separation, long enough for `eq:hole-force`. The cut is just
before the first diagonal change, or the right end of the private cell. -/
theorem empty_successor_prefix [NeZero d] (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (ref i j : Wide.CellDomain h 0 Φ) {n : ℕ} (n0 : 0 < n) (nb : n < b)
    (minimal : ∀ z, 0 < z → z < b →
      emptyCellSq i z z ≠ emptyCellSq ref z z ∨ emptyCellSq j z z ≠ emptyCellSq ref z z →
      ∀ v < n, Function.Periodic (fun t : ZMod b => Φ v (t + v)) (z : ZMod b)) :
    ∃ c, n ≤ c ∧ c < b ∧ ∃ (E : Diagram) (hE : IsConnectedSkew E) (m : ℕ) (hm : span E = m)
      (s : ℕ) (_ : Slab.Window hE hm s c), s + c < m ∧
      ∀ x, 0 < x → x ≤ c →
        ((wordX E (s + x) = 1 ↔ wordX ref.D (ref.k * b - ref.a + x) = 1) ∧
          (wordY E (s + x) = 1 ↔ wordY ref.D (ref.k * b - ref.a + x) = 1)) ∧
        ((wordX E (s + x) = 1 ↔ wordX i.D (i.k * b - i.a + x) = 1) ∧
          (wordY E (s + x) = 1 ↔ wordY i.D (i.k * b - i.a + x) = 1)) ∧
        ((wordX E (s + x) = 1 ↔ wordX j.D (j.k * b - j.a + x) = 1) ∧
          (wordY E (s + x) = 1 ↔ wordY j.D (j.k * b - j.a + x) = 1)) := by
  classical
  obtain ⟨κ₀, W₀, e₀, sq₀, u₀⟩ := empty_cell_model C b2 P ref
  obtain ⟨κ₁, W₁, e₁, sq₁, u₁⟩ := empty_cell_model C b2 P i
  obtain ⟨κ₂, W₂, e₂, sq₂, u₂⟩ := empty_cell_model C b2 P j
  have S₁ : ∀ x y, 0 < x → x < y → y < b → W₁.sq x y = W₀.sq x y :=
    fun x y x0 xy yb => (sq₁ x y x0 (by omega) (by omega) yb).trans
      ((empty_cell_strict_eq C b2 P i ref x0 xy yb).trans
        (sq₀ x y x0 (by omega) (by omega) yb).symm)
  have S₂ : ∀ x y, 0 < x → x < y → y < b → W₂.sq x y = W₀.sq x y :=
    fun x y x0 xy yb => (sq₂ x y x0 (by omega) (by omega) yb).trans
      ((empty_cell_strict_eq C b2 P j ref x0 xy yb).trans
        (sq₀ x y x0 (by omega) (by omega) yb).symm)
  let Change := fun x : ℕ => 0 < x ∧ x < b ∧ (W₁.sq x x ≠ W₀.sq x x ∨ W₂.sq x x ≠ W₀.sq x x)
  have cut : ∃ c, n ≤ c ∧ c < b ∧
      (∀ x, 0 < x → x ≤ c → W₁.sq x x = W₀.sq x x ∧ W₂.sq x x = W₀.sq x x) ∧
      Slab.Sep W₀.hE W₀.hL (W₀.s + c) ∧ Slab.Sep W₁.hE W₁.hL (W₁.s + c) ∧
        Slab.Sep W₂.hE W₂.hL (W₂.s + c) := by
    by_cases ex : ∃ x, Change x
    swap
    · refine ⟨b - 1, by omega, by omega, fun x x0 xc => ?_, W₀.w.right, W₁.w.right, W₂.w.right⟩
      by_contra ne
      exact ex ⟨x, x0, by omega, not_and_or.1 ne⟩
    obtain ⟨z0, zb, ne⟩ := Nat.find_spec ex
    let z := Nat.find ex
    have zd : emptyCellSq i z z ≠ emptyCellSq ref z z ∨
        emptyCellSq j z z ≠ emptyCellSq ref z z := by
      rwa [← sq₁ z z z0 zb z0 zb, ← sq₂ z z z0 zb z0 zb, ← sq₀ z z z0 zb z0 zb]
    have zval : (z : ZMod b).val = z := ZMod.val_natCast_of_lt zb
    have nz : (z : ZMod b) ≠ 0 := fun e => by rw [e, ZMod.val_zero] at zval; omega
    have zn := (Wide.lists_grow C).1 n n0 nb _ nz (minimal z z0 zb zd)
    have before (x : ℕ) (x0 : 0 < x) (xz : x ≤ z - 1) :
        W₁.sq x x = W₀.sq x x ∧ W₂.sq x x = W₀.sq x x := by
      by_contra ne'
      exact Nat.find_min ex (show x < z by omega) ⟨x0, by omega, not_and_or.1 ne'⟩
    have common₁ : Slab.CommonUnits W₁.hE W₀.hE (b - 1) :=
      ⟨fun t ht => (u₁.left t ht).trans (u₀.left t ht).symm,
        fun t ht => (u₁.right t ht).trans (u₀.right t ht).symm⟩
    have common₂ : Slab.CommonUnits W₂.hE W₀.hE (b - 1) :=
      ⟨fun t ht => (u₂.left t ht).trans (u₀.left t ht).symm,
        fun t ht => (u₂.right t ht).trans (u₀.right t ht).symm⟩
    rcases ne with ne₁ | ne₂
    · refine ⟨z - 1, by omega, by omega, before, ?_, ?_, ?_⟩
      · exact (Wide.sep_of_strict_change W₀ W₁ W₀ z0 zb ne₁
          (fun x y x0 xy yb => (S₁ x y x0 xy yb).symm) S₁ common₁).2
      · exact (Wide.sep_of_strict_change W₁ W₁ W₀ z0 zb ne₁ (fun _ _ _ _ _ => rfl) S₁ common₁).2
      · exact (Wide.sep_of_strict_change W₂ W₁ W₀ z0 zb ne₁
          (fun x y x0 xy yb => (S₂ x y x0 xy yb).trans (S₁ x y x0 xy yb).symm) S₁ common₁).2
    · refine ⟨z - 1, by omega, by omega, before, ?_, ?_, ?_⟩
      · exact (Wide.sep_of_strict_change W₀ W₂ W₀ z0 zb ne₂
          (fun x y x0 xy yb => (S₂ x y x0 xy yb).symm) S₂ common₂).2
      · exact (Wide.sep_of_strict_change W₁ W₂ W₀ z0 zb ne₂
          (fun x y x0 xy yb => (S₁ x y x0 xy yb).trans (S₂ x y x0 xy yb).symm) S₂ common₂).2
      · exact (Wide.sep_of_strict_change W₂ W₂ W₀ z0 zb ne₂ (fun _ _ _ _ _ => rfl) S₂ common₂).2
  obtain ⟨c, nc, cb, diag, r₀, r₁, r₂⟩ := cut
  have c0 : 0 < c := by omega
  have f₀ := (W₀.words c c0 cb).1
  have f₁ := (W₁.words c c0 cb).1
  have f₂ := (W₂.words c c0 cb).1
  let w₀ : Slab.Window W₀.hE W₀.hL W₀.s c := ⟨f₀.le, W₀.w.left, r₀⟩
  let w₁ : Slab.Window W₁.hE W₁.hL W₁.s c := ⟨f₁.le, W₁.w.left, r₁⟩
  let w₂ : Slab.Window W₂.hE W₂.hL W₂.s c := ⟨f₂.le, W₂.w.left, r₂⟩
  have m₁ := prefix_labels_of_visible w₀ w₁ f₀ f₁ fun x y x0 xy yc => by
    change W₀.sq x y = W₁.sq x y
    rcases xy.lt_or_eq with lt | rfl
    · exact (S₁ x y x0 lt (by omega)).symm
    · exact (diag x x0 yc).1.symm
  have m₂ := prefix_labels_of_visible w₀ w₂ f₀ f₂ fun x y x0 xy yc => by
    change W₀.sq x y = W₂.sq x y
    rcases xy.lt_or_eq with lt | rfl
    · exact (S₂ x y x0 lt (by omega)).symm
    · exact (diag x x0 yc).2.symm
  refine ⟨c, nc, cb, W₀.E, W₀.hE, W₀.L, W₀.hL, W₀.s, w₀, f₀, fun x x0 xc => ?_⟩
  obtain ⟨_, X₀, Y₀⟩ := W₀.words x x0 (by omega)
  obtain ⟨_, X₁, Y₁⟩ := W₁.words x x0 (by omega)
  obtain ⟨_, X₂, Y₂⟩ := W₂.words x x0 (by omega)
  obtain ⟨p₁, q₁⟩ := m₁ x x0 xc
  obtain ⟨p₂, q₂⟩ := m₂ x x0 xc
  rw [e₀] at X₀ Y₀
  rw [e₁] at X₁ Y₁
  rw [e₂] at X₂ Y₂
  rw [← X₁, ← Y₁, ← X₂, ← Y₂]
  exact ⟨⟨by rw [X₀], by rw [Y₀]⟩, ⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩

/-- At a changed phase the cells on both sides of a grid are split, on either side
of that phase, in their genuine smallest-domain windows. -/
theorem empty_cell_split (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (i j dest : Wide.CellDomain h 0 Φ) {r x y : ℕ}
    (x0 : 0 < x) (xr : x < r) (ry : r < y) (yb : y < b)
    (ne : emptyCellSq i r r ≠ emptyCellSq j r r) : emptyCellSq dest x y = 0 := by
  obtain ⟨_, W₁, _, k₁, u₁⟩ := empty_cell_model C b2 P i
  obtain ⟨_, W₂, _, k₂, u₂⟩ := empty_cell_model C b2 P j
  obtain ⟨_, W, _, k, _⟩ := empty_cell_model C b2 P dest
  have eq₁ (p q : ℕ) (p0 : 0 < p) (pq : p < q) (qb : q < b) : W.sq p q = W₁.sq p q := by
    rw [k p q p0 (by omega) (by omega) qb, k₁ p q p0 (by omega) (by omega) qb]
    exact empty_cell_strict_eq C b2 P dest i p0 pq qb
  have eq₂ (p q : ℕ) (p0 : 0 < p) (pq : p < q) (qb : q < b) : W₁.sq p q = W₂.sq p q := by
    rw [k₁ p q p0 (by omega) (by omega) qb, k₂ p q p0 (by omega) (by omega) qb]
    exact empty_cell_strict_eq C b2 P i j p0 pq qb
  have change : W₁.sq r r ≠ W₂.sq r r := by
    rwa [k₁ r r (by omega) (by omega) (by omega) (by omega),
      k₂ r r (by omega) (by omega) (by omega) (by omega)]
  have sp := (Wide.sep_of_strict_change W W₁ W₂ (by omega) (by omega) change eq₁ eq₂
    ⟨fun t ht => (u₁.left t ht).trans (u₂.left t ht).symm,
      fun t ht => (u₁.right t ht).trans (u₂.right t ht).symm⟩).1
  rw [← k x y x0 (by omega) (by omega) yb, Wide.CellWin.sq]
  have yl := (W.words y (by omega) yb).1
  exact Placements.cM_eq_zero_of_sep W.hE W.hL sp (by omega) (by omega) (by omega) yl.le

/-- The common prefix from the minimum-delay argument solves the actual `eq:hole-force`
column comparison. `ref` carries the initial input of the testing domain, and `i`, `j`
are the smallest domains of the successor cells in the two placements. -/
theorem empty_cross_of_successors [NeZero d] (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    (ref i j : Wide.CellDomain h 0 Φ) {F : Diagram} (hF : IsConnectedSkew F)
    {m : ℕ} (hm : span F = m)
    {p q J n r : ℕ} (n0 : 0 < n) (nb : n < b) (J0 : 0 < J) (Jb : J < b)
    (r0 : 0 < r) (rn : r ≤ n) (pm : p + 2 * b ≤ m) (qm : q + 2 * b ≤ m)
    (minimal : ∀ z, 0 < z → z < b →
      emptyCellSq i z z ≠ emptyCellSq ref z z ∨ emptyCellSq j z z ≠ emptyCellSq ref z z →
      ∀ v < n, Function.Periodic (fun t : ZMod b => Φ v (t + v)) (z : ZMod b))
    (refWord : ∀ x, 0 < x → x < b →
      wordX ref.D (ref.k * b - ref.a + x) = wordX F x ∧
        wordY ref.D (ref.k * b - ref.a + x) = wordY F x)
    (iWord : ∀ x, 0 < x → x < b →
      wordX i.D (i.k * b - i.a + x) = wordX F (p + b + x) ∧
        wordY i.D (i.k * b - i.a + x) = wordY F (p + b + x))
    (jWord : ∀ x, 0 < x → x < b →
      wordX j.D (j.k * b - j.a + x) = wordX F (q + b + x) ∧
        wordY j.D (j.k * b - j.a + x) = wordY F (q + b + x))
    (before : ∀ x : ℤ, 0 < x → x < b →
      WideCross.gridCol hF hm p J x = WideCross.gridCol hF hm q J x)
    (wall₁ : ∀ x : ℤ, x ≤ 0 → WideCross.gridCol hF hm p J x = 0)
    (wall₂ : ∀ x : ℤ, x ≤ 0 → WideCross.gridCol hF hm q J x = 0) :
    WideCross.gridCol hF hm p J ((b + r : ℕ) : ℤ) =
      WideCross.gridCol hF hm q J ((b + r : ℕ) : ℤ) := by
  obtain ⟨c, nc, cb, E, hE, l, hl, s, W, hs, words⟩ :=
    empty_successor_prefix C b2 P ref i j n0 nb minimal
  have ref' x (x0 : 0 < x) (xc : x ≤ c) :
      (wordX E (s + x) = 1 ↔ wordX F x = 1) ∧ (wordY E (s + x) = 1 ↔ wordY F x = 1) := by
    have w := (words x x0 xc).1
    rwa [(refWord x x0 (by omega)).1, (refWord x x0 (by omega)).2] at w
  have fst' x (x0 : 0 < x) (xc : x ≤ c) :
      (wordX E (s + x) = 1 ↔ wordX F (p + b + x) = 1) ∧
      (wordY E (s + x) = 1 ↔ wordY F (p + b + x) = 1) := by
    have w := (words x x0 xc).2.1
    rwa [(iWord x x0 (by omega)).1, (iWord x x0 (by omega)).2] at w
  have snd' x (x0 : 0 < x) (xc : x ≤ c) :
      (wordX E (s + x) = 1 ↔ wordX F (q + b + x) = 1) ∧
      (wordY E (s + x) = 1 ↔ wordY F (q + b + x) = 1) := by
    have w := (words x x0 xc).2.2
    rwa [(jWord x x0 (by omega)).1, (jWord x x0 (by omega)).2] at w
  exact WideCross.column_cross hF hF hm hm W hs (by omega) (by omega) J0 Jb fst' snd'
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x x0 xc hit => (fst' x x0 xc).2.1 ((ref' x x0 xc).2.2 hit))
    (fun x x0 xc hit => (ref' x x0 xc).1.1 ((fst' x x0 xc).1.2 hit))
    before wall₁ wall₂ r0 (rn.trans nc)

/-- The complete zero-delay test on a pair of actual adjacent placements on one board.
The four squares are their smallest-domain squares; compensated idempotence is applied
there, not to the transported diagonal on the board. -/
theorem empty_zero_of_adjacent [NeZero d] (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {Bd : Placements.Board HField} {k k' : ℕ} (i i' j j' : Wide.CellDomain h 0 Φ)
    (Q : Wide.PairFacts b (Wide.cellList Φ) Bd k (emptyCellSq i) (emptyCellSq i'))
    (R : Wide.PairFacts b (Wide.cellList Φ) Bd k' (emptyCellSq j) (emptyCellSq j'))
    {x : ℕ} (x0 : 0 < x) (xb : x < b) (ne : emptyCellSq i x x ≠ emptyCellSq j x x) :
    Function.Periodic (Φ 0) (x : ZMod b) := by
  let π := ZMod.castHom C.dvd (ZMod d)
  let ca := emptyCellSq i x x - emptyCellSq j x x
  have ca_ne : ca ≠ 0 := sub_ne_zero.2 ne
  have init := empty_cells_idempotence C b2 P i j x0 xb
  have lead0 : Φ 0 (x : ZMod b) = 0 := (mul_eq_zero.1 init).resolve_right ca_ne
  have bx : B₀ (π (x : ZMod b)) = 0 := by rwa [C.lead] at lead0
  let Δ : ℕ → HField := fun t =>
    Bd.ent ((k * b + x + t : ℕ) : ℤ) (k * b + x + t : ℕ) -
      Bd.ent ((k' * b + x + t : ℕ) : ℤ) (k' * b + x + t : ℕ)
  have id (t : ℕ) (tb : t < b) (nt : x + t ≠ b) : Φ 0 ((x : ZMod b) + t) * Δ t = 0 := by
    rcases lt_or_gt_of_ne nt with ht | ht
    · dsimp only [Δ]
      rw [← Nat.cast_add, show k * b + x + t = k * b + (x + t) by omega,
        show k' * b + x + t = k' * b + (x + t) by omega,
        Q.sq _ _ (by omega) ht (by omega) ht, R.sq _ _ (by omega) ht (by omega) ht]
      exact empty_cells_idempotence C b2 P i j (by omega) ht
    · let y := x + t - b
      have ey : (x : ZMod b) + t = y := by
        dsimp only [y]
        rw [Nat.cast_sub ht.le, Nat.cast_add, ZMod.natCast_self, sub_zero]
      have y0 : 0 < y := by dsimp [y]; omega
      have yb : y < b := by dsimp [y]; omega
      dsimp only [Δ]
      rw [ey, show k * b + x + t = (k + 1) * b + y by
          rw [Nat.succ_mul]; dsimp [y]; omega,
        show k' * b + x + t = (k' + 1) * b + y by
          rw [Nat.succ_mul]; dsimp [y]; omega,
        Q.sq' _ _ y0 yb y0 yb, R.sq' _ _ y0 yb y0 yb]
      exact empty_cells_idempotence C b2 P i' j' y0 yb
  have row (t : ℕ) (t0 : 0 < t) (tb : t < b) (off : ¬b ∣ x + 0 + t) :
      (Φ 0 ((x : ZMod b) + t) - Φ 0 t) * ca + (Φ 0 x + Φ 0 t) * Δ t = 0 := by
    have value {m : ℕ} {S S' : ℕ → ℕ → HField}
        (W : Wide.PairFacts b (Wide.cellList Φ) Bd m S S') :
        Bd.X (m * b + x + 0 + t) (Bd.l - (m * b + x)) = Wide.cellList Φ t (x : ZMod b) := by
      have fit := W.fit
      have arm := W.arms t tb (m * b + x + 0 + t) (by omega) (by omega) (fun e => (t0.ne' e).elim)
      have e : ((m * b + x + 0 + t : ℕ) : ZMod b) - t = x := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, add_zero,
          add_sub_cancel_right]
      rw [e] at arm
      rw [← arm]
      unfold Placements.Board.arm armF
      rw [W.zero, ite_eq_left (by omega),
        show Bd.l + t - 0 - (m * b + x + 0 + t) = Bd.l - (m * b + x) by omega]
    have der := Q.deriv _ _ _ _ (Bd.l - t) ((value Q).trans (value R).symm)
    have eq := Wide.pair_row Q R (n := 0) x0 (by omega) t0 (by omega) off der
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ p0 pq qb => ⟨empty_cell_strict_eq C b2 P i j p0 pq qb,
        empty_cell_strict_eq C b2 P i' j' p0 pq qb⟩)
      (fun _ _ p0 px xy yb => ⟨empty_cell_split C b2 P i j i' p0 px xy yb ne,
        empty_cell_split C b2 P i j j' p0 px xy yb ne⟩)
    simpa only [Wide.cellList, Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, Nat.sub_zero,
      Nat.add_zero, sub_zero, add_zero, ca, Δ] using eq
  have lift (t : ZMod d) : π (t.val : ZMod b) = t := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have off (t : ZMod d) (ne : π (x : ZMod b) + t ≠ 0) : ¬b ∣ x + 0 + t.val := by
    intro dvd
    have z := (ZMod.natCast_eq_zero_iff _ _).2 (C.dvd.trans dvd)
    apply ne
    rw [← lift t]
    simpa only [π, Nat.cast_add, Nat.cast_zero, add_zero, map_natCast] using z
  have a_zero : π (x : ZMod b) = 0 := by
    refine Placements.zero_delay B₀ (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using C.odd)
      (fun p keep => C.least p fun t => by rw [add_comm]; exact keep t) ca_ne
      (Δ := fun t => Δ t.val) (by rw [bx, mul_zero, zero_mul]) ?_ ?_
    · intro t ht
      by_cases tv : t.val = 0
      · have e := (ZMod.val_eq_zero t).1 tv
        have bz : B₀ 0 = 0 := by simpa only [Nat.cast_zero, neg_zero] using C.blank 0 le_rfl
        simp only [e, add_zero, bx, bz, sub_self, zero_mul]
      have eq := row t.val (Nat.pos_of_ne_zero tv) (lt_of_lt_of_le (ZMod.val_lt t)
        (Nat.le_of_dvd (by omega) C.dvd)) (off t ht)
      rwa [C.lead, C.lead, C.lead, map_add, lift] at eq
    · intro t
      by_cases ht : π (x : ZMod b) + t = 0
      · rw [ht, show B₀ 0 = 0 by simpa only [Nat.cast_zero, neg_zero] using C.blank 0 le_rfl,
          mul_zero, zero_mul]
      have nt : x + t.val ≠ b := fun e => off t ht (by rw [Nat.add_zero, e])
      have eq := id t.val (lt_of_lt_of_le (ZMod.val_lt t) (Nat.le_of_dvd (by omega) C.dvd)) nt
      rw [C.lead, map_add, lift] at eq
      linear_combination 2 * eq
  intro t
  rw [C.lead, C.lead, map_add, a_zero, add_zero]

/-- The positive-delay difference hypotheses for any two actual cells, from the minimum
over differences with the common initial cell. -/
theorem empty_cell_changes (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {n : ℕ} (minimal : ∀ (i : Wide.CellDomain h 0 Φ) r j,
      0 < j → j ≤ r → r < b → Wide.cellChange i r j ≠ 0 →
      n ≤ r - j + min (Placements.delayAt (Wide.cellList Φ) r)
        (Placements.delayAt (Wide.cellList Φ) j))
    (i j : Wide.CellDomain h 0 Φ) :
    Placements.Changes (Wide.cellList Φ) n (fun r s => emptyCellSq i r s - emptyCellSq j r s) := by
  obtain ⟨_, W₁, _, k₁, u₁⟩ := empty_cell_model C b2 P i
  obtain ⟨_, W₂, _, k₂, u₂⟩ := empty_cell_model C b2 P j
  have common : Slab.CommonUnits W₁.hE W₂.hE (b - 1) :=
    ⟨fun m hm => (u₁.left m hm).trans (u₂.left m hm).symm,
      fun m hm => (u₁.right m hm).trans (u₂.right m hm).symm⟩
  have value (p q : Fin (b - 1)) :
      (Slab.wK W₁.w - Slab.wK W₂.w) p q =
        emptyCellSq i (p.val + 1) (q.val + 1) - emptyCellSq j (p.val + 1) (q.val + 1) := by
    have hp := p.isLt
    have hq := q.isLt
    change ent (cM W₁.hE W₁.hL) (W₁.s + 1 + p.val) (W₁.L - (W₁.s + 1 + q.val)) -
      ent (cM W₂.hE W₂.hL) (W₂.s + 1 + p.val) (W₂.L - (W₂.s + 1 + q.val)) = _
    simp only [add_right_comm _ 1, add_assoc]
    change W₁.sq (p.val + 1) (q.val + 1) - W₂.sq (p.val + 1) (q.val + 1) = _
    rw [k₁ _ _ (by omega) (by omega) (by omega) (by omega),
      k₂ _ _ (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨block, one⟩ := Wide.block_of_windows W₁.w W₂.w common
    (fun r s => emptyCellSq i r s - emptyCellSq j r s) value
    (fun p q p0 pq qb => sub_eq_zero.2 (empty_cell_strict_eq C b2 P i j p0 pq qb))
  refine ⟨block, fun m r s _ => one m r s, fun r s s0 sr rb off => ?_⟩
  by_contra! bad
  have same (v : Wide.CellDomain h 0 Φ) : Wide.cellChange v r s = 0 := by
    by_contra nc
    exact (not_le_of_gt bad) (minimal v r s s0 sr rb nc)
  apply off
  have e₁ := same i
  have e₂ := same j
  change emptyCellSq i r s - ent (cM h.left h.span_left) r (N - s) = 0 at e₁
  change emptyCellSq j r s - ent (cM h.left h.span_left) r (N - s) = 0 at e₂
  linear_combination e₁ - e₂

/-- The positive delayed row for two actual adjacent-cell placements. The only cross-grid
input is the lower-column equality of `eq:hole-force`; strict crossings and the split at the
changed phase come from the genuine smallest-domain squares. -/
theorem empty_positive_of_adjacent [NeZero d] (C : Chain 0 d b B₀ Φ) (b2 : 2 ≤ b)
    (P : ∀ T, 1 ≤ T → T ≤ b → Cut.Same (dvd_refl b) N (domC b N A h.left) T)
    {Bd : Placements.Board HField} {k k' : ℕ} (i i' j j' : Wide.CellDomain h 0 Φ)
    (Q : Wide.PairFacts b (Wide.cellList Φ) Bd k (emptyCellSq i) (emptyCellSq i'))
    (R : Wide.PairFacts b (Wide.cellList Φ) Bd k' (emptyCellSq j) (emptyCellSq j'))
    {n x t : ℕ} (n0 : 0 < n) (nb : n < b)
    (minimal : ∀ (i : Wide.CellDomain h 0 Φ) r j,
      0 < j → j ≤ r → r < b → Wide.cellChange i r j ≠ 0 →
      n ≤ r - j + min (Placements.delayAt (Wide.cellList Φ) r)
        (Placements.delayAt (Wide.cellList Φ) j))
    (cross : ∀ I J, 0 < J → J < b → b < I → I < 2 * b → I - J ≤ n →
      Bd.ent ((k * b + I : ℕ) : ℤ) (k * b + J : ℕ) =
        Bd.ent ((k' * b + I : ℕ) : ℤ) (k' * b + J : ℕ))
    (x0 : 0 < x) (xb : x + n < b) (t0 : 0 < t) (tb : t + n < b)
    (ne : emptyCellSq i x x ≠ emptyCellSq j x x)
    (xP : ∀ v < n, Function.Periodic (Wide.cellList Φ v) (x : ZMod b))
    (toff : ¬∀ v < n, Function.Periodic (Wide.cellList Φ v) ((t : ZMod b) + n)) :
    (emptyCellSq i x x - emptyCellSq j x x) *
      (Wide.cellList Φ n (t + x) - Wide.cellList Φ n t)
      + ∑ v ∈ Finset.range n, (emptyCellSq i (x + n - v) x - emptyCellSq j (x + n - v) x) *
        (Wide.cellList Φ v (t + (n - v : ℕ)) - Wide.cellList Φ v t) = 0 := by
  let D : Wide.CellDomain h 0 Φ × Wide.CellDomain h 0 Φ → ℕ → ℕ → HField :=
    fun p r s => emptyCellSq p.1 r s - emptyCellSq p.2 r s
  exact Wide.pair_delayed Q R D nb ((Wide.lists_grow C).1 n n0 nb)
    (fun p => empty_cell_changes C b2 P minimal p.1 p.2) (i, j) (i', j') (j', j')
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => by dsimp [D]; rw [sub_self, sub_zero])
    cross x0 xb t0 tb xP
    (fun p q p0 pq qb => ⟨empty_cell_strict_eq C b2 P i j p0 pq qb,
      empty_cell_strict_eq C b2 P i' j' p0 pq qb⟩)
    (fun p q p0 px xq qb => ⟨empty_cell_split C b2 P i j i' p0 px xq qb ne,
      empty_cell_split C b2 P i j j' p0 px xq qb ne⟩) toff

end SkewExistenceAyb.CellComp
