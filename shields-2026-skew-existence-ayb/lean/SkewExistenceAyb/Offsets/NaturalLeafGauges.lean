/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LeafCalibration

/-!
# The high mixed comparisons on a leaf

In the short-item natural-head case of `lem:two-offsets`, the high comparisons at the final
step see both borders of each leaf. The extreme aligns the leaf, and the mixed entries away
from the extreme give the two gauge coefficients below `b`.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab
  SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G E : Diagram} {N b c H d Q a : ℕ} [NeZero b] [NeZero d]
variable {Fu : ℕ → ZMod b → HField}

/-- In a short-item natural-head word, the final high comparison aligns width-`(b+c)` leaves
and gives both border gauges through order `b-1`. No low leaf closing is read. -/
theorem natural_leaf_gauges_below_step (h : Coequal F G N) (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (I : ItemOf F a (b + c) E) :
    b ∣ a ∧ (∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0) ∧
      ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have fit := h.span_left ▸ I.lt_span
  have n0 : entryAt h.left h.span_left (b + c) a ≠ 0 := by
    rw [entryAt_eq h.left h.span_left (by omega)]
    exact I.extreme_ne_zero h.left h.span_left
  have a0 : (a : ZMod b) = 0 := by
    by_contra e
    exact n0 ((natural_vanishing h S head head' bQ dvd room short growth
      (T := b + c) (z := a) (by omega) (by omega) (Or.inl e)).1)
  have Q0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have Qb : ((Q - b : ℕ) : ZMod b) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
  have large := large_of_shortItems h.left h.span_left short
  have reloc := pairReloc_of_heads h.left h.span_left head head' bQ dvd cb room
  have high := natural_compared_growth h S head head' bQ dvd room large growth dvd_rfl
  let C := entryAt h.left h.span_left
  have border_pair : ∀ t, 0 < t → t < b →
      C (b + c - t) (a + t) = 0 ∧ C (b + c - t) a = 0 := by
    intro t t0 tb
    let T := b + c - t
    have Tc : c < T := by dsimp [T]; omega
    have nz : (t : ZMod b) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt t0 tb
      ((ZMod.natCast_eq_zero_iff _ _).1 e)
    have zclose : C T (Q - b + t) = 0 := by
      rw [show C T (Q - b + t) = _ from entryAt_eq h.left h.span_left (by dsimp [T]; omega),
        show Q - b + t + T = Q + c by dsimp [T]; omega]
      exact cM_eq_zero_of_cut h.left h.span_left ⟨by rw [h.span_left]; omega, head.cut_before⟩
        (by omega) (by omega) (by omega)
    have zopen : C T Q = 0 := by
      rw [show C T Q = _ from entryAt_eq h.left h.span_left (by dsimp [T]; omega)]
      exact cM_eq_zero_of_cut h.left h.span_left ⟨by rw [h.span_left]; omega, head.cut_after⟩
        (by omega) (by omega) (by dsimp [T]; omega)
    have col := compared_any (dvd_refl b) reloc large Tc (OffGrid c T) (high T Tc).1
      (z := a + t) (z' := Q - b + t) (by omega) (by omega)
      (by rw [Nat.cast_add, Nat.cast_add, a0, Qb])
      (Or.inl (by rw [Nat.cast_add, a0, zero_add]; exact nz))
    have row := compared_any (dvd_refl b) reloc large Tc (OffGrid c T) (high T Tc).1
      (z := a) (z' := Q) (by omega) (by omega) (a0.trans Q0.symm) (Or.inr fun e => by
        dsimp [T] at e
        rw [a0, zero_add, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add] at e
        exact nz (by linear_combination -e))
    exact ⟨col.trans zclose, row.trans zopen⟩
  have nz := inv_ne_zero (chi_ne_zero I.connected)
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).1 a0, ?_, ?_⟩
  · intro t t0 tb
    have e := (border_pair t t0 tb).1
    rw [show C (b + c - t) (a + t) = _ from entryAt_eq h.left h.span_left (by omega),
      show a + t + (b + c - t) = a + (b + c) by omega,
      I.closing_col h.left h.span_left (by omega), neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  · intro t t0 tb
    have e := (border_pair t t0 tb).2
    rw [show C (b + c - t) a = _ from entryAt_eq h.left h.span_left (by omega),
      show a + (b + c - t) = a + (b + c) - t by omega,
      I.opening_row h.left h.span_left (by omega), neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz

/-- The same high comparison identifies the ambient and intrinsic leaf slab entries.
The low gauges alone need the reciprocal-border calculation, whereas the high comparison
makes every nonconstant offset on this slab vanish. -/
theorem natural_leaf_intrinsic_kernel (h : Coequal F G N) (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (I : ItemOf F a (b + c) E) {x j : ℕ} (cx : c < x) (xj : x ≤ j) (jb : j < b) :
    ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
      ent (cM I.connected I.span_eq) x (b + c - j) := by
  obtain ⟨-, nu, mu⟩ := natural_leaf_gauges_below_step h S head head' bQ dvd room short growth I
  let y := b + c - j
  have y0 : 0 < y := by dsimp [y]; omega
  have yb : y < b := by dsimp [y]; omega
  rw [show a + j = a + (b + c) - y by dsimp [y]; omega,
    I.local_block h.left h.span_left (by omega) (by omega)]
  rw [sum_eq_single_of_mem x (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [sum_eq_single_of_mem y (mem_range.mpr (Nat.lt_succ_self _))]
    · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I h.left).1,
        (constantCoeff_nu I h.left).2, one_mul, one_mul, ite_eq_right, sub_zero]
      exact fun e => (Nat.ne_of_gt y0) e.2
    · intro q hq qy
      have hqp := mem_range.mp hq
      rw [mu _ (by omega) (by omega), mul_zero, zero_mul]
  · intro p hp px
    have hp' := mem_range.mp hp
    exact sum_eq_zero fun q _ => by rw [nu _ (by omega) (by omega), zero_mul, zero_mul]

/-- The first slab has its two actual cuts at any stable step: it cannot be straddled by an
aligned proper leaf, whose opening is a positive multiple of `b`. -/
theorem natural_initial_slab_cuts (h : Coequal F G N) (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b) :
    IsCut F c ∧ IsCut F (b - 1) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have cb : c < b := by omega
  have before : ∀ k ≤ b - 1, ∀ a, a + (b + c) < N → a ≤ k →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
    intro k kb a fit ak pos
    obtain ⟨E, I⟩ := exists_itemOf h.left pos (by rw [h.span_left]; exact fit)
    rw [Nat.add_sub_cancel_left] at I
    have ad := (natural_leaf_gauges_below_step h S head head' bQ dvd room short growth I).1
    have ba := Nat.le_of_dvd pos.one_le ad
    omega
  obtain ⟨cut, last⟩ := natural_free_slab_cuts h S head head' bQ dvd room short growth
    (s := c) rfl (by omega) (fun k side a fit ak _ =>
      before k (by rcases side with rfl | rfl <;> omega) a fit ak)
  rw [show c + (b - c - 1) = b - 1 by omega] at last
  exact ⟨cut, last⟩

/-- The fully measured gauges place the intrinsic leaf slab in the same units as the initial
slab. Its inclusive upper triangle can differ from the initial one only at the retained
corners on `d`, even when `d<b`. -/
theorem natural_leaf_slab_corners (h : Coequal F G N) (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (I : ItemOf F a (b + c) E) :
    ∃ (w : Window h.left h.span_left c (b - c - 1))
      (w' : Window I.connected I.span_eq c (b - c - 1)),
      CommonUnits h.left I.connected (b - c - 1) ∧ CornersOnly w w' c d (c + 1) := by
  have fit := h.span_left ▸ I.lt_span
  have step := S.step
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have cb : c < b := by omega
  obtain ⟨cut₀, initial⟩ := natural_initial_slab_cuts h S head head' bQ dvd room short growth
  obtain ⟨ad, nu, mu⟩ :=
    natural_leaf_gauges_below_step h S head head' bQ dvd room short growth I
  have shared := commonUnits_item (g := b) (n := b) I h.left nu mu le_rfl
  obtain ⟨L, Lb, -, -, word₀⟩ := exists_common_prefix (g := b) h.left I.connected
    h.span_left I.span_eq (by omega) (by omega) (fun i hi => (shared.left i hi).symm)
  have equal_height : ∀ i < b, heightB E i = heightB F i := by
    intro i ib
    unfold heightB wordHeight
    exact sum_congr rfl fun j hj => by
      have e := word₀ j (by have := mem_range.mp hj; omega)
      rw [e.1, e.2]
  have cutE₀ : IsCut E c := ⟨by rw [I.span_eq]; omega,
    (equal_height c cb).trans head.initial_cut⟩
  have cutE₁ : IsCut E (b - 1) :=
    ⟨by rw [I.span_eq]; omega, (equal_height (b - 1) (by omega)).trans initial.2⟩
  let n := b - c - 1
  have endn : c + n = b - 1 := by dsimp [n]; omega
  let w : Window h.left h.span_left c n :=
    ⟨by dsimp [n]; omega, sep_of_isCut h.left h.span_left cut₀,
      endn.symm ▸ sep_of_isCut h.left h.span_left initial⟩
  let w' : Window I.connected I.span_eq c n :=
    ⟨by omega, sep_of_isCut I.connected I.span_eq cutE₀,
      endn.symm ▸ sep_of_isCut I.connected I.span_eq cutE₁⟩
  refine ⟨w, w', commonUnits_item I h.left nu mu (by omega), ?_⟩
  intro i j ij nv
  let x := c + 1 + i.val
  let y := c + 1 + j.val
  have xy : x ≤ y := by exact Nat.add_le_add_left ij (c + 1)
  have ix := i.isLt
  have jy := j.isLt
  have xb : x < b := by dsimp [x, n] at *; omega
  have yb : y < b := by dsimp [y, n] at *; omega
  have cx : c < x := by dsimp [x]; omega
  have cy : c < y := by dsimp [y]; omega
  have a0 := (ZMod.natCast_eq_zero_iff _ _).2 ad
  have ad0 := (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans ad)
  have same : ((a + x : ℕ) : ZMod b) = x := by rw [Nat.cast_add, a0, zero_add]
  have xo : (x : ZMod b) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (by omega) xb
    ((ZMod.natCast_eq_zero_iff _ _).1 e)
  have yc : (y : ZMod b) ≠ c := by
    intro e
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt yb, ZMod.val_natCast_of_lt cb] at v
    omega
  let T := y - x
  have eqy : x + T = y := by dsimp [T]; omega
  have cmp : entryAt h.left h.span_left T (a + x) ≠ entryAt h.left h.span_left T x := by
    intro e
    apply nv
    rw [Matrix.sub_apply, sub_eq_zero]
    change ent (cM h.left h.span_left) x (N - y) =
      ent (cM I.connected I.span_eq) x (b + c - y)
    rw [← natural_leaf_intrinsic_kernel h S head head' bQ dvd room short growth I cx xy yb]
    rw [entryAt_eq h.left h.span_left (by dsimp [T]; omega),
      entryAt_eq h.left h.span_left (by dsimp [T]; omega),
      show a + x + T = a + y by rw [Nat.add_assoc, eqy], eqy] at e
    exact e.symm
  have T0 : 0 < T := by
    by_contra! hT
    have wx := natural_diagonal_private_phases h S head head' bQ dvd room short growth
      (y := a + x) (y' := x) (by omega) (by omega) same (by rwa [same]) (by
        rw [same, show x = y by dsimp [T] at hT; omega]
        exact yc)
    exact cmp (by rwa [show T = 0 by omega])
  have off : ¬ OffGrid c T ((a + x : ℕ) : ZMod d) := by
    intro off
    apply cmp
    have close : ((a + x : ℕ) : ZMod b) + T ≠ c := by rwa [same, ← Nat.cast_add, eqy]
    exact natural_retained_private_any h S head head' bQ dvd room short growth T0
      (by omega) (by omega) same (by rwa [same]) (fun _ => ⟨off, fun e => (close e).elim,
        fun e => (close (by rwa [same])).elim⟩)
  obtain ⟨x0, endc⟩ := not_or.mp off
  have Tc : T ≤ c := by
    by_contra! big
    exact cmp (natural_retained_private_any h S head head' bQ dvd room short growth T0
      (by omega) (by omega) same (by rwa [same]) (fun e => (not_le_of_gt big e).elim))
  have xzero : (x : ZMod d) = 0 := by simpa only [Nat.cast_add, ad0, zero_add] using not_not.mp x0
  have td := not_not.mp endc
  rw [not_not.mp x0, zero_add] at td
  have td' := congrArg ZMod.val td
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at td'
  exact ⟨by dsimp [T, x, y] at td'; omega, (ZMod.natCast_eq_zero_iff _ _).1 xzero⟩

end SkewExistenceAyb.Offsets
