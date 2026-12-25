/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.SuccessorDomain

/-!
# The mixed high closing step in a child domain

At a nonterminal free closing, all physical directions give a truncated law.
The terms of the omitted grade use their actual coefficients. At a private row its second
interval already vanishes by the higher comparison. Averaging the first terms on a moving
class gives the free-closing comparison of `prop:upper-chain`.
-/

namespace SkewExistenceAyb.Tests

open Finset SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewExistenceAyb.EquationsLate SkewExistenceAyb.CutDomains
  SkewExistenceAyb.Boxes SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N l b c d o : ℕ} {h : Coequal F G N}
  {k : Coequal D D' l} {Φ : ℕ → ZMod b → HField} {B : ZMod d → HField}

private theorem domain_arm_measured (S : AlignedSub h b c Φ k o) {u i : ℕ}
    (ub : u < b) (ui : u ≤ i) (il : i ≤ l) (hx : ¬ Excluded l b c u i) :
    (k.board 0 S.reach).arm u i = Φ u i := by
  rw [arm_eq_ent ui il, show l - (i - u) = l + u - i by omega]
  exact S.lists u ub i ui il hx

private theorem cv_nonpositive {x y : ℤ} (hx : x ≤ 0) : cv k b c x y = 0 := by
  rcases hx.lt_or_eq with hn | rfl
  · exact cv_neg hn
  by_cases ok : 0 < y ∧ y ≤ l
  swap
  · unfold cv
    exact ite_eq_right (fun m => ok ⟨m.2.1, m.2.2⟩)
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, y = q := ⟨y.toNat, by omega⟩
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cv_nat (by omega) (by omega),
    domEntry_root k.left k.span_left]
  · exact ent_cM_row_zero _ _ _
  · intro a w W
    have := W.2.2.2.1
    have := W.1.one_le
    omega

private theorem cv_long_zero {x y : ℤ} (long : (b + c : ℕ) < y - x) : cv k b c x y = 0 := by
  unfold cv
  split_ifs with fit
  · exact domEntry_large k.left (by rw [k.span_left]; omega) (by omega)
  · rfl

private theorem board_cv_by_exclusion (reach : ∀ i j, i + j + 0 < l →
    SkewExistenceAyb.ent k.xM i j = 0) {x y : ℤ} (xy : x < y)
    (none : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) →
      a + w < l → b + c < w → (a : ℤ) ≤ x → y ≤ (a + w : ℕ) → False) :
    (k.board 0 reach).ent x y = cv k b c x y := by
  by_cases neg : x < 0
  · rw [board_ent_outside (Or.inl neg), cv_neg neg]
  by_cases past : (l : ℤ) < y
  · rw [board_ent_outside (Or.inr past), cv_past past]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, x = p := ⟨x.toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, y = q := ⟨y.toNat, by omega⟩
  rw [board_ent_eq k reach rfl rfl (by omega), cv_nat (by omega) (by omega)]
  refine (domEntry_root k.left k.span_left fun a w W => ?_).symm
  exact none a w W.1 (k.span_left ▸ W.2.1) W.2.2.1
    (by have := W.2.2.2.1; omega) (by have := W.2.2.2.2; omega)

private theorem free_high_arms_eq (S : AlignedSub h b c Φ k o) (aW : AlignedWide k b c)
    (c0 : 0 < c) (cb : c < b) {J T t : ℕ} (hi : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (phase : (J : ZMod b) = c) (jc : c ≤ J) (free : Free D l b c J)
    {C : ℕ} (choice : C = J ∨ C = c) (fit : T ≤ C + t) (u : ℕ) :
    let Bd := k.board 0 S.reach
    Bd.arms ((C : ℤ) - T) T t (C + t - T) C u = closeTermE k b c Bd T t C u := by
  dsimp only
  let Bd := k.board 0 S.reach
  have cast : ((C + t - T : ℕ) : ℤ) = (C : ℤ) - T + t := by omega
  have nat : ((C : ℤ) - T + t).toNat = C + t - T := by omega
  have first : Bd.ent ((C : ℤ) - T - u) C = cv k b c ((C : ℤ) - T - u) C := by
    rcases choice with rfl | rfl
    · exact board_eq_cv_at_free k S.reach free (by omega) le_rfl
    · rw [board_ent_outside (Or.inl (by omega)), cv_neg (by omega)]
  have second : Bd.ent ((C : ℤ) - T + t) ((C : ℤ) + t + u)
      = cv k b c ((C : ℤ) - T + t) ((C : ℤ) + t + u) := by
    refine board_cv_by_exclusion S.reach (by omega) ?_
    intro a w item aw wide ax qy
    rcases choice with atJ | atc
    · subst C
      have juli := (ZMod.natCast_eq_zero_iff _ b).1 (show ((J - c : ℕ) : ZMod b) = 0 by
        rw [Nat.cast_sub jc, phase, sub_self])
      obtain ⟨P, it⟩ := exists_itemWord k.left item (by rw [k.span_left]; exact aw)
      have ad := (aW a w P it item wide).1
      have aj : a ≤ J - c := by
        by_contra bad
        have := Nat.le_of_dvd (show 0 < a - (J - c) by omega) (Nat.dvd_sub ad juli)
        omega
      exact free a w item aw wide.le ⟨by omega, by omega⟩
    · subst C
      exact (not_le_of_gt wide) (item_width_near_opening aW item aw (by omega))
  have third : Bd.ent ((t : ℤ) - T - u) t = cv k b c ((t : ℤ) - T - u) t := by
    refine board_cv_by_exclusion S.reach (by omega) ?_
    intro a w item aw wide ax _
    exact (not_le_of_gt wide) (item_width_near_opening aW item aw (by omega))
  have fourth : Bd.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u)
      = cv k b c ((l : ℤ) - t) ((l : ℤ) - t + T + u) := by
    refine board_cv_by_exclusion S.reach (by omega) ?_
    intro a w item aw wide _ qy
    exact (not_le_of_gt wide) (item_width_near_closing aW S.span item aw (by omega))
  change Bd.arms _ _ _ _ _ _ = closeTermE _ _ _ Bd _ _ _ _
  simp only [Board.arms, closeTermE, show Bd.l = l from rfl, show Bd.e = 0 from rfl,
    Nat.cast_zero, sub_zero, cast, nat, first, second, third, fourth]

/-- The high free-column subtraction in every direction. At an invalid (negative) reference,
the reference terms are zero and the physical differentiated value on the tested row is zero.
The law is truncated only after identifying each moving arm with its smallest-domain entry. -/
theorem free_high_closing_cv (S : AlignedSub h b c Φ k o) (aW : AlignedWide k b c)
    (c0 : 0 < c) (cb : c < b) {J T t : ℕ} (hi : c < T) (Tb : T < b)
    (t0 : 0 < t) (tb : t ≤ b) (bJ : b + c ≤ J) (room : J + b ≤ l)
    (phase : (J : ZMod b) = c) (free : Free D l b c J) :
    let Bd := k.board 0 S.reach
    ∑ u ∈ range (b + c - T + 1),
      (closeTermE k b c Bd T t J u - closeTermE k b c Bd T t c u) = 0 := by
  let Bd := k.board 0 S.reach
  have jc : c ≤ J := by omega
  have full : ∑ u ∈ range (l + 1),
      (closeTermE k b c Bd T t J u - closeTermE k b c Bd T t c u) = 0 := by
    by_cases fit : T ≤ c + t
    · have cmp := high_closing_difference S c0 cb hi t0 tb fit jc room phase
      refine (sum_congr rfl fun u _ => ?_).trans cmp
      rw [free_high_arms_eq S aW c0 cb hi t0 tb phase jc free (Or.inl rfl) (by omega) u,
        free_high_arms_eq S aW c0 cb hi t0 tb phase jc free (Or.inr rfl) fit u]
    · have der : Bd.deriv (J + t - T) (l - J) (l - t) = 0 := by
        apply k.board_deriv_zero S.reach
        apply S.reach
        omega
      have row := Bd.ordered_arms (x := (J : ℤ) - T) (U := l + 1)
        (T := T) (t := t) (I := J + t - T) (J := J)
        (by change _ = _ - 0; omega) (by omega) (by change J+t-T≤l; omega)
        (by change J ≤ l; omega) t0 (by change t ≤ l; omega) (by change 0 + l < l + 1; omega)
      have quad : quadPart Bd.X (J+t-T) (l-J) (l-t) = 0 :=
        Bd.quadPart_eq_zero (by change J+t-T+(l-J)+(l-t)+2*0<2*l; omega)
      change Bd.deriv (J+t-T) (l-J) (l-t) = _ + quadPart Bd.X (J+t-T) (l-J) (l-t) at row
      rw [der, quad, add_zero] at row
      refine (sum_congr rfl fun u _ => ?_).trans row.symm
      rw [← free_high_arms_eq S aW c0 cb hi t0 tb phase jc free (Or.inl rfl) (by omega) u]
      have f₁ : cv k b c ((c : ℤ) - T - u) c = 0 := cv_neg (by omega)
      have f₂ : cv k b c ((c : ℤ) - T + t) ((c : ℤ) + t + u) = 0 := cv_neg (by omega)
      have f₃ : cv k b c ((t : ℤ) - T - u) t = 0 := cv_neg (by omega)
      have f₄ : cv k b c ((l : ℤ) - t) ((l : ℤ) - t + T + u) = 0 := cv_past (by omega)
      simp only [closeTermE, show Bd.l = l from rfl, f₁, f₂, f₃, f₄, mul_zero, sub_zero, add_zero]
      rfl
  change ∑ u ∈ range (b + c - T + 1),
    (closeTermE k b c Bd T t J u - closeTermE k b c Bd T t c u) = 0
  rw [← full]
  refine sum_subset (range_mono (by omega)) fun u _ big => ?_
  rw [mem_range, not_lt] at big
  have z (C : ℕ) : closeTermE k b c Bd T t C u = 0 := by
    simp only [closeTermE, show Bd.l = l from rfl,
      cv_long_zero (k := k) (b := b) (c := c) (x := (C : ℤ) - T - u) (y := C) (by omega),
      cv_long_zero (k := k) (b := b) (c := c) (x := (C : ℤ) - T + t)
        (y := (C : ℤ) + t + u) (by omega),
      cv_long_zero (k := k) (b := b) (c := c) (x := (t : ℤ) - T - u) (y := t) (by omega),
      cv_long_zero (k := k) (b := b) (c := c) (x := (l : ℤ) - t)
        (y := (l : ℤ) - t + T + u) (by omega),
      mul_zero, sub_zero, add_zero]
  rw [z, z, sub_self]

/-- The translated second interval agrees with the first placement once this reach has passed
the private-start test. If the first start is clipped, move to the real before-cut at `A`;
the shift keeps both endpoints of the moving interval. -/
theorem free_high_second_translate [NeZero b] (k : Coequal D D' l)
    {A J T t u E : ℕ} (Eb : E ∣ b) (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l) (cb : c < b) (hi : c < T) (Tb : T < b)
    (bJ : b + c ≤ J) (room : J + 2 * b ≤ l) (phase : (J : ZMod b) = c)
    (tb : t ≤ b) (capR : T + u ≤ b + c) (priv : ¬ E ∣ J+t-T)
    (higher : ∀ y, 0 < y → y + b + (T + u) < l → ¬ E ∣ y →
      (y : ZMod b) = (J + t - T : ℕ) → domDiff k.left l b c (T + u) y = 0) :
    cv k b c ((J : ℤ)-T+t) ((J : ℤ)+t+u) =
      cv k b c ((c : ℤ)-T+t) ((c : ℤ)+t+u) := by
  let R := T+u
  let I := J+t-T
  have iv : ((J : ℤ)-T+t) = (I : ℕ) := by dsimp [I]; omega
  have jv : ((J : ℤ)+t+u) = (I+R : ℕ) := by dsimp [I, R]; omega
  have I0 : 0 < I := by dsimp [I]; omega
  have il : I+R < l := by dsimp [I,R]; omega
  have move (s : ℕ) (s0 : 0 < s) (sl : s+R < l) (same : (I : ZMod b) = s) :
      domEntry (b+c) D k.left I (I+R) = domEntry (b+c) D k.left s (s+R) := by
    refine child_translate_of_higher k same I0 s0 il sl fun p p0 pl pc =>
      higher p p0 pl (fun dp => ?_) pc
    have e := congrArg (ZMod.castHom Eb (ZMod E)) pc
    rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 dp] at e
    exact priv ((ZMod.natCast_eq_zero_iff _ _).1 e.symm)
  rw [iv, jv, cv_nat (by dsimp [R]; omega) il.le]
  rcases lt_trichotomy (c + t) T with clipped | edge | fits
  · rw [cv_neg (by omega)]
    let s := A+c+t-T
    have s0 : 0 < s := by dsimp [s]; omega
    have sl : s+R < l := by dsimp [s,R]; omega
    have same : (I : ZMod b) = s := by
      dsimp [I,s]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
        Nat.cast_add, phase, (ZMod.natCast_eq_zero_iff _ _).2 Ab, zero_add]
    have zero := cv_cut (h := k) (b := b) (c := c) cut.2
      (show s ≤ A - 1 by dsimp [s]; omega)
      (show A - 1 < s + R by dsimp [s,R]; omega) sl.le
    rw [cv_nat (by dsimp [R]; omega : s < s + R) sl.le] at zero
    exact (move s s0 sl same).trans zero
  · have az : (I : ZMod b) = 0 := by
      dsimp [I]
      rw [Nat.cast_sub (by omega), Nat.cast_add, phase, ← Nat.cast_add, edge, sub_self]
    exact False.elim (priv (Eb.trans ((ZMod.natCast_eq_zero_iff _ _).1 az)))
  · let s := c+t-T
    have e₁ : (c : ℤ)-T+t = (s : ℕ) := by dsimp [s]; omega
    have e₂ : (c : ℤ)+t+u = (s+R : ℕ) := by dsimp [s,R]; omega
    have sl : s+R < l := by dsimp [s,R]; omega
    rw [e₁,e₂,cv_nat (by dsimp [R]; omega) sl.le]
    refine move s (by dsimp [s]; omega) sl ?_
    dsimp [I,s]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, phase]

private theorem cv_terminal_right {x : ℤ} : cv k b c x l = 0 := by
  by_cases h : 0 ≤ x ∧ x < l
  swap
  · unfold cv
    exact ite_eq_right (fun z => h ⟨z.1, z.2.1⟩)
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, x = p := ⟨x.toNat, by omega⟩
  rw [cv_nat (by omega) le_rfl, domEntry_root k.left k.span_left]
  · rw [Nat.sub_self]
    exact ent_cM_col_zero _ _ _
  · intro a w W
    have := W.2.2.2.2
    have := k.span_left ▸ W.2.1
    omega

private theorem cv_high_private_zero [NeZero b] (k : Coequal D D' l)
    {E A R : ℕ} (Eb : E ∣ b) (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l) (big : b ≤ R) (cap : R ≤ b + c)
    {s : ℤ} (priv : ∀ p : ℕ, s = p → ¬ E ∣ p)
    (higher : ∀ y, 0 < y → y + b + R < l → ¬ E ∣ y → domDiff k.left l b c R y = 0) :
    cv k b c s (s + R) = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  by_cases nonpos : s ≤ 0
  · exact cv_nonpositive nonpos
  rcases lt_trichotomy (s + R) (l : ℤ) with fit | eq | past
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, s = p := ⟨s.toNat, by omega⟩
    rw [hp, ← Nat.cast_add, cv_nat (by omega) (by omega)]
    exact high_private_zero_of_child_cut k Eb cut Ab bA margin big cap (by omega) (by omega)
      (priv p hp) higher
  · rw [eq]
    exact cv_terminal_right
  · exact cv_past past

/-- The first moving interval at a high free closing has its first-slab representative
clipped. At a private start the entire interval instead copies across the real before-cut.
This works for every higher reach in `(c,b+c]`, not just the joint grade. -/
theorem free_high_first_zero [NeZero b] (k : Coequal D D' l)
    {A J R E : ℕ} (Eb : E ∣ b) (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l) (hi : c < R) (cap : R ≤ b + c) (bJ : b + c ≤ J) (jl : J < l)
    (phase : (J : ZMod b) = c) (privateRow : ¬ E ∣ J - R)
    (higher : ∀ y, 0 < y → y + b + R < l → ¬ E ∣ y → domDiff k.left l b c R y = 0) :
    cv k b c ((J : ℤ) - R) J = 0 := by
  let s := A+c-R
  let p := J-R
  have cast : (p : ZMod b) = s := by
    dsimp [s,p]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, phase,
      (ZMod.natCast_eq_zero_iff _ _).2 Ab, zero_add]
  have s0 : 0 < s := Nat.pos_of_ne_zero fun eq => by
    apply privateRow
    rw [eq, Nat.cast_zero] at cast
    exact Eb.trans ((ZMod.natCast_eq_zero_iff _ _).1 cast)
  have p0 : 0 < p := Nat.pos_of_ne_zero fun q => privateRow (show E ∣ p from q ▸ dvd_zero E)
  have sr : s+R < l := by dsimp [s]; omega
  have moved := child_translate_of_higher (c := c) k cast p0 s0 (by dsimp [p]; omega) sr
    (fun y y0 yl ycast => higher y y0 yl fun dy => by
      apply privateRow
      have eq := congrArg (ZMod.castHom Eb (ZMod E)) ycast
      rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 dy] at eq
      exact (ZMod.natCast_eq_zero_iff _ _).1 eq.symm)
  have zer := cv_cut (h := k) (b := b) (c := c) cut.2
    (show s ≤ A - 1 by dsimp [s]; omega) (show A - 1 < s + R by dsimp [s]; omega) sr.le
  rw [cv_nat (by omega : s < s+R) sr.le] at zer
  have e : (J : ℤ)-R = (p : ℕ) := by dsimp [p]; omega
  rw [e, cv_nat (by dsimp [p]; omega) jl.le]
  rw [show J = p+R by dsimp [p]; omega]
  exact moved.trans zer

/-- At a nonterminal free closing, the higher private differences reduce every direction to
the first moving family. At the joint grade the actual skipped multiplier is multiplied by
zero, not read from a list. The leading second family is the same-reach private test, which
is assumed paid here. -/
theorem free_high_first_family [NeZero b] (S : AlignedSub h b c Φ k o)
    (aW : AlignedWide k b c) {A J T t E : ℕ} (Eb : E ∣ b)
    (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A) (margin : A + b + c ≤ l)
    (c0 : 0 < c) (cb : c < b) (hi : c < T) (Tb : T < b)
    (bJ : b + c ≤ J) (room : J + 2 * b ≤ l) (phase : (J : ZMod b) = c)
    (free : Free D l b c J) (t0 : 0 < t) (tb : t ≤ b) (priv : ¬ E ∣ J + t - T)
    (higher : ∀ R, T < R → R ≤ b + c → ∀ y, 0 < y → y + b + R < l → ¬ E ∣ y →
      domDiff k.left l b c R y = 0)
    (leadPaid : (Φ 0 J + Φ 0 t) *
      (cv k b c ((J : ℤ) - T + t) ((J : ℤ) + t) - cv k b c ((c : ℤ) - T + t) ((c : ℤ) + t)) = 0) :
    ∑ u ∈ range (b+c-T+1),
      ((Φ u (J+t-T : ℕ) - Φ u (t+u : ℕ)) * cv k b c ((J : ℤ)-T-u) J) = 0 := by
  let Bd := k.board 0 S.reach
  let I := J+t-T
  let I' := c+t-T
  have H := free_high_closing_cv S aW c0 cb hi Tb t0 tb bJ (by omega) phase free
  refine (sum_congr rfl fun u hu => ?_).trans H
  rw [mem_range] at hu
  have cap : T + u ≤ b+c := by omega
  have ub : u < b := by omega
  have phaseI : (I : ZMod b) = (c : ZMod b) + t - T := by
    dsimp [I]
    rw [Nat.cast_sub (by omega), Nat.cast_add, phase]
  have measured (s : ℕ) (s0 : 0 < s) (us : u ≤ s) (sl : s < l)
      (off : u = b-c → ¬ b ∣ s) : Bd.arm u s = Φ u s := by
    refine domain_arm_measured S ub us sl.le ?_
    rintro (⟨_, z | z | ⟨z, _⟩⟩ | ⟨_, eq, div⟩)
    · omega
    · omega
    · omega
    · exact off eq div
  have atI : Bd.arm u I = Φ u I := measured I (by dsimp [I]; omega) (by dsimp [I]; omega)
    (by dsimp [I]; omega) (fun _ d' => priv (Eb.trans d'))
  have skewt (accepted : u = b-c → t ≠ c) : Bd.arm u (l-t) = -Φ u (t+u : ℕ) := by
    rw [Bd.arm_skew (j := t+u) (by change l-t+(t+u)+0=l+u; omega),
      measured _ (by omega) (by omega) (by omega)]
    intro eq div
    have : t+u = b := by
      obtain ⟨q, hq⟩ := div
      have h1 : 0 < q := by by_contra no; rw [show q=0 by omega, mul_zero] at hq; omega
      have h2 : q < 2 := by
        have p : b*q < b*2 := by rw [← hq, Nat.mul_comm b 2, two_mul]; omega
        exact Nat.lt_of_mul_lt_mul_left p
      rwa [show q=1 by omega, mul_one] at hq
    exact accepted eq (by omega)
  have refFirst : cv k b c ((c : ℤ)-T-u) c = 0 := cv_neg (by omega)
  have R1 : (J : ℤ)-T+t = (I : ℕ) := by dsimp [I]; omega
  have nI : ((J : ℤ)-T+t).toNat = I := by rw [R1, Int.toNat_natCast]
  by_cases sing : u = b-c
  · have f₃ : cv k b c ((t : ℤ)-T-u) t = 0 := cv_neg (by omega)
    have f₄ : cv k b c ((l : ℤ)-t) ((l : ℤ)-t+T+u) = 0 := cv_past (by omega)
    have moveZero (s : ℤ) (hp : ∀ p : ℕ, s = p → ¬ E ∣ p) :
        cv k b c s (s + (T+u : ℕ)) = 0 :=
      cv_high_private_zero k Eb cut Ab bA margin (by omega) cap hp
        (higher (T+u) (by omega) cap)
    have mov₁ : cv k b c ((J : ℤ)-T+t) ((J : ℤ)+t+u) = 0 := by
      rw [show (J : ℤ)+t+u = ((J : ℤ)-T+t) + (T+u : ℕ) by push_cast; ring]
      refine moveZero _ fun p pe pe' => ?_
      rw [R1] at pe
      exact priv (by convert pe' using 1; omega)
    have mov₂ : cv k b c ((c : ℤ)-T+t) ((c : ℤ)+t+u) = 0 := by
      rw [show (c : ℤ)+t+u = ((c : ℤ)-T+t) + (T+u : ℕ) by push_cast; ring]
      refine moveZero _ fun p pe pe' => ?_
      have same : (I : ZMod b) = p := by
        have e := congrArg (Int.cast : ℤ → ZMod b) pe
        push_cast at e
        rw [phaseI]
        linear_combination e
      have pe := congrArg (ZMod.castHom Eb (ZMod E)) same
      rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 pe'] at pe
      exact priv ((ZMod.natCast_eq_zero_iff _ _).1 pe)
    change _ = closeTermE k b c Bd T t J u - closeTermE k b c Bd T t c u
    by_cases ht : t = c
    · subst t
      obtain ⟨zero, _⟩ := nonterminal_joint_entries_zero k Eb cut Ab bA margin cb hi Tb bJ
        (by omega) (by omega) priv (higher _ (by omega) (by omega))
      rw [← sing] at zero
      simp only [closeTermE, show Bd.l = l from rfl, zero, refFirst, f₄, mov₁, mov₂,
        mul_zero, sub_zero, add_zero]
    · have K := skewt (fun _ => ht)
      simp only [closeTermE, show Bd.l = l from rfl, nI, atI, K, refFirst, f₃, f₄, mov₁, mov₂,
        mul_zero, sub_zero, add_zero]
      ring
  · have K := skewt (fun z => absurd z sing)
    have JC : (Bd.arm u (l-J) = -Φ u (J+u : ℕ)) ∧
        Bd.arm u (l-c) = -Φ u (J+u : ℕ) := by
      have cast : ((c+u : ℕ) : ZMod b) = (J+u : ℕ) := by rw [Nat.cast_add,Nat.cast_add,phase]
      constructor
      · rw [Bd.arm_skew (j := J+u) (by change l-J+(J+u)+0=l+u; omega),
          measured _ (by omega) (by omega) (by omega) (fun eq => absurd eq sing)]
      · rw [Bd.arm_skew (j := c+u) (by change l-c+(c+u)+0=l+u; omega),
          measured _ (by omega) (by omega) (by omega) (fun eq => absurd eq sing), cast]
    have f₄ : (Bd.arm u I - Bd.arm u I') *
        cv k b c ((l : ℤ)-t) ((l : ℤ)-t+T+u) = 0 := by
      by_cases clip : t < T+u
      · rw [cv_past (by omega), mul_zero]
      have cast : (I' : ZMod b) = I := by
        rw [phaseI, show I' = c+t-T from rfl, Nat.cast_sub (by omega), Nat.cast_add]
      rw [atI, measured I' (by dsimp [I']; omega) (by dsimp [I']; omega)
        (by dsimp [I']; omega) (fun eq => absurd eq sing), cast, sub_self, zero_mul]
    have e₂ : (Φ u (J+u : ℕ) + Φ u (t+u : ℕ)) *
        (cv k b c ((J : ℤ)-T+t) ((J : ℤ)+t+u) -
          cv k b c ((c : ℤ)-T+t) ((c : ℤ)+t+u)) = 0 := by
      rcases Nat.eq_zero_or_pos u with rfl | up
      · simpa only [Nat.cast_zero, Nat.add_zero, add_zero] using leadPaid
      · rw [free_high_second_translate k Eb cut Ab bA margin cb hi Tb bJ room phase tb cap priv
          (fun y y0 yl off _ => higher _ (by omega) cap y y0 yl off), sub_self, mul_zero]
    change _ = closeTermE k b c Bd T t J u - closeTermE k b c Bd T t c u
    dsimp only [I'] at f₄
    have nI' : ((c : ℤ)-T+t).toNat = I' := by dsimp [I']; omega
    simp only [closeTermE, show Bd.l = l from rfl, nI, nI', atI, K, JC.1, JC.2, refFirst,
      mul_zero]
    rw [atI] at f₄
    -- The equal fixed-input multipliers cancel; the last fixed product is `f₄`.
    linear_combination -e₂ + f₄

private theorem nonterminal_closing_room {J : ℕ} (phase : (J : ZMod b) = c)
    (endPhase : (l : ZMod b) = c) (next : J + b < l) : J + 2 * b ≤ l := by
  have d : b ∣ l - (J + b) := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub next.le, Nat.cast_add, endPhase, phase, ZMod.natCast_self, add_zero, sub_self]
  have := Nat.le_of_dvd (show 0 < l - (J + b) by omega) d
  omega

/-- The high mixed step at a nonterminal free closing. Average the physical first-family rows
over all lifts of one moving `d`-class. Only the same-reach two-private comparison and the
strictly higher private differences are used. No period is needed on the exceptional grade. -/
theorem nonterminal_high_closed [NeZero b] [NeZero d] (S : AlignedSub h b c Φ k o)
    (aW : AlignedWide k b c) (H : LeadingCycle h 0 b c d B)
    (lead : ∀ r, Φ 0 r = B (ZMod.castHom H.step_dvd (ZMod d) r))
    {A J T : ℕ} (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A) (margin : A + b + c ≤ l)
    (c0 : 0 < c) (cb : c < b) (hi : c < T) (Tb : T < b)
    (bJ : b + c ≤ J) (next : J + b < l) (phase : (J : ZMod b) = c)
    (free : Free D l b c J) (priv : (J - T : ℕ) % d ≠ 0)
    (higher : ∀ R, T < R → R ≤ b + c → ∀ y, 0 < y → y + b + R < l → ¬ d ∣ y →
      domDiff k.left l b c R y = 0)
    (two : ∀ y, 0 < y → y + b + T < l → ¬ d ∣ y → (y : ZMod d) + T ≠ c →
      domDiff k.left l b c T y = 0) :
    cv k b c ((J : ℤ)-T) J = 0 := by
  classical
  have room := nonterminal_closing_room phase S.span next
  let x := J - T
  have xd : (x : ZMod d) ≠ 0 := fun eq =>
    priv (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 eq))
  let π := ZMod.castHom H.step_dvd (ZMod d)
  have Jd : (J : ZMod d) = c := by
    have e := congrArg π phase
    rwa [map_natCast, map_natCast] at e
  obtain ⟨q, pr, nz⟩ : ∃ q, (x : ZMod d) + q ≠ 0 ∧ B ((x : ZMod d)+q) ≠ B q := by
    by_contra no
    push Not at no
    refine xd (H.least _ fun r => ?_)
    rw [add_comm r]
    have total : ∑ r : ZMod d, (B ((x : ZMod d)+r) - B r) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addLeft (x : ZMod d)) B
    rw [sum_eq_single (-(x : ZMod d))] at total
    · by_cases bad : (x : ZMod d)+r = 0
      · rw [eq_neg_of_add_eq_zero_right bad]
        exact sub_eq_zero.1 total
      · exact no r bad
    · intro s _ ns
      exact sub_eq_zero.2 (no s fun e => ns (eq_neg_of_add_eq_zero_right e))
    · exact fun m => absurd (mem_univ _) m
  let C : Finset (ZMod b) := univ.filter (fun r => π r = q)
  have mem (r : ZMod b) : r ∈ C ↔ π r = q := by simp [C]
  have nonempty : C.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective H.step_dvd q
    exact ⟨r, (mem r).2 hr⟩
  let A' (u : ℕ) := cv k b c ((J : ℤ)-T-u) J
  have rows : ∀ r ∈ C, ∑ u ∈ range (b+c-T+1),
      ((Φ u ((x : ZMod b)+r) - Φ u (r+u)) * A' u) = 0 := by
    intro r hr
    have qr := (mem r).1 hr
    let t := upShift r
    let I := J+t-T
    have tb : t ≤ b := by
      have := ZMod.val_lt (r - 1)
      dsimp [t, upShift]
      omega
    have t0 : 0 < t := Nat.succ_pos _
    have bt : (t : ZMod b) = r := cast_upShift r
    have dt : (t : ZMod d) = q := by
      have eq := congrArg π bt
      rwa [map_natCast, qr] at eq
    have it : I = x+t := by dsimp [I,x]; omega
    have Ir : (I : ZMod b) = (x : ZMod b)+r := by rw [it, Nat.cast_add, bt]
    have Iq : (I : ZMod d) = (x : ZMod d)+q := by rw [it, Nat.cast_add, dt]
    have pri : ¬ d ∣ I := fun dv => pr (Iq ▸ (ZMod.natCast_eq_zero_iff _ _).2 dv)
    have p₂ : (Φ 0 J + Φ 0 t) *
        (cv k b c ((J : ℤ)-T+t) ((J : ℤ)+t) - cv k b c ((c : ℤ)-T+t) ((c : ℤ)+t)) = 0 := by
      by_cases q0 : q = 0
      · have odd := H.odd 0
        simp only [Nat.cast_zero, sub_zero] at odd
        rw [lead, lead, map_natCast, map_natCast, Jd, dt, q0, odd, neg_add_cancel, zero_mul]
      have second := free_high_second_translate (u := 0) k H.step_dvd cut Ab bA margin cb hi Tb
        bJ room phase tb (by omega) pri fun y y0 yl off cls => ?_
      · simp only [Nat.cast_zero, add_zero] at second
        rw [second, sub_self, mul_zero]
      · simp only [Nat.add_zero] at yl ⊢
        apply two y y0 yl off
        intro bad
        have p := congrArg π cls
        rw [map_natCast, map_natCast, Iq] at p
        have hT : (x : ZMod d) + T = c := by
          dsimp [x]
          rw [Nat.cast_sub (by omega), sub_add_cancel, Jd]
        exact q0 (by linear_combination bad - p - hT)
    have out := free_high_first_family S aW H.step_dvd cut Ab bA margin c0 cb hi Tb bJ room
      phase free t0 tb pri higher p₂
    refine (sum_congr rfl fun u _ => ?_).trans out
    rw [← Ir, show ((t + u : ℕ) : ZMod b) = t + u by rw [Nat.cast_add], bt]
  have sum := sum_eq_zero rows
  rw [sum_comm, sum_eq_single 0] at sum
  rotate_left
  · intro u hu ne
    have up : 0 < u := Nat.pos_of_ne_zero ne
    rw [mem_range] at hu
    rw [← sum_mul]
    by_cases van : A' u = 0
    · rw [van, mul_zero]
    have off : d ∣ J - (T+u) := by
      by_contra nz'
      have vanish := free_high_first_zero k H.step_dvd cut Ab bA margin (R := T+u)
        (by omega) (by omega) bJ (by omega) phase nz' (higher _ (by omega) (by omega))
      exact van (by simpa only [Nat.cast_add, ← sub_sub, A'] using vanish)
    let s := (x : ZMod b) - u
    have h1 : u ≤ x := by dsimp [x]; omega
    have sh : π s = 0 := by
      dsimp [s]
      rw [← Nat.cast_sub h1, map_natCast, show x-u=J-(T+u) by dsimp [x]; omega]
      exact (ZMod.natCast_eq_zero_iff _ _).2 off
    have equal : ∑ r ∈ C, Φ u ((x : ZMod b)+r) = ∑ r ∈ C, Φ u (r+u) := by
      refine sum_equiv (Equiv.addRight s) (fun r => ?_) (fun r _ => ?_)
      · rw [mem, mem, Equiv.coe_addRight, map_add, sh, add_zero]
      · rw [Equiv.coe_addRight]
        congr 1
        dsimp [s]
        ring
    rw [sum_sub_distrib, equal, sub_self, zero_mul]
  · exact fun no => (no (mem_range.2 (by omega))).elim
  have const : ∀ r ∈ C,
      (Φ 0 ((x : ZMod b)+r) - Φ 0 (r+(0 : ℕ))) * A' 0 =
        (B ((x : ZMod d)+q)-B q) * A' 0 := by
    intro r hr
    simp only [Nat.cast_zero, add_zero]
    rw [lead, lead, map_add, map_natCast, (mem r).1 hr]
  rw [sum_congr rfl const, sum_const, nsmul_eq_mul] at sum
  rcases mul_eq_zero.1 sum with bad | z
  · exact absurd bad (Nat.cast_ne_zero.2 nonempty.card_pos.ne')
  · simpa only [A', Nat.cast_zero, sub_zero] using (mul_eq_zero.1 z).resolve_left (sub_ne_zero.2 nz)

/-- The absolute mixed comparisons at two actual nonterminal free closings give the corresponding
canonical translated comparison. This is the mixed-closing exit for the descent. -/
theorem nonterminal_free_pair_compared [NeZero b] [NeZero d]
    (S : AlignedSub h b c Φ k o) (aW : AlignedWide k b c) (H : LeadingCycle h 0 b c d B)
    (lead : ∀ r, Φ 0 r = B (ZMod.castHom H.step_dvd (ZMod d) r))
    {A J T : ℕ} (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A) (margin : A + b + c ≤ l)
    (c0 : 0 < c) (cb : c < b) (hi : c < T) (Tb : T < b) (bJ : b + c ≤ J)
    (room : J + 3 * b ≤ l) (phase : (J : ZMod b) = c)
    (free : Free D l b c J) (free' : Free D l b c (J + b)) (priv : (J - T : ℕ) % d ≠ 0)
    (higher : ∀ R, T < R → R ≤ b + c → ∀ y, 0 < y → y + b + R < l → ¬ d ∣ y →
      domDiff k.left l b c R y = 0)
    (two : ∀ y, 0 < y → y + b + T < l → ¬ d ∣ y → (y : ZMod d) + T ≠ c →
      domDiff k.left l b c T y = 0) :
    domDiff k.left l b c T (J - T) = 0 := by
  have z := nonterminal_high_closed S aW H lead cut Ab bA margin c0 cb hi Tb bJ (by omega)
    phase free priv higher two
  have phase' : ((J + b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, phase]
  have shift : J + b - T = (J - T) + b := by omega
  have priv' : (J + b - T) % d ≠ 0 := by
    rw [shift, Nat.add_mod, Nat.mod_eq_zero_of_dvd H.step_dvd, add_zero, Nat.mod_mod]
    exact priv
  have z' := nonterminal_high_closed S aW H lead cut Ab bA margin c0 cb hi Tb (by omega)
    (by omega) phase' free' priv' higher two
  rw [show (J : ℤ) - T = ((J - T : ℕ) : ℤ) by omega,
    cv_nat (by omega : J - T < J) (by omega)] at z
  rw [show ((J + b : ℕ) : ℤ) - T = ((J + b - T : ℕ) : ℤ) by omega,
    cv_nat (by omega : J + b - T < J + b) (by omega), shift] at z'
  rw [domDiff, ite_eq_left (by omega), show J - T + T = J by omega,
    show J - T + b + T = J + b by omega, z, z', sub_self]

/-- Pass the completed canonical descent to the two actual cuts of the opening slab. The
private laws, representatives and low-reach starts are still inputs of that descent. -/
theorem first_slab_cuts_from_domain_descent [NeZero d] [NeZero b] {db : d ∣ b}
    (L : ListsZero db B Φ c) (db' : d < b) (cb : c < b)
    (aW : AlignedWide k b c) (lc : (l : ZMod b) = c)
    (refl : ∀ u < b, ∀ z : ZMod b, Φ u ((c : ZMod b) + u - z) = -Φ u z)
    {U : ℕ} (hbU : b ≤ U)
    (law : Short.UpperLaw 0 l b d U Φ (domDiff k.left l b c))
    (law' : Short.UpperLaw 0 l b d U Φ (Short.flip l b (domDiff k.left l b c)))
    (line : Short.LineAll 0 c l b B (domDiff k.left l b c))
    (rep : Short.Represented2 0 l b c (b + c) (domDiff k.left l b c))
    (low : Short.LowStarts (d := d) 0 c l b U Φ (domDiff k.left l b c) (domDiff k.left l b c))
    (low' : Short.LowStarts (d := d) 0 c l b U Φ (domDiff k.left l b c)
      (Short.flip l b (domDiff k.left l b c)))
    (twin : ∀ T, 0 < T → T ≤ b + c → T + 3 * b ≤ l → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y m, 0 < m ∧ 0 < y ∧ y + m * b + T < l ∧ (y : ZMod d) = c ∧
        domEntry (b + c) D k.left y (y + T) =
          domEntry (b + c) D k.left (y + m * b) (y + m * b + T))
    (top : Grid c d Φ b) {A C : ℕ}
    (cutA : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A) (margin : A + b + c ≤ l)
    (cutC : IsCut D C) (Cc : (C : ZMod b) = c) (cC : c ≤ C) (room : C + b ≤ l) :
    IsCut D c ∧ IsCut D (b - 1) := by
  refine first_slab_cuts_of_dom_confinement k aW cb cutA Ab bA margin cutC Cc cC room ?_
  intro T T0 y y0 yl ne
  have ne' : domEntry (b + c) D k.left y (y + T) ≠
      domEntry (b + c) D k.left (y + b) (y + b + T) := by
    unfold domDiff at ne
    rwa [ite_eq_left ⟨y0, yl⟩, sub_ne_zero] at ne
  rcases domDiff_confined L db' cb k.left k.span_left lc refl hbU law law' line rep low low'
      twin top y T y0 yl T0 ne' with ⟨E, Eb, _, _, eq, cast⟩ | ⟨_, _, cast, _⟩
  · exact Or.inl ⟨E, Eb, (ZMod.natCast_eq_zero_iff _ _).1 cast, eq⟩
  · exact Or.inr ((ZMod.natCast_eq_zero_iff _ _).1 cast)

end SkewExistenceAyb.Tests
