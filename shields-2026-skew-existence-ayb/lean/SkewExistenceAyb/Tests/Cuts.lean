/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Copies

/-!
# `eq:nested-intervals` from the two head cuts

The cuts after `b - 1` and after `l - b` give `eq:nested-upper-law` at every start at which the
descent reads it, for the difference and for its turn, and the vanishings in the two end strips.

* `ordered_of_head_cuts`: the identity.
* `upper_chain_of_head_cuts`: `eq:nested-intervals` from the end copies.
* `upper_chain_of_head_items`: for `c < d`, the copies from a positive item at each end.
* `big_of_width`: the reach bound for words whose items are bounded.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d Tm q q' : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **`eq:nested-upper-law` from the two head cuts.**  With actual cuts after `b - 1` and after
`l - b`, the identity holds at every start with `x + T + 2b <= l`, with no bound on the profiles:
an entry of the first placement leaving no partner either crosses the closing cut or has a zero
multiplier. -/
theorem ordered_of_head_cuts [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (cutL : IsCut F₀ (b - 1)) (cutR : IsCut F₀ (l - b))
    {T x : ℕ} (hT : 0 < T) (hxl : x + T + 2 * b ≤ l) (r : ZMod b) :
    ∑ u ∈ range (l + 1),
      ((F u ((x : ZMod b) + r) - F u (r + u)) * diffZ h b (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * diffZ h b (T + u) (x + upShift r)) = 0 := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set s := upShift r with hs
  have s0 : 0 < s := Nat.succ_pos _
  have sb : s ≤ b := by
    have := ZMod.val_lt (r - 1)
    rw [hs, upShift]
    omega
  have sr : ((s : ℕ) : ZMod b) = r := cast_upShift r
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  set B := h.board 0 hreach with hB
  have Be : B.e = 0 := rfl
  have Bl : B.l = l := rfl
  -- the individual entries
  have ent_val : ∀ (i j : ℤ) (y z : ℕ), i = y → j = z → z ≤ l → B.ent i j = cI h y z :=
    fun i j y z hi hj hz => board_ent_eq h hreach hi hj hz
  have ent_neg : ∀ i j : ℤ, i ≤ 0 → B.ent i j = 0 := by
    intro i j hi
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) i ((l : ℤ) - j) = 0
    unfold cint
    split_ifs with h0
    · rw [show i.toNat = 0 by omega]
      exact ent_cM_row_zero _ _ _
    · rfl
  have ent_far : ∀ (i j : ℤ), (l : ℤ) ≤ j → B.ent i j = 0 := by
    intro i j hj
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) i ((l : ℤ) - j) = 0
    unfold cint
    split_ifs with h0
    · rw [show ((l : ℤ) - j).toNat = 0 by omega]
      exact ent_cM_col_zero _ _ _
    · rfl
  -- the profiles
  have arm_at : ∀ u i, u < i → i < l → B.arm u i = F u (i : ZMod b) := periodic
  have arm_mirror : ∀ u i j : ℕ, i + j = l + u → u < j → j < l → B.arm u i = -F u (j : ZMod b) := by
    intro u i j hij h1 h2
    rw [B.arm_skew (i := i) (j := j) (by rw [Be, Bl]; omega), arm_at u j h1 h2]
  -- the two placements
  have p : ∀ z : ℕ, (z = x ∨ z = x + b) →
      B.deriv (z + s) (l - (z + T)) (l - s)
        = ∑ u ∈ range (l + 1), B.arms z T s (z + s) (z + T) u
          + quadPart B.X (z + s) (l - (z + T)) (l - s) := by
    intro z hz
    have := B.ordered_arms (x := z) (T := T) (t := s) (I := z + s) (J := z + T) (U := l + 1)
      (by rw [Be]; push_cast; ring) (by push_cast; ring) (by rw [Bl]; omega) (by rw [Bl]; omega)
      s0 (by rw [Bl]; omega) (by rw [Be, Bl]; omega)
    exact this
  have quad : ∀ z : ℕ, (z = x ∨ z = x + b) →
      quadPart B.X (z + s) (l - (z + T)) (l - s) = 0 := by
    intro z hz
    refine B.quadPart_eq_zero ?_
    rw [Be, Bl]
    omega
  have deriv : B.deriv (x + s) (l - (x + T)) (l - s)
      = B.deriv (x + b + s) (l - (x + b + T)) (l - s) := by
    refine h.board_deriv_congr hreach (h.xM_translate hreach (e := 0) (x₁ := x) (x₂ := x + b)
      (T := T) (t := s) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) (by omega) (by omega) fun hTs => ?_)
    change B.arm (s - T) (x + s) = B.arm (s - T) (x + b + s)
    rw [arm_at _ _ (by omega) (by omega), arm_at _ _ (by omega) (by omega),
      show x + b + s = x + s + b by omega, shiftb]
  have diff : ∑ u ∈ range (l + 1),
      (B.arms x T s (x + s) (x + T) u - B.arms (x + b : ℕ) T s (x + b + s) (x + b + T) u) = 0 := by
    have h1 := p x (Or.inl rfl)
    have h2 := p (x + b) (Or.inr rfl)
    rw [quad x (Or.inl rfl), add_zero] at h1
    rw [quad (x + b) (Or.inr rfl), add_zero, ← deriv, h1] at h2
    rw [sum_sub_distrib, h2, sub_self]
  refine Eq.trans (sum_congr rfl fun u _ => ?_) diff
  have col : ∀ v : ℕ, v + s < l → B.arm v (l - s) = -F v (r + v) := by
    intro v this
    rw [arm_mirror v (l - s) (s + v) (by omega) (by omega) (by omega), Nat.cast_add, sr]
  -- the two fixed terms agree at the two placements
  have fix₁ : B.arm u (l - (x + T)) * B.ent ((s : ℤ) - T - u) s
      = B.arm u (l - (x + b + T)) * B.ent ((s : ℤ) - T - u) s := by
    by_cases h0 : (s : ℤ) - T - u ≤ 0
    · rw [ent_neg _ _ h0, mul_zero, mul_zero]
    have hu : u < b := by omega
    rw [arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega),
      arm_mirror u (l - (x + b + T)) (x + T + u + b) (by omega) (by omega) (by omega), shiftb]
  have fix₂ : B.arm u (x + s) * B.ent ((l : ℤ) - s) ((l : ℤ) - s + T + u)
      = B.arm u (x + b + s) * B.ent ((l : ℤ) - s) ((l : ℤ) - s + T + u) := by
    by_cases h0 : (l : ℤ) ≤ (l : ℤ) - s + T + u
    · rw [ent_far _ _ h0, mul_zero, mul_zero]
    have hu : u < b := by omega
    rw [arm_at _ _ (by omega) (by omega), arm_at _ _ (by omega) (by omega),
      show x + b + s = x + s + b by omega, shiftb]
  -- the first moving term
  have first : (B.arm u (x + s) + B.arm u (l - s)) * B.ent ((x : ℤ) - u) (x + T : ℕ)
      - (B.arm u (x + b + s) + B.arm u (l - s))
          * B.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ)
      = (F u ((x : ZMod b) + r) - F u (r + u)) * diffZ h b (T + u) (x - u) := by
    have start₂ : u < x + b → B.arm u (x + b + s) = F u ((x : ZMod b) + r) := fun hu => by
      rw [arm_at _ _ (by omega) (by omega), show x + b + s = x + s + b by omega, shiftb,
        Nat.cast_add, sr]
    rcases lt_trichotomy u x with hu | hu | hu
    · have start₁ : B.arm u (x + s) = F u ((x : ZMod b) + r) := by
        rw [arm_at _ _ (by omega) (by omega), Nat.cast_add, sr]
      have e1 : B.ent ((x : ℤ) - u) (x + T : ℕ) = cI h (x - u) (x - u + (T + u)) := by
        rw [show x - u + (T + u) = x + T by omega]
        exact ent_val _ _ _ _ (by omega) rfl (by omega)
      have e2 : B.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ)
          = cI h (x - u + b) (x - u + b + (T + u)) := by
        rw [show x - u + b + (T + u) = x + b + T by omega]
        exact ent_val _ _ _ _ (by omega) rfl (by omega)
      rw [start₁, start₂ (by omega), col u (by omega), e1, e2, diffZ,
        ite_eq_left (show 0 < x - u ∧ x - u + b + (T + u) < l by omega), diffE]
      ring
    · have z : diffZ h b (T + u) (x - u) = 0 := ite_eq_right (by omega)
      rw [z, mul_zero, ent_neg ((x : ℤ) - u) _ (by omega), mul_zero, zero_sub, neg_eq_zero,
        start₂ (by omega)]
      have hcol : B.arm u (l - s) = -F u (r + u) := by
        rw [arm_mirror u (l - s) (s + u) (by omega) (by omega) (by omega), Nat.cast_add, sr]
      have e : (x : ZMod b) + r = r + u := by rw [hu, add_comm]
      rw [hcol, e, add_neg_cancel, zero_mul]
    · have z : diffZ h b (T + u) (x - u) = 0 := ite_eq_right (by omega)
      have z2 : B.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ) = 0 := by
        by_cases h0 : x + b ≤ u
        · exact ent_neg _ _ (by omega)
        rw [ent_val _ _ (x + b - u) (x + b - u + (T + u)) (by omega) (by push_cast; omega)
          (by omega)]
        exact cM_eq_zero_of_cut h.left h.span_left cutL (by omega) (by omega) (by omega)
      rw [z, mul_zero, ent_neg ((x : ℤ) - u) _ (by omega), z2, mul_zero, mul_zero, sub_zero]
  -- the second moving term
  have second : (B.arm u (l - (x + T)) + B.arm u (l - s))
        * B.ent (x + s : ℕ) (((x + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
      - (B.arm u (l - (x + b + T)) + B.arm u (l - s))
          * B.ent (x + b + s : ℕ) (((x + b + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
      = -((F u ((x : ZMod b) + T + u) + F u (r + u)) * diffZ h b (T + u) (x + s)) := by
    by_cases hv : x + b + s + T + u < l
    · have e1 : B.ent (x + s : ℕ) (((x + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
          = cI h (x + s) (x + s + (T + u)) := by
        rw [show x + s + (T + u) = x + T + s + u by omega]
        exact ent_val _ _ _ _ rfl (by push_cast; ring) (by omega)
      have e2 : B.ent (x + b + s : ℕ) (((x + b + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
          = cI h (x + s + b) (x + s + b + (T + u)) := by
        rw [show x + s + b + (T + u) = x + b + T + s + u by omega]
        exact ent_val _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by omega)
      rw [e1, e2, arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega),
        arm_mirror u (l - (x + b + T)) (x + T + u + b) (by omega) (by omega) (by omega), shiftb,
        col u (by omega), diffZ,
        ite_eq_left (show 0 < x + s ∧ x + s + b + (T + u) < l by omega), diffE,
        Nat.cast_add, Nat.cast_add]
      ring
    have z : diffZ h b (T + u) (x + s) = 0 := ite_eq_right (by omega)
    have z2 : B.ent (x + b + s : ℕ) (((x + b + T : ℕ) : ℤ) + s - (0 : ℕ) + u) = 0 :=
      ent_far _ _ (by push_cast; omega)
    simp only [z, z2, mul_zero, neg_zero, sub_zero]
    by_cases h1 : l ≤ x + s + T + u
    · rw [ent_far _ _ (show (l : ℤ) ≤ ((x + T : ℕ) : ℤ) + s - (0 : ℕ) + u by push_cast; omega),
        mul_zero]
    set y := l - (x + s + T + u) with hy
    have e1 : B.ent (x + s : ℕ) (((x + T : ℕ) : ℤ) + s - (0 : ℕ) + u)
        = cI h (x + s) (l - y) :=
      ent_val _ _ _ _ rfl (by push_cast; omega) (by omega)
    rw [e1]
    by_cases hyb : y < b
    · have z3 : cI h (x + s) (l - y) = 0 :=
        cM_eq_zero_of_cut h.left h.span_left cutR (by omega) (by omega) (by omega)
      rw [z3, mul_zero]
    have hyb' : y = b := by omega
    have end₁ : B.arm u (l - (x + T)) = -F u ((l - s : ℕ) : ZMod b) := by
      have e : ((x + T + u : ℕ) : ZMod b) = ((l - s : ℕ) : ZMod b) := by
        rw [show l - s = x + T + u + b by omega, shiftb]
      rw [arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega), e]
    have hu : u < l - s := by omega
    have back : B.arm u (l - s) = F u ((l - s : ℕ) : ZMod b) := arm_at _ _ hu (by omega)
    rw [end₁, back, neg_add_cancel, zero_mul]
  simp only [Board.arms, Bl, Be]
  linear_combination -first + second - fix₁ + fix₂

/-- **`eq:nested-intervals` for a pair of words**, from the two head cuts and the end copies. -/
theorem upper_chain_of_head_cuts [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 6 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (cutL : IsCut F₀ (b - 1)) (cutR : IsCut F₀ (l - b))
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm) (big : ∀ T y : ℕ, diffZ h b T y ≠ 0 → T ≤ Tm)
    (hq : b ∣ q) (hq' : b ∣ q') (hmq : b + (c - c % d) ≤ q) (hmq' : b + (c - c % d) ≤ q')
    (hlq : q + Tm + 2 * b + 2 * c ≤ l) (hlq' : q' + Tm + 2 * b + 2 * c ≤ l)
    (left : ∀ y T : ℕ, c % d < T → T ≤ Tm → 0 < y → y < b + (c - T) →
      cI h y (y + T) = cI h (y + q) (y + q + T))
    (right : ∀ y T : ℕ, c % d < T → T ≤ Tm → y + T < l → l < y + T + (b + (c - T)) →
      cI h y (y + T) = cI h (y - q') (y - q' + T))
    (cuts : 2 * (c % d) = d → ∃ A C : ℕ, IsCut F₀ A ∧ IsCut F₀ C ∧ (A : ZMod b) = 0 ∧
      (C : ZMod b) = c ∧ 2 * b ≤ A ∧ A + c < C ∧ C + 2 * b ≤ l)
    (twin : ∀ T : ℕ, c % d < T → T ≤ c → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ b + (c - T) ≤ y ∧ y + k * b + T + (b + (c - T)) ≤ l ∧ (y : ZMod d) = c ∧
        cI h y (y + T) = cI h (y + k * b) (y + k * b + T))
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c % d < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have rL : IsCut (rotate F₀) (b - 1) := by
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show l - 1 - (b - 1) = l - b by omega]
    exact cutR.2
  have rR : IsCut (rotate F₀) (l - b) := by
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show l - 1 - (l - b) = b - 1 by omega]
    exact cutL.2
  have strip : ∀ {W V : Diagram} (g : Coequal W V l), IsCut W (b - 1) →
      ∀ y R, 0 < y → y < b → b + c < R → cI g y (y + R) = 0 := by
    intro W V g hc y R h1 h2 h3
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    exact cM_eq_zero_of_cut g.left g.span_left hc (by omega) (by omega) (by omega)
  refine Short.upper_chain_of_copies (Tm := Tm) (q := q) (q' := q') L hdb' h hreach hlc hl
    periodic (strip h cutL) (strip h.rot rL) (fun T x r hT hx _ => ?_)
    (fun T x r hT hx _ => ?_) long hbTm big hq hq' hmq hmq' hlq hlq' left right cuts twin hD y T
    hy hyl hT hne
  · exact ordered_of_head_cuts h hreach periodic cutL cutR (by omega) hx.2 r
  · have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
        = -(h.board 0 hreach).arm u i := by
      intro u i
      change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
        = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
      unfold armF
      split_ifs
      · rw [h.ent_rot]
      · rw [neg_zero]
    have key := ordered_of_head_cuts (F := fun u r => -F u r) h.rot (reach_rot hreach)
      (fun u i hu hi => by rw [rarm, periodic u i hu hi]) rL rR (T := T) (x := x) (by omega)
      hx.2 r
    unfold Short.lawSum
    refine Eq.trans (sum_congr rfl fun u _ => ?_) key
    rw [Short.diffZ_rot h hreach, Short.diffZ_rot h hreach]
    ring

/-- **The first two comparisons of `prop:upper-chain` at `c < d`**, from the two head cuts and a
positive item at each end. -/
theorem upper_chain_of_head_items [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcd : c < d)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 6 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A')
    (hlA : A + Tm + 2 * b + 2 * c ≤ l) (hlA' : A' + Tm + 2 * b + 2 * c ≤ l)
    (cutL : IsCut F₀ (b - 1)) (cutR : IsCut F₀ (l - b))
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm) (big : ∀ T y : ℕ, diffZ h b T y ≠ 0 → T ≤ Tm)
    (cuts : 2 * c = d → ∃ P Q : ℕ, IsCut F₀ P ∧ IsCut F₀ Q ∧ (P : ZMod b) = 0 ∧
      (Q : ZMod b) = c ∧ 2 * b ≤ P ∧ P + c < Q ∧ Q + 2 * b ≤ l)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have ec : c % d = c := Nat.mod_eq_of_lt hcd
  have m0 : ∀ T, c < T → b + (c - T) = b := fun T h => by omega
  refine upper_chain_of_head_cuts (q := A) (q' := A') (Tm := Tm) L hdb' h hreach hlc hl
    periodic cutL cutR long hbTm big hA hA' (by omega) (by omega) hlA hlA'
    (fun y T h1 h2 h3 h4 => ?_) (fun y T h1 h2 h3 h4 => ?_) (fun e => cuts (ec ▸ e))
    (fun T h1 h2 => by omega) hD y T hy hyl (by rwa [ec]) hne
  · rw [ec] at h1
    rw [m0 T h1] at h4
    have k := first_strip_copy_all h.left h.span_left hI hn hU hUt width (x := y) (T := T)
      h3 h4 (by omega) (by omega) (by omega)
    unfold cI
    rw [Nat.add_comm y A]
    exact k
  · rw [ec] at h1
    rw [m0 T h1] at h4
    have k := first_strip_copy_all h.rot.left h.rot.span_left hI' hn' hU' hUt' width'
      (x := l - y - T) (T := T) (by omega) (by omega) (by omega) (by omega) (by omega)
    change cI h.rot (l - y - T) (l - y - T + T)
      = cI h.rot (A' + (l - y - T)) (A' + (l - y - T) + T) at k
    rw [Short.cI_rot h hreach (by omega), Short.cI_rot h hreach (by omega),
      show l - (l - y - T) - T = y by omega, show l - (l - y - T) = y + T by omega,
      show l - (A' + (l - y - T)) - T = y - A' by omega,
      show l - (A' + (l - y - T)) = y - A' + T by omega] at k
    exact k

/-- **`big` from a width bound**: if the positive items of the first word have width at most `Tm`,
the differences of reach above `Tm` vanish.  Items wider than that are not covered. -/
theorem big_of_width (h : Coequal F₀ G l)
    (width : ∀ a e, IsPositiveItem (wordX F₀) (wordY F₀) a e → e < span F₀ → e - a ≤ Tm)
    (T y : ℕ) (hne : diffZ h b T y ≠ 0) : T ≤ Tm := by
  by_contra hT
  have zero : ∀ x : ℕ, cI h x (x + T) = 0 := by
    intro x
    unfold cI
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact ent_cM_row_zero _ _ _
    by_cases h1 : l ≤ x + T
    · rw [show l - (x + T) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    by_contra c
    obtain ⟨a, e, ha, he, hpos, hel⟩ := exists_item_of_cM_ne_zero h.left h.span_left (u := x)
      (v := x + T) hx (by omega) (by omega) c
    have := width a e hpos hel
    omega
  refine hne ?_
  unfold diffZ diffE
  rw [zero, zero, sub_self, ite_self]

end SkewExistenceAyb.Tests
