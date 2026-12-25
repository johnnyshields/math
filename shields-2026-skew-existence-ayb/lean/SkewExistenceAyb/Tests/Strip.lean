/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Words
import SkewExistenceAyb.Slab.FirstStrip

/-!
# `eq:nested-upper-law` without a profile height

At a start at distance more than `3b + c` from the closing end, the identity from the two
placements `x`, `x + b` needs no bound on the profiles: every profile meeting a nonzero individual
entry is read at a proper position, and the remaining individual entries are those of reach above
`b + c` at a point of an end strip.

* `strip_entry_eq_zero`: such an entry vanishes when the strip is that of a positive item with
  gauges one and items of width at most `w`.
* `ordered_of_strips`: the identity.  The difference is extended by zero outside the starts
  `0 < y`, `y + b + T < l`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset

variable {l b c N A L n w : ℕ} {F₀ G D E : Diagram} {F : ℕ → ZMod b → HField}

/-- **Entries of the first strip have the width of its items.**  `[A, A + L]` is a positive item
of `E` with intrinsic word `D`, the gauges agree below `n`, and the items of `D` opening before
`n` have width at most `w`: an entry of `E` starting before `n` with reach above `w` vanishes. -/
theorem strip_entry_eq_zero (hE : IsConnectedSkew E) (hEN : span E = N) (hI : ItemOf E A L D)
    (hn : n ≤ L) (hU : ∀ k < n, uA hI.connected k = uA hE k)
    (width : ∀ a e, IsPositiveItem (wordX D) (wordY D) a e → a < n → e < L → e - a ≤ w)
    {x T : ℕ} (hx : 0 < x) (hxn : x < n) (hwT : w < T) :
    ent (cM hE hEN) x (N - (x + T)) = 0 := by
  have hD := hI.connected
  have hDL := hI.span_eq
  have hAL : A + L < N := hEN ▸ hI.lt_span
  have hA := hI.one_le
  by_cases hN : x + T < N
  swap
  · rw [show N - (x + T) = 0 by omega]
    exact ent_cM_col_zero _ _ _
  by_contra c
  obtain ⟨a, e, ha, he, hpos, -⟩ := exists_item_of_cM_ne_zero hE hEN (u := x) (v := x + T)
    hx (by omega) hN c
  obtain ⟨hpos', heL, -⟩ :=
    (items_of_strip hE hEN hD hDL (by omega) hn hU (by omega)).1 hpos
  have := width a e hpos' (by omega) heL
  omega

/-- The difference, zero outside the starts at which both intervals are proper. -/
noncomputable def diffZ (h : Coequal F₀ G l) (b T y : ℕ) : HField :=
  if 0 < y ∧ y + b + T < l then diffE h b T y else 0

/-- **`eq:nested-upper-law` with no bound on the profiles.**  `stripL` and `stripR`: individual
entries of reach above `b + c` starting inside the first `b` positions of the word, or of its
rotation, vanish. -/
theorem ordered_of_strips [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    {T x : ℕ} (hT : 0 < T) (hx : b + (c - T) ≤ x) (hxr : x + 3 * b + c < l)
    (hxT : x + b + T < l) (r : ZMod b) :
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
        exact stripL _ _ (by omega) (by omega) (by omega)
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
    · have e3 : cI h (x + s) (l - y) = cI h.rot y (y + (T + u)) := by
        rw [← board_ent_eq h.rot (reach_rot hreach) (s := y) (t := (y + (T + u) : ℕ)) rfl rfl
          (by omega), ent_board_rot]
        exact (board_ent_eq h hreach (by omega) (by omega) (by omega)).symm
      rw [e3, stripR _ _ (by omega) hyb (by omega), mul_zero]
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

/-- **The identity from the items of the two end strips**: `stripL` and `stripR` of
`ordered_of_strips` hold when a positive item of the word, and one of its rotation, has gauges one
below `b` and items of width at most `b + c` in its first `b` positions. -/
theorem ordered_of_end_items [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' L L' : ℕ} {D D' : Diagram}
    (hI : ItemOf F₀ A L D) (hn : b ≤ L) (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (width : ∀ a e, IsPositiveItem (wordX D) (wordY D) a e → a < b → e < L → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' L' D') (hn' : b ≤ L')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (width' : ∀ a e, IsPositiveItem (wordX D') (wordY D') a e → a < b → e < L' → e - a ≤ b + c)
    {T x : ℕ} (hT : 0 < T) (hx : b + (c - T) ≤ x) (hxr : x + 3 * b + c < l)
    (hxT : x + b + T < l) (r : ZMod b) :
    ∑ u ∈ range (l + 1),
      ((F u ((x : ZMod b) + r) - F u (r + u)) * diffZ h b (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * diffZ h b (T + u) (x + upShift r)) = 0 :=
  ordered_of_strips h hreach periodic
    (fun _ _ hy hyb hR => strip_entry_eq_zero h.left h.span_left hI hn hU width hy hyb hR)
    (fun _ _ hy hyb hR =>
      strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' width' hy hyb hR)
    hT hx hxr hxT r

end SkewExistenceAyb.Tests
