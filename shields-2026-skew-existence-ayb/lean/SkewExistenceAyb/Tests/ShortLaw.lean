/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Chain
import SkewExistenceAyb.Tests.DStep
import SkewExistenceAyb.Tests.HeadCuts

/-!
# `eq:nested-upper-law` for a word without wider items

When no entry of reach larger than `b + c` survives, the terms of the upper law at those reaches
vanish, so the arms are read from the lists only at the grades `u <= b + c - T`: above the reach
`c` these are grades below `b`, where the paper asks the period.

**Differs from the paper's route.**  The identity is summed over all grades of the word, the long
terms vanishing, in place of being derived in the smallest domain.

* `ordered_of_short`: the identity at one start.
* `upperLaw_of_short`: `Short.UpperLaw` at threshold `c` for the differences and the turned ones.
* `upperLaw_of_below`: at threshold `0`, when no entry of reach at least `b` survives.
* `below_of_confined`: no such entry survives in a word without wider items and aligned leaves
  which is confined at the widths above `c`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **`eq:nested-upper-law` when the longer entries vanish.**  `ordered_of_ends` with the arms
read from the lists only at the grades below `b` and at
those with `u + T <= g`, where the entries of reach larger than `g` vanish. -/
theorem ordered_of_short [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    {T x g : ℕ}
    (periodic : ∀ u i, u < b ∨ u + T ≤ g → u < i → i < l →
      (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (long : ∀ y R : ℕ, g < R → cI h y (y + R) = 0)
    (hT : 0 < T) (hxl : x + T + 2 * b ≤ l) (r : ZMod b)
    (neg : ∀ u, x < u → u < x + b → cI h (x + b - u) (x + b - u + (T + u)) = 0)
    (tail : ∀ u, x + upShift r + T + u < l → l - b < x + upShift r + T + u →
      l ≤ x + b + upShift r + T + u →
      (F u ((x : ZMod b) + T + u) + F u (r + u)) * cI h (x + upShift r)
        (x + upShift r + (T + u)) = 0) :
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
  have arm_at : ∀ u i, u < b ∨ u + T ≤ g → u < i → i < l → B.arm u i = F u (i : ZMod b) := periodic
  have arm_mirror : ∀ u i j : ℕ, u < b ∨ u + T ≤ g → i + j = l + u → u < j → j < l →
      B.arm u i = -F u (j : ZMod b) := by
    intro u i j hu hij h1 h2
    rw [B.arm_skew (i := i) (j := j) (by rw [Be, Bl]; omega), arm_at u j hu h1 h2]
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
    rw [arm_at _ _ (by omega) (by omega) (by omega), arm_at _ _ (by omega) (by omega) (by omega),
      show x + b + s = x + s + b by omega, shiftb]
  have diff : ∑ u ∈ range (l + 1),
      (B.arms x T s (x + s) (x + T) u - B.arms (x + b : ℕ) T s (x + b + s) (x + b + T) u) = 0 := by
    have h1 := p x (Or.inl rfl)
    have h2 := p (x + b) (Or.inr rfl)
    rw [quad x (Or.inl rfl), add_zero] at h1
    rw [quad (x + b) (Or.inr rfl), add_zero, ← deriv, h1] at h2
    rw [sum_sub_distrib, h2, sub_self]
  refine Eq.trans (sum_congr rfl fun u _ => ?_) diff
  by_cases hbig : g < T + u
  · have zero : ∀ i j : ℤ, j - i = T + u → B.ent i j = 0 := by
      intro i j hij
      rcases le_or_gt i 0 with h0 | h0
      · exact ent_neg _ _ h0
      rcases le_or_gt (l : ℤ) j with h1 | h1
      · exact ent_far _ _ h1
      rw [ent_val i j i.toNat (i.toNat + (T + u)) (by omega) (by omega) (by omega)]
      exact long _ _ hbig
    have dz : ∀ y, diffZ h b (T + u) y = 0 := fun y => by
      unfold diffZ
      split_ifs
      · change cI h y (y + (T + u)) - cI h (y + b) (y + b + (T + u)) = 0
        rw [long _ _ hbig, long _ _ hbig, sub_self]
      · rfl
    simp only [Board.arms, Bl, Be, dz]
    rw [zero ((x : ℤ) - u) (x + T : ℕ) (by push_cast; ring),
      zero (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ) (by push_cast; ring),
      zero (x + s : ℕ) (((x + T : ℕ) : ℤ) + s - (0 : ℕ) + u) (by push_cast; ring),
      zero (x + b + s : ℕ) (((x + b + T : ℕ) : ℤ) + s - (0 : ℕ) + u) (by push_cast; ring),
      zero ((s : ℤ) - T - u) s (by ring),
      zero ((l : ℤ) - s) ((l : ℤ) - s + T + u) (by ring)]
    ring
  have col : ∀ v : ℕ, v + T ≤ g → v + s < l → B.arm v (l - s) = -F v (r + v) := by
    intro v hv this
    rw [arm_mirror v (l - s) (s + v) (by omega) (by omega) (by omega) (by omega), Nat.cast_add, sr]
  -- the two fixed terms agree at the two placements
  have fix₁ : B.arm u (l - (x + T)) * B.ent ((s : ℤ) - T - u) s
      = B.arm u (l - (x + b + T)) * B.ent ((s : ℤ) - T - u) s := by
    by_cases h0 : (s : ℤ) - T - u ≤ 0
    · rw [ent_neg _ _ h0, mul_zero, mul_zero]
    have hu : u < b := by omega
    rw [arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega) (by omega),
      arm_mirror u (l - (x + b + T)) (x + T + u + b) (by omega) (by omega) (by omega) (by omega),
        shiftb]
  have fix₂ : B.arm u (x + s) * B.ent ((l : ℤ) - s) ((l : ℤ) - s + T + u)
      = B.arm u (x + b + s) * B.ent ((l : ℤ) - s) ((l : ℤ) - s + T + u) := by
    by_cases h0 : (l : ℤ) ≤ (l : ℤ) - s + T + u
    · rw [ent_far _ _ h0, mul_zero, mul_zero]
    have hu : u < b := by omega
    rw [arm_at _ _ (by omega) (by omega) (by omega), arm_at _ _ (by omega) (by omega) (by omega),
      show x + b + s = x + s + b by omega, shiftb]
  -- the first moving term
  have first : (B.arm u (x + s) + B.arm u (l - s)) * B.ent ((x : ℤ) - u) (x + T : ℕ)
      - (B.arm u (x + b + s) + B.arm u (l - s))
          * B.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ)
      = (F u ((x : ZMod b) + r) - F u (r + u)) * diffZ h b (T + u) (x - u) := by
    have start₂ : u < x + b → B.arm u (x + b + s) = F u ((x : ZMod b) + r) := fun hu => by
      rw [arm_at _ _ (by omega) (by omega) (by omega), show x + b + s = x + s + b by omega, shiftb,
        Nat.cast_add, sr]
    rcases lt_trichotomy u x with hu | hu | hu
    · have start₁ : B.arm u (x + s) = F u ((x : ZMod b) + r) := by
        rw [arm_at _ _ (by omega) (by omega) (by omega), Nat.cast_add, sr]
      have e1 : B.ent ((x : ℤ) - u) (x + T : ℕ) = cI h (x - u) (x - u + (T + u)) := by
        rw [show x - u + (T + u) = x + T by omega]
        exact ent_val _ _ _ _ (by omega) rfl (by omega)
      have e2 : B.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ)
          = cI h (x - u + b) (x - u + b + (T + u)) := by
        rw [show x - u + b + (T + u) = x + b + T by omega]
        exact ent_val _ _ _ _ (by omega) rfl (by omega)
      rw [start₁, start₂ (by omega), col u (by omega) (by omega), e1, e2, diffZ,
        ite_eq_left (show 0 < x - u ∧ x - u + b + (T + u) < l by omega), diffE]
      ring
    · have z : diffZ h b (T + u) (x - u) = 0 := ite_eq_right (by omega)
      rw [z, mul_zero, ent_neg ((x : ℤ) - u) _ (by omega), mul_zero, zero_sub, neg_eq_zero,
        start₂ (by omega)]
      have hcol : B.arm u (l - s) = -F u (r + u) := by
        rw [arm_mirror u (l - s) (s + u) (by omega) (by omega) (by omega) (by omega), Nat.cast_add,
          sr]
      have e : (x : ZMod b) + r = r + u := by rw [hu, add_comm]
      rw [hcol, e, add_neg_cancel, zero_mul]
    · have z : diffZ h b (T + u) (x - u) = 0 := ite_eq_right (by omega)
      have z2 : B.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ) = 0 := by
        by_cases h0 : x + b ≤ u
        · exact ent_neg _ _ (by omega)
        rw [ent_val _ _ (x + b - u) (x + b - u + (T + u)) (by omega) (by push_cast; omega)
          (by omega)]
        exact neg u (by omega) (by omega)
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
      rw [e1, e2, arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega) (by
        omega),
        arm_mirror u (l - (x + b + T)) (x + T + u + b) (by omega) (by omega) (by omega) (by omega),
          shiftb,
        col u (by omega) (by omega), diffZ,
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
    · have k := tail u (by omega) (by omega) (by omega)
      rw [show x + s + (T + u) = l - y by omega] at k
      rw [arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega) (by omega),
        col u (by omega) (by omega), Nat.cast_add, Nat.cast_add]
      linear_combination -k
    have hyb' : y = b := by omega
    have end₁ : B.arm u (l - (x + T)) = -F u ((l - s : ℕ) : ZMod b) := by
      have e : ((x + T + u : ℕ) : ZMod b) = ((l - s : ℕ) : ZMod b) := by
        rw [show l - s = x + T + u + b by omega, shiftb]
      rw [arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega) (by omega), e]
    have hu : u < l - s := by omega
    have back : B.arm u (l - s) = F u ((l - s : ℕ) : ZMod b) := arm_at _ _ (by omega) hu (by omega)
    rw [end₁, back, neg_add_cancel, zero_mul]
  simp only [Board.arms, Bl, Be]
  linear_combination -first + second - fix₁ + fix₂
/-- **`eq:nested-upper-law` for a word without longer entries**, from the period `b` of the arms
at the grades below `b` and the two end cuts, at every reach above `c`: the hypothesis
`Short.UpperLaw` of the descent, for the differences and for the turned ones. -/
theorem upperLaw_of_short [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hcb : c < b) (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < b → u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (long : ∀ y R : ℕ, b + c < R → cI h y (y + R) = 0)
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l) :
    Short.UpperLaw c l b d (l + 1) F (diffZ h b) ∧
      Short.UpperLaw c l b d (l + 1) F (Short.flip l b (diffZ h b)) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  -- the longer entries of the turned word vanish
  have longR : ∀ y R : ℕ, b + c < R → cI h.rot y (y + R) = 0 := by
    intro y R hR
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    have k := Short.cI_rot h hreach (z := y) (T := R) (by omega)
    have z := long (l - y - R) R hR
    rw [show l - y - R + R = l - y by omega] at z
    rw [k]
    exact z
  have longRR : ∀ y R : ℕ, b + c < R → cI h.rot.rot y (y + R) = 0 := by
    intro y R hR
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    have k := Short.cI_rot h.rot (reach_rot hreach) (z := y) (T := R) (by omega)
    have z := longR (l - y - R) R hR
    rw [show l - y - R + R = l - y by omega] at z
    rw [k]
    exact z
  -- the cuts of the two end items, seen from both headings
  have cutQ : IsCut F₀ (l - A') := by
    have h2 : 1 ≤ A' := by omega
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have h3 := cutA'.1
    rw [span_rotate, h.span_left] at h3
    have h4 := cutA'.2
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left] at h4
    rwa [show l - 1 - (A' - 1) = l - A' by omega] at h4
  have cutP : IsCut (rotate F₀) (l - A) := by
    have h2 : 1 ≤ A := by omega
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show l - 1 - (l - A) = A - 1 by omega]
    exact cutA.2
  have castQ : ∀ X : ℕ, b ∣ X → X ≤ l → ((l - X : ℕ) : ZMod b) = c := by
    intro X hX hXl
    rw [Nat.cast_sub hXl, hlc, (ZMod.natCast_eq_zero_iff _ _).2 hX, sub_zero]
  have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
      = -(h.board 0 hreach).arm u i := by
    intro u i
    change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
      = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
    unfold armF
    split_ifs
    · rw [h.ent_rot]
    · rw [neg_zero]
  -- the unpaired entry vanishes, in either heading
  have tail₁ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → diffZ h b R z' = 0) →
      cI h z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    exact tail_zero_low h hreach hlc (fun y R _ _ hR => longR y R hR) cutQ
      (castQ A' hA' (by omega)) (by omega) (by omega) hD h1 h2 h3 h4 h5
  have tail₂ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Short.flip l b (diffZ h b) R z' = 0) →
      cI h.rot z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    refine tail_zero_low h.rot (reach_rot hreach) hlc (fun y R _ _ hR => longRR y R hR) cutP
      (castQ A hA (by omega)) (by omega) (by omega) hD h1 h2 h3 h4 fun z' a1 a2 a3 => ?_
    rw [Short.diffZ_rot h hreach, h5 z' a1 a2 a3, neg_zero]
  have castS : ∀ {D : ℕ} (hD : D ∣ b) (x : ℕ) (r : ZMod b),
      ((x + upShift r : ℕ) : ZMod D) = (x : ZMod D) + ZMod.castHom hD (ZMod D) r := by
    intro D hD x r
    rw [Nat.cast_add, Short.cast_shift hD]
  constructor
  · intro D hDb _ T x r hT hx _ hq hvan
    have hx' := hx
    unfold Short.Id at hx'
    have hxb : b ≤ x := by omega
    refine ordered_of_short h hreach (T := T) (x := x)
      (g := b + c) (fun u i hu => periodic u i (by omega)) long (by omega) hx'.2 r
      (fun u a1 _ => by
        have := long (x + b - u) (T + u) (by omega)
        exact this) fun u a1 a2 a3 => ?_
    have sb := Short.upShift_le r
    have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
    rw [tail₁ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
      (fun z' _ _ hz => hvan _ _ (by omega) hz), mul_zero]
  · intro D hDb _ T x r hT hx _ hq hvan
    have hx' := hx
    unfold Short.Id at hx'
    have hxb : b ≤ x := by omega
    have key := ordered_of_short (F := fun u r => -F u r) h.rot (reach_rot hreach)
      (T := T) (x := x) (g := b + c)
      (fun u i hu hui hil => by rw [rarm, periodic u i (by omega) hui hil]) longR (by omega)
      hx'.2 r (fun u a1 _ => longR (x + b - u) (T + u) (by omega)) fun u a1 a2 a3 => by
        have sb := Short.upShift_le r
        have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
        rw [tail₂ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
          (fun z' _ _ hz => hvan _ _ (by omega) hz), mul_zero]
    refine Eq.trans (sum_congr rfl fun u _ => ?_) key
    rw [Short.diffZ_rot h hreach, Short.diffZ_rot h hreach]
    ring

/-- **`eq:nested-upper-law` at every positive reach**, when no entry of reach at least `b`
survives: from the period `b` of the arms at the grades below `b` and the two end cuts. -/
theorem upperLaw_of_below [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hcb : c < b) (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < b → u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (long : ∀ y R : ℕ, b ≤ R → cI h y (y + R) = 0)
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l) :
    Short.UpperLaw 0 l b d (l + 1) F (diffZ h b) ∧
      Short.UpperLaw 0 l b d (l + 1) F (Short.flip l b (diffZ h b)) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  -- the longer entries of the turned word vanish
  have longR : ∀ y R : ℕ, b ≤ R → cI h.rot y (y + R) = 0 := by
    intro y R hR
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    have k := Short.cI_rot h hreach (z := y) (T := R) (by omega)
    have z := long (l - y - R) R hR
    rw [show l - y - R + R = l - y by omega] at z
    rw [k]
    exact z
  have longRR : ∀ y R : ℕ, b ≤ R → cI h.rot.rot y (y + R) = 0 := by
    intro y R hR
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    have k := Short.cI_rot h.rot (reach_rot hreach) (z := y) (T := R) (by omega)
    have z := longR (l - y - R) R hR
    rw [show l - y - R + R = l - y by omega] at z
    rw [k]
    exact z
  -- the cuts of the two end items, seen from both headings
  have cutQ : IsCut F₀ (l - A') := by
    have h2 : 1 ≤ A' := by omega
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have h3 := cutA'.1
    rw [span_rotate, h.span_left] at h3
    have h4 := cutA'.2
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left] at h4
    rwa [show l - 1 - (A' - 1) = l - A' by omega] at h4
  have cutP : IsCut (rotate F₀) (l - A) := by
    have h2 : 1 ≤ A := by omega
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show l - 1 - (l - A) = A - 1 by omega]
    exact cutA.2
  have castQ : ∀ X : ℕ, b ∣ X → X ≤ l → ((l - X : ℕ) : ZMod b) = c := by
    intro X hX hXl
    rw [Nat.cast_sub hXl, hlc, (ZMod.natCast_eq_zero_iff _ _).2 hX, sub_zero]
  have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
      = -(h.board 0 hreach).arm u i := by
    intro u i
    change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
      = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
    unfold armF
    split_ifs
    · rw [h.ent_rot]
    · rw [neg_zero]
  -- the unpaired entry vanishes, in either heading
  have tail₁ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → diffZ h b R z' = 0) →
      cI h z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    exact tail_zero_low h hreach hlc (fun y R _ _ hR => longR y R (by omega)) cutQ
      (castQ A' hA' (by omega)) (by omega) (by omega) hD h1 h2 h3 h4 h5
  have tail₂ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Short.flip l b (diffZ h b) R z' = 0) →
      cI h.rot z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    refine tail_zero_low h.rot (reach_rot hreach) hlc (fun y R _ _ hR => longRR y R (by omega)) cutP
      (castQ A hA (by omega)) (by omega) (by omega) hD h1 h2 h3 h4 fun z' a1 a2 a3 => ?_
    rw [Short.diffZ_rot h hreach, h5 z' a1 a2 a3, neg_zero]
  have castS : ∀ {D : ℕ} (hD : D ∣ b) (x : ℕ) (r : ZMod b),
      ((x + upShift r : ℕ) : ZMod D) = (x : ZMod D) + ZMod.castHom hD (ZMod D) r := by
    intro D hD x r
    rw [Nat.cast_add, Short.cast_shift hD]
  constructor
  · intro D hDb _ T x r hT hx _ hq hvan
    have hx' := hx
    unfold Short.Id at hx'
    have hxb : b ≤ x := by omega
    refine ordered_of_short h hreach (T := T) (x := x)
      (g := b - 1) (fun u i hu => periodic u i (by omega)) (fun y R hR => long y R (by omega)) (by
        omega) hx'.2 r
      (fun u a1 _ => by
        have := long (x + b - u) (T + u) (by omega)
        exact this) fun u a1 a2 a3 => ?_
    have sb := Short.upShift_le r
    have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
    rw [tail₁ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
      (fun z' _ _ hz => hvan _ _ (by omega) hz), mul_zero]
  · intro D hDb _ T x r hT hx _ hq hvan
    have hx' := hx
    unfold Short.Id at hx'
    have hxb : b ≤ x := by omega
    have key := ordered_of_short (F := fun u r => -F u r) h.rot (reach_rot hreach)
      (T := T) (x := x) (g := b - 1)
      (fun u i hu hui hil => by rw [rarm, periodic u i (by omega) hui hil])
      (fun y R hR => longR y R (by omega)) (by omega)
      hx'.2 r (fun u a1 _ => longR (x + b - u) (T + u) (by omega)) fun u a1 a2 a3 => by
        have sb := Short.upShift_le r
        have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
        rw [tail₂ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
          (fun z' _ _ hz => hvan _ _ (by omega) hz), mul_zero]
    refine Eq.trans (sum_congr rfl fun u _ => ?_) key
    rw [Short.diffZ_rot h hreach, Short.diffZ_rot h hreach]
    ring

/-- **No entry of reach at least `b` survives** in a word cut at both ends whose items have width
at most `b + c`, none an aligned leaf, once it is confined at the widths above `c`: an item of
width at least `b` contains a separation of a head. -/
theorem below_of_confined [NeZero b] (h : Coequal F₀ G l)
    (conf : ∀ w, c < w → ConfinedAt h b c w) (hcb : c < b) (hlc : (l : ZMod b) = c)
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (narrow : ∀ a w, IsPositiveItem (wordX F₀) (wordY F₀) a (a + w) → a + w < l →
      w ≤ b + c ∧ (b ∣ a → w ≠ b + c))
    (y R : ℕ) (bR : b ≤ R) : cI h y (y + R) = 0 := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  by_cases h4 : l ≤ y + R
  · unfold cI
    rw [show l - (y + R) = 0 by omega]
    exact ent_cM_col_zero _ _ _
  rcases Nat.eq_zero_or_pos y with y0 | y0
  · subst y0
    exact ent_cM_row_zero _ _ _
  by_contra ne
  obtain ⟨a, e, au, ve, pos, el⟩ := exists_item_of_cM_ne_zero h.left h.span_left
    (u := y) (v := y + R) y0 (by omega) (by omega) ne
  have ae := pos.lt
  have el' : e < l := h.span_left ▸ el
  obtain ⟨E, hE⟩ := exists_itemOf h.left pos el
  have pos' : IsPositiveItem (wordX F₀) (wordY F₀) a (a + (e - a)) := by
    rwa [show a + (e - a) = e by omega]
  have n := narrow a (e - a) pos' (by omega)
  have cross := (item_no_crossing h hcb hlc cutA cutA' hA hA' hbA hbA' (by omega) (by omega) hE
    (by omega) n.1 (conf _ (by omega)) n.2).1
  -- the first separation after `a`
  have split := Nat.div_add_mod a b
  have ml := Nat.mod_lt a hb0
  have e0 : (a / b + 1) * b = b * (a / b) + b := by rw [Nat.add_mul, one_mul, Nat.mul_comm]
  have bR' : b ≤ e - a := by omega
  have le : a ≤ (a / b + 1) * b - 1 := by omega
  have lt : (a / b + 1) * b - 1 < a + (e - a) := by omega
  exact cross (a / b + 1) le lt (Nat.succ_pos _)

end SkewExistenceAyb.Tests
