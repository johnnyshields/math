/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Cuts

/-!
# `eq:nested-intervals` without assumed cuts

At a start near the closing end one entry of the first placement has no partner.  It crosses the
closing position `l - b`, and its translates by multiples of `b` cross an actual cut at the offset
of the end item.  So it vanishes as soon as the differences vanish along the translates, which the
descent has already proved where it needs it.  No cut beyond those of the end items is assumed.

* `ordered_of_tail`, `tail_zero`: the identity, and the vanishing of the unpaired entry.
* `compared_tail`, `confined_tail`: the descent and the growth with this identity.
* `upper_chain_of_end_items`: `eq:nested-intervals` for `c < d`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d N A A' L L' n w Tm : ℕ} {F₀ G D E : Diagram} {F : ℕ → ZMod b → HField}

/-- **`eq:nested-upper-law` given the unpaired entries.**  `tail`: the entries of the first
placement past the closing position `l - b` with no partner contribute nothing. -/
theorem ordered_of_tail [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0)
    {T x : ℕ} (hT : 0 < T) (hx : b + (c - T) ≤ x) (hxl : x + T + 2 * b ≤ l) (r : ZMod b)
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
    · have k := tail u (by omega) (by omega) (by omega)
      rw [show x + s + (T + u) = l - y by omega] at k
      rw [arm_mirror u (l - (x + T)) (x + T + u) (by omega) (by omega) (by omega),
        col u (by omega), Nat.cast_add, Nat.cast_add]
      linear_combination -k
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

/-- **The unpaired entry vanishes**: it crosses `l - b`, its translates by multiples of `b` down
to the cut at `C` have the same entry when the differences along them vanish, and the last one
crosses the cut. -/
lemma tail_zero [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    {C : ℕ} (cut : IsCut F₀ C) (hC : (C : ZMod b) = c) (hC1 : 2 * b + 2 * c ≤ C)
    (hC2 : C + b ≤ l) {D : ℕ} (hD : D ∣ b) {z R : ℕ} (hz : z + b ≤ l) (h1 : l - b < z + R)
    (h2 : z + R < l) (hp : (z : ZMod D) ≠ 0)
    (zero : ∀ z', b + c ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → diffZ h b R z' = 0) :
    cI h z (z + R) = 0 := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  by_cases hR : b + c < R
  · have k := stripR (l - z - R) R (by omega) (by omega) hR
    rw [Short.cI_rot h hreach (by omega), show l - (l - z - R) - R = z by omega,
      show l - (l - z - R) = z + R by omega] at k
    exact k
  have hdvd : b ∣ l - b - C := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hlc, hC, ZMod.natCast_self, sub_zero,
      sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have step : ∀ j, j ≤ k → cI h z (z + R) = cI h (z - j * b) (z - j * b + R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjk : j * b + b ≤ b * k := by
        rw [← Nat.succ_mul, Nat.mul_comm b k]
        exact Nat.mul_le_mul_right b hj
      rw [ih (by omega), Nat.succ_mul]
      set z' := z - (j * b + b) with hz'
      have e : z - j * b = z' + b := by omega
      have hp' : (z' : ZMod D) ≠ 0 := by
        have eb : (b : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hD
        have ez : z = z' + (j + 1) * b := by rw [Nat.succ_mul]; omega
        intro h0
        refine hp ?_
        rw [ez, Nat.cast_add, Nat.cast_mul, eb, mul_zero, add_zero, h0]
      have k0 := zero z' (by omega) (by omega) hp'
      rw [Short.diffZ_valid h (show Short.Valid l b R z' by unfold Short.Valid; omega)] at k0
      rw [e]
      exact (sub_eq_zero.1 k0).symm
  have hkb : k * b = l - b - C := by rw [Nat.mul_comm]; omega
  rw [step k le_rfl, hkb]
  exact cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)

namespace Short

variable {d U θ : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {B : ZMod d → 𝕜}
  {F : ℕ → ZMod b → 𝕜} {Δ : ℕ → ℕ → 𝕜}

/-- The identity at the starts with `x + 3b + c < l`. -/
def OrderedLow (θ : ℕ) {D : ℕ} (hDb : D ∣ b) (l c U : ℕ) (F : ℕ → ZMod b → 𝕜)
    (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ (T x : ℕ) (r : ZMod b), θ < T → Id l b c T x → x + 3 * b + c < l → (x : ZMod D) ≠ 0 →
    (x : ZMod D) + ZMod.castHom hDb (ZMod D) r ≠ 0 →
    ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0

/-- The identity at any start of `Id`, once the differences vanish at the private starts of the
higher reaches, and either the leading multiplier of the unpaired entry vanishes or the difference
does at the private translates. -/
def OrderedStep {d : ℕ} (θ : ℕ) (hdb : d ∣ b) (l c U : ℕ) (B : ZMod d → 𝕜)
    (F : ℕ → ZMod b → 𝕜) (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ (T x : ℕ) (r : ZMod b), θ < T → T < b → Id l b c T x → (x : ZMod d) ≠ 0 →
    (x : ZMod d) + ZMod.castHom hdb (ZMod d) r ≠ 0 →
    (∀ R z : ℕ, T < R → (z : ZMod d) ≠ 0 → Δ R z = 0) →
    (B ((x : ZMod d) + T) + B (ZMod.castHom hdb (ZMod d) r) = 0 ∨
      ∀ z : ℕ, b + c ≤ z → z + b ≤ x + upShift r → (z : ZMod d) ≠ 0 → Δ T z = 0) →
    ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0

/-- **The descent with the identity only where it can be proved**: unconditionally at starts
with `x + 3b + c < l` (`low₁`, `low₂`), and elsewhere once the unpaired entries are known to
vanish (`step₁`, `step₂`). -/
theorem compared_tail [NeZero d] [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c)
    (hdb' : d < b) (hU : 0 < U) (hlc : (l : ZMod b) = c) (hl : 8 * b + 2 * c ≤ l)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (low₁ : OrderedLow (c % d) hdb l c U F Δ) (low₂ : OrderedLow (c % d) hdb l c U F (flip l b Δ))
    (step₁ : OrderedStep (c % d) hdb l c U B F Δ)
    (step₂ : OrderedStep (c % d) hdb l c U B F (flip l b Δ))
    (hZ : Line (c % d) c l b B Δ) (rep : Represented (c % d) l b c b Δ)
    (long : ∀ T, b ≤ T → CompAt d c Δ T)
    (E : ℕ → ℕ → 𝕜) (hE : ∀ T y, Valid l b T y → Δ T y = E T y - E T (y + b))
    (twin : ∀ T, c % d < T → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ b + (c - T) ≤ y ∧ y + k * b + T + (b + (c - T)) ≤ l ∧ (y : ZMod d) = c ∧
        E T y = E T (y + k * b))
    (T : ℕ) (hT : c % d < T) : CompAt d c Δ T := by
  rcases lt_or_ge 1 d with hd1 | hd1
  swap
  · have : d = 1 := le_antisymm hd1 (Nat.pos_of_ne_zero (NeZero.ne d))
    subst this
    exact fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hn : b - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hlarge : b ≤ T
    · exact long T hlarge
    have hTb : T < b := by omega
    have ih : ∀ T', T < T' → CompAt d c Δ T' := fun T' h' =>
      IH (b - T') (by omega) T' (by omega) rfl
    have ih' : ∀ T', T < T' → CompAt d c (flip l b Δ) T' := fun T' h' =>
      (ih T' h').flip hdb hlc
    have τlift : ∀ q : ZMod d, ((upShift (q.val : ZMod b) : ℕ) : ZMod d) = q := by
      intro q
      have e : ((upShift (q.val : ZMod b) : ℕ) : ZMod b) = ((q.val : ℕ) : ZMod b) :=
        cast_upShift _
      rw [cast_of_cast hdb e, ZMod.natCast_zmod_val]
    have rep' := rep.flip hb0 hlc
    set low : ℕ → Prop := fun y => Inner l b c T y ∧ 2 * y + T + b ≤ l with hlow
    -- two private endpoints at a movable start
    have data : ∀ Γ : ℕ → ℕ → 𝕜, OrderedLow (c % d) hdb l c U F Γ → Line (c % d) c l b B Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        ∀ x, low x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
        (x : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧ (c : ZMod d) ≠ 0 ∧
          B c = -B 0 ∧ B c ≠ 0 ∧ B ((c : ZMod d) - T - x) = B x ∧
          ∀ y, Inner l b c T y → y + 3 * b + c < l → (y : ZMod d) = c →
            Γ T (y + d) = Γ T y := by
      intro Γ hOΓ hZΓ suppΓ ihΓ x lx hne hp hq
      have mirror : ∀ y : ℕ, B ((y : ZMod d) + T) = -B ((c : ZMod d) - T - y) := by
        intro y
        rw [← L.refl]
        congr 1
        ring
      have first : ∀ (y u : ℕ), (y : ZMod d) + T ≠ c → 0 < u → Γ (T + u) (y - u) = 0 := by
        intro y u hy hu0
        by_contra h0
        have hv := (suppΓ _ _ h0).1
        refine h0 ((ihΓ _ (by omega)).zero _ (Or.inr ?_))
        rw [Nat.cast_sub (by omega), Nat.cast_add]
        exact fun h => hy (by linear_combination h)
      have hP : LowData B (c : ZMod d) ((c : ZMod d) - T) (fun y : ℕ => (y : ZMod d))
          (fun y q => y + upShift (q.val : ZMod b))
          (fun y => Id l b c T y ∧ y + 3 * b + c < l) low (fun y => Γ T y) := by
        refine ⟨fun y h => ⟨h.1.id, by have := h.2; omega⟩, fun y q h => ⟨?_, ?_⟩, L.refl, fun y
            hy hp hq => ?_,
          fun y q hy hp hq hpq => ?_⟩
        · rw [Nat.cast_add, τlift]
        · have := upShift_le (q.val : ZMod b)
          have h1 := h.1
          have h2 := h.2
          unfold Inner at h1
          unfold Id
          exact ⟨by omega, by omega⟩
        · have h1 := hy.1
          unfold Id at h1
          exact hZΓ T y hT hTb ihΓ (by omega) h1.2 hp fun e => hq (by linear_combination -e)
        · have hyq : (y : ZMod d) + T ≠ c := fun e => hq (by linear_combination -e)
          have hε : ZMod.castHom hdb (ZMod d) (q.val : ZMod b) = q := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          have h0 := reduce L hU ihΓ y (q.val : ZMod b) (by rwa [hε])
            (hOΓ T y _ hT hy.1 hy.2 hp (by rwa [hε])) (fun u h1 => first y u hyq h1)
          rw [hε, mirror] at h0
          linear_combination h0
      have hact : Active ((c : ZMod d) - (T : ZMod d)) (fun y : ℕ => (y : ZMod d))
          (fun y => Id l b c T y ∧ y + 3 * b + c < l) (fun y => Γ T y) x :=
        ⟨⟨lx.1.id, by have := lx.2; omega⟩, hne, hp, hq⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP.exceptional L.least lx hact
      have hsec := hP.second_level hact
      refine ⟨h1, h2, h3, h4, h5, hsec, fun y hyI hyb hy => ?_⟩
      have εd : ZMod.castHom hdb (ZMod d) (d : ZMod b) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      have sd : upShift (d : ZMod b) = d := upShift_natCast (by omega) hdb'.le
      have hy0 : (y : ZMod d) ≠ 0 := by rwa [hy]
      have hyc : (y : ZMod d) + T ≠ c := by
        intro h
        exact hq (by linear_combination (-1 : ZMod d) * h + hy - h1)
      have h0 := reduce L hU ihΓ y (d : ZMod b) (by rwa [εd, add_zero])
        (hOΓ T y _ hT hyI.id hyb hy0 (by rwa [εd, add_zero])) (fun u a1 => first y u hyc a1)
      have hsec' : B ((c : ZMod d) - T - y) = B y := by
        have e : (y : ZMod d) = (x : ZMod d) := by rw [hy, h1]
        rw [e]
        exact hsec
      rw [εd, add_zero, mirror, hsec', sd, hy] at h0
      have h6 : (B c - B 0) * (Γ T y - Γ T (y + d)) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 h6 with h7 | h7
      · rw [h4, sub_eq_zero, neg_eq_self] at h7
        exact absurd (by rw [h4, h7, neg_zero]) h5
      · exact (sub_eq_zero.1 h7).symm
    -- an active movable start forces a nonzero constant difference on the progression
    have kill : ∀ Γ Γ' : ℕ → ℕ → 𝕜, OrderedLow (c % d) hdb l c U F Γ → Line (c % d) c l b B Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        OrderedLow (c % d) hdb l c U F Γ' → Line (c % d) c l b B Γ' →
        (∀ T y, Γ' T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ' T') →
        (∀ y, Valid l b T y → Γ' T (l - b - T - y) = Γ T y) →
        ∀ x, low x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
        2 * (c % d) = d ∧ (T : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧
          ∀ y, Inner l b c T y → y + 3 * b + c < l → (y : ZMod d) = c → Γ T y = Γ T x := by
      intro Γ Γ' hO1 hZ1 supp1 ih1 hO2 hZ2 supp2 ih2 turn x lx hne hp hq
      obtain ⟨h1, h2, h3, h4, h5, -, step⟩ := data Γ hO1 hZ1 supp1 ih1 x lx hne hp hq
      have const : ∀ n z, Inner l b c T z → Inner l b c T (z + n * d) →
          z + n * d + 3 * b + c < l → (z : ZMod d) = c → Γ T (z + n * d) = Γ T z := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          intro z hz1 hz2 hzb hzc
          have hz3 : Inner l b c T (z + n * d) := by
            rw [Nat.succ_mul] at hz2
            unfold Inner at hz1 hz2 ⊢
            omega
          have hzc' : ((z + n * d : ℕ) : ZMod d) = c := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hzc]
          rw [Nat.succ_mul] at hzb
          rw [Nat.succ_mul, ← Nat.add_assoc, step _ hz3 (by omega) hzc',
            ihn z hz1 hz3 (by omega) hzc]
      have conn : ∀ p q, Inner l b c T p → Inner l b c T q → q + 3 * b + c < l →
          (p : ZMod d) = c → (q : ZMod d) = c → p ≤ q → Γ T q = Γ T p := by
        intro p q hp hq hqb hpc hqc hpq
        have e : (p : ZMod d) = q := by rw [hpc, hqc]
        obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hpq).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e)
        have hq' : q = p + n * d := by rw [mul_comm]; omega
        rw [hq'] at hq hqb ⊢
        exact const n p hp hq hqb hpc
      have xb : x + 3 * b + c < l := by
        have := lx.2
        omega
      have all : ∀ y, Inner l b c T y → y + 3 * b + c < l → (y : ZMod d) = c →
          Γ T y = Γ T x := by
        intro y hy hyb hyc
        rcases le_total x y with h | h
        · exact conn x y lx.1 hy hyb h1 hyc h
        · exact (conn y x hy lx.1 xb hyc h1 h).symm
      have hρ : 2 * (c % d) = d := by
        have hc : ((c % d : ℕ) : ZMod d) = c := ZMod.natCast_mod c d
        have h2' : ((2 * (c % d) : ℕ) : ZMod d) = 0 := by
          rw [Nat.cast_mul, hc, Nat.cast_two, two_mul]
          exact h2
        have h3' : c % d ≠ 0 := fun e => h3 (by rw [← hc, e, Nat.cast_zero])
        obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h2'
        have hlt := Nat.mod_lt c (show 0 < d by omega)
        have : m < 2 := by
          by_contra h
          have : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega)
          omega
        interval_cases m <;> omega
      refine ⟨hρ, ?_, h2, all⟩
      -- the turned family at a start near the middle
      have xI := lx.1
      have xlow := lx.2
      set k := (l - b - T - 2 * x + 2 * d - 1) / (2 * d) with hk
      have dk := Nat.div_add_mod (l - b - T - 2 * x + 2 * d - 1) (2 * d)
      have mk := Nat.mod_lt (l - b - T - 2 * x + 2 * d - 1) (show 0 < 2 * d by omega)
      rw [← hk, Nat.mul_assoc] at dk
      set w := x + d * k with hw
      have wI : Inner l b c T w := by
        unfold Inner at xI ⊢
        omega
      have wc : (w : ZMod d) = c := by
        rw [hw, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, h1]
      have wv := wI.valid hb0
      have fw : low (l - b - T - w) := by
        refine ⟨inner_flip wI, ?_⟩
        unfold Inner at wI
        omega
      have e := cast_flip hdb hlc wv
      rw [wc] at e
      have g := (data Γ' hO2 hZ2 supp2 ih2 _ fw
        (by rw [turn w wv, all w wI (by omega) wc]; exact hne)
        (by
          rw [e]
          intro h
          exact hq (by rw [h1]; linear_combination h))
        (by
          rw [e]
          intro h
          exact h3 (by linear_combination h))).1
      rw [e] at g
      linear_combination -g - h2
    have low_or : ∀ z, Inner l b c T z → low z ∨ low (l - b - T - z) := by
      intro z hz
      by_cases h : 2 * z + T + b ≤ l
      · exact Or.inl ⟨hz, h⟩
      refine Or.inr ⟨inner_flip hz, ?_⟩
      unfold Inner at hz
      omega
    have suppf : ∀ T y, flip l b Δ T y ≠ 0 → Valid l b T y := fun _ _ => flip_supp
    have turn1 : ∀ y, Valid l b T y → flip l b Δ T (l - b - T - y) = Δ T y := fun y hy =>
      flip_flip hy
    have turn2 : ∀ y, Valid l b T y → Δ T (l - b - T - y) = flip l b Δ T y := fun y hy =>
      (flip_valid hy).symm
    have hZ' := hZ.flip (hdb := hdb) hlc hb0 supp
    -- the two private endpoints vanish
    have two : ∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Δ T y = 0 := by
      intro y hy0 hyc
      by_contra hne0
      obtain ⟨z, hz, hzb, hzne⟩ := rep T y hT hTb.le (supp _ _ hne0) hne0
      have hzd : (z : ZMod d) = y := cast_of_cast hdb hzb
      have zv := hz.valid hb0
      have hp : (z : ZMod d) ≠ 0 := by rwa [hzd]
      have hq : (c : ZMod d) - T - z ≠ 0 := by
        rw [hzd]
        exact fun e => hyc (by linear_combination -e)
      have prog : 2 * (c % d) = d ∧ (T : ZMod d) = c ∧ ∃ δ : 𝕜, δ ≠ 0 ∧
          ∀ y, Inner l b c T y → (y : ZMod d) = c → Δ T y = δ := by
        have glue : ∀ (Γ Γ' : ℕ → ℕ → 𝕜) (δ : 𝕜), (c : ZMod d) + c = 0 → (T : ZMod d) = c →
            (∀ y, Valid l b T y → Γ' T (l - b - T - y) = Γ T y) →
            (∀ y, Inner l b c T y → y + 3 * b + c < l → (y : ZMod d) = c → Γ T y = δ) →
            (∀ y, Inner l b c T y → y + 3 * b + c < l → (y : ZMod d) = c → Γ' T y = δ) →
            ∀ y, Inner l b c T y → (y : ZMod d) = c → Γ T y = δ := by
          intro Γ Γ' δ a3 a2 turn g g' y hy hyc
          by_cases h : y + 3 * b + c < l
          · exact g y hy h hyc
          have yv := hy.valid hb0
          rw [← turn y yv]
          refine g' _ (inner_flip hy) ?_ ?_
          · have := hy.1
            have := hy.2
            omega
          rw [cast_flip hdb hlc yv, hyc, a2]
          linear_combination -a3
        -- from one active movable start, both families are constant
        have run : ∀ Γ Γ' : ℕ → ℕ → 𝕜, OrderedLow (c % d) hdb l c U F Γ →
            Line (c % d) c l b B Γ → (∀ T y, Γ T y ≠ 0 → Valid l b T y) →
            (∀ T', T < T' → CompAt d c Γ T') → OrderedLow (c % d) hdb l c U F Γ' →
            Line (c % d) c l b B Γ' → (∀ T y, Γ' T y ≠ 0 → Valid l b T y) →
            (∀ T', T < T' → CompAt d c Γ' T') →
            (∀ y, Valid l b T y → Γ' T (l - b - T - y) = Γ T y) →
            (∀ y, Valid l b T y → Γ T (l - b - T - y) = Γ' T y) →
            ∀ x, low x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
            2 * (c % d) = d ∧ (T : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧
              (∀ y, Inner l b c T y → (y : ZMod d) = c → Γ T y = Γ T x) ∧
              (∀ y, Inner l b c T y → (y : ZMod d) = c → Γ' T y = Γ T x) := by
          intro Γ Γ' o1 z1 s1 i1 o2 z2 s2 i2 t12 t21 x lx hne hp hq
          obtain ⟨a1, a2, a3, a4⟩ :=
            kill Γ Γ' o1 z1 s1 i1 o2 z2 s2 i2 t12 x lx hne hp hq
          -- an active start of the other family near the closing end of the first
          have xI := lx.1
          have xlow := lx.2
          set k := (l - b - T - 2 * x + 2 * d - 1) / (2 * d) with hk
          have dk := Nat.div_add_mod (l - b - T - 2 * x + 2 * d - 1) (2 * d)
          have mk := Nat.mod_lt (l - b - T - 2 * x + 2 * d - 1) (show 0 < 2 * d by omega)
          rw [← hk, Nat.mul_assoc] at dk
          set w := x + d * k with hw
          have wI : Inner l b c T w := by
            unfold Inner at xI ⊢
            omega
          have xc : (x : ZMod d) = c := (data Γ o1 z1 s1 i1 x lx hne hp hq).1
          have wc : (w : ZMod d) = c := by
            rw [hw, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, xc]
          have wv := wI.valid hb0
          have fw : low (l - b - T - w) := by
            refine ⟨inner_flip wI, ?_⟩
            unfold Inner at wI
            omega
          have e := cast_flip hdb hlc wv
          rw [wc] at e
          have gw : Γ' T (l - b - T - w) = Γ T x := by
            rw [t12 w wv]
            exact a4 w wI (by omega) wc
          obtain ⟨-, -, -, b4⟩ := kill Γ' Γ o2 z2 s2 i2 o1 z1 s1 i1 t21 _ fw
            (by rw [gw]; exact hne)
            (by
              rw [e]
              intro h
              exact hq (by rw [xc]; linear_combination h))
            (by
              rw [e, a2]
              intro h
              refine hp ?_
              rw [xc]
              linear_combination h)
          have c4 : ∀ y, Inner l b c T y → y + 3 * b + c < l → (y : ZMod d) = c →
              Γ' T y = Γ T x := fun y h1 h2 h3 => (b4 y h1 h2 h3).trans gw
          exact ⟨a1, a2, a3, glue Γ Γ' _ a3 a2 t12 a4 c4,
            glue Γ' Γ _ a3 a2 t21 c4 a4⟩
        rcases low_or z hz with lz | lz
        · obtain ⟨a1, a2, -, a4, -⟩ := run Δ (flip l b Δ) low₁ hZ supp ih low₂ hZ' suppf ih'
            turn1 turn2 z lz hzne hp hq
          exact ⟨a1, a2, _, hzne, a4⟩
        · have e := cast_flip hdb hlc zv
          have hne' : flip l b Δ T (l - b - T - z) ≠ 0 := by rwa [turn1 z zv]
          have hp' : ((l - b - T - z : ℕ) : ZMod d) ≠ 0 := by
            rw [e]; exact hq
          have hq' : (c : ZMod d) - T - ((l - b - T - z : ℕ) : ZMod d) ≠ 0 := by
            rw [e]; intro h; exact hp (by linear_combination h)
          obtain ⟨a1, a2, -, -, a5⟩ := run (flip l b Δ) Δ low₂ hZ' suppf ih' low₁ hZ supp ih
            turn2 turn1 _ lz hne' hp' hq'
          exact ⟨a1, a2, _, hne', a5⟩
      obtain ⟨hρ, hTc, δ, hδ, all⟩ := prog
      obtain ⟨y0, k, hk0, hy0m, hyl, hyc0, hEq⟩ := twin T hT hTb hρ hTc
      have tele : ∀ j, j ≤ k → E T (y0 + j * b) = E T y0 - j * δ := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          intro hj
          have hjk : j * b + b ≤ k * b := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right b hj
          have hI : Inner l b c T (y0 + j * b) := by
            unfold Inner
            omega
          have hc' : ((y0 + j * b : ℕ) : ZMod d) = c := by
            have eb : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
            rw [Nat.cast_add, Nat.cast_mul, eb, mul_zero, add_zero, hyc0]
          have h := hE T _ (hI.valid hb0)
          rw [all _ hI hc', ihj (by omega)] at h
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
          linear_combination h
      have h := tele k le_rfl
      rw [← hEq] at h
      have : (k : 𝕜) * δ = 0 := by linear_combination h
      exact hδ ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hk0.ne'))
    have two' : ∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → flip l b Δ T y = 0 := by
      intro y hy0 hyc
      by_contra hne
      have hv := flip_supp hne
      rw [flip_valid hv] at hne
      have e := cast_flip hdb hlc hv
      refine hne (two _ ?_ ?_) <;> rw [e]
      · exact fun h => hyc (by linear_combination -h)
      · exact fun h => hy0 (by linear_combination -h)
    -- the mixed tests, by induction on the start
    have mixedAll : ∀ Γ : ℕ → ℕ → 𝕜, OrderedStep (c % d) hdb l c U B F Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        (∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Γ T y = 0) →
        ∀ x, Id l b c T x → (x : ZMod d) ≠ 0 → (x : ZMod d) + T = c → Γ T x = 0 := by
      intro Γ hstep suppΓ ihΓ twoΓ x
      induction x using Nat.strong_induction_on with
      | _ x IH =>
        intro hx hp hend
        refine mixed_short L hU suppΓ ihΓ twoΓ x hp hend fun r hr => ?_
        refine hstep T x r hT hTb hx hp hr
          (fun R z hR hz => (ihΓ R hR).zero z (Or.inl hz)) ?_
        by_cases hr0 : ZMod.castHom hdb (ZMod d) r = 0
        · refine Or.inl ?_
          have e : (x : ZMod d) + T = (c : ZMod d) - 0 := by rw [hend, sub_zero]
          rw [hr0, e, L.refl, neg_add_cancel]
        refine Or.inr fun z hz1 hz2 hz => ?_
        have sb : upShift r ≠ b := by
          intro h
          refine hr0 ?_
          rw [← cast_shift hdb, h]
          exact (ZMod.natCast_eq_zero_iff _ _).2 hdb
        have sle := upShift_le r
        by_cases hzc : (z : ZMod d) + T = c
        · refine IH z (by omega) ?_ hz hzc
          unfold Id at hx ⊢
          omega
        · exact twoΓ z hz hzc
    have mix1 := mixedAll Δ step₁ supp ih two
    have mix2 := mixedAll (flip l b Δ) step₂ suppf ih' two'
    intro y hne
    obtain ⟨x, hx, hxb, hxne⟩ := rep T y hT hTb.le (supp _ _ hne) hne
    have hxd : (x : ZMod d) = y := cast_of_cast hdb hxb
    have xv := hx.valid hb0
    rw [← hxd]
    by_cases h1 : (x : ZMod d) = 0
    · refine ⟨h1, ?_⟩
      by_contra h2
      have e := cast_flip hdb hlc xv
      refine hxne ?_
      rw [← flip_flip (Δ := Δ) xv]
      refine mix2 _ (inner_flip hx).id ?_ ?_ <;> rw [e]
      · exact fun h => h2 (by linear_combination -h - h1)
      · rw [h1]; ring
    · exfalso
      by_cases h2 : (x : ZMod d) + T = c
      · exact hxne (mix1 x hx.id h1 h2)
      · exact hxne (two x h1 h2)

/-- **`eq:nested-intervals`** from the comparison at `d` above `c mod d` and the identity. -/
theorem confined_tail [NeZero b] {hdb : d ∣ b} (hbU : b ≤ U) (hlc : (l : ZMod b) = c)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    {m : ℕ} (hO : ∀ {D : ℕ} (hDb : D ∣ b), c % d ≤ c % D →
      (∀ T y, c % D < T → Δ T y ≠ 0 → (y : ZMod D) = 0 ∧ (T : ZMod D) = c) →
      Ordered (c % D) hDb l m U F Δ ∧ Ordered (c % D) hDb l m U F (flip l b Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (base : ∀ T, c % d < T → CompAt d c Δ T)
    (big : ∀ T y, Δ T y ≠ 0 → T ≤ Tm) (rep : Represented (c % d) l b m Tm Δ)
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T y, c % d < T → Δ T y ≠ 0 →
      (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
        (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hD with
  | base => exact fun T y hT hne => Or.inr ⟨hT, hdb, base T hT y hne⟩
  | @succ D E hD s ih =>
    obtain ⟨hdD, hDb⟩ := hD.dvd (hdb := hdb)
    have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDb hb0
    have hE0 : 0 < E := Nat.pos_of_dvd_of_pos s.dvd_right hb0
    have hDleb : D ≤ b := Nat.le_of_dvd hb0 hDb
    set τ := c % D with hτ
    have hτc : ((τ : ℕ) : ZMod D) = c := by rw [hτ, ZMod.natCast_mod]
    have hdτ : c % d ≤ τ := by
      rw [hτ, ← Nat.mod_mod_of_dvd c hdD]
      exact Nat.mod_le _ _
    have above : ∀ T y, τ < T → Δ T y ≠ 0 → (y : ZMod D) = 0 ∧ (T : ZMod D) = c := by
      intro T y hT hne
      rcases ih T y (by omega) hne with ⟨D', -, -, hD'D, hTD', -⟩ | ⟨-, _, h⟩
      · have : c % D' ≤ τ := by
          rw [hτ, ← Nat.mod_mod_of_dvd c hD'D]
          exact Nat.mod_le _ _
        omega
      · exact h
    have far : ∀ T y, τ < T → Δ T y ≠ 0 → D + τ ≤ T := by
      intro T y hT hne
      have e := (above T y hT hne).2
      rw [← hτc, CharP.natCast_eq_natCast (ZMod D) D] at e
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hT.le).1 e.symm)
      omega
    obtain ⟨o1, o2⟩ := hO hDb hdτ above
    have h1 := growth_short (τ := τ) (Tm := Tm) (κ := c % d) s o1 supp le_rfl hdτ
      (by omega) (fun i hi w => refl i (by omega) w) (fun T y hT h0 => (above T y hT h0).1) big
      rep
    have h2 := growth_short (τ := τ) (Tm := Tm) (κ := c % d) (Δ := flip l b Δ) s
      o2 (fun _ _ => flip_supp) le_rfl hdτ (by omega)
      (fun i hi w => refl i (by omega) w)
      (fun T y hT h0 => by
        have hy := flip_supp h0
        rw [flip_valid hy] at h0
        obtain ⟨a1, a2⟩ := above T _ hT h0
        rw [cast_flip hDb hlc hy] at a1
        linear_combination -a1 - a2)
      (fun T y h0 => by
        have hy := flip_supp h0
        rw [flip_valid hy] at h0
        exact big T _ h0) (rep.flip hb0 hlc)
    intro T y hT hne
    by_cases hτT : τ < T
    swap
    · rcases ih T y hT hne with ⟨D', h, hg, hD'D, hrest⟩ | ⟨h, -⟩
      · exact Or.inl ⟨D', h, hg, hD'D.trans s.dvd, hrest⟩
      · exact absurd h hτT
    have hy := supp _ _ hne
    have x0 := h1 T y (far T y hτT hne) hne
    have xe := h2 T (l - b - T - y) (far T y hτT hne) (by rwa [flip_flip hy])
    rw [cast_flip s.dvd_right hlc hy, x0, sub_zero, sub_eq_zero] at xe
    by_cases hE : c % E < T
    · exact Or.inr ⟨hE, s.dvd_right, x0, xe.symm⟩
    · have hTE : T = c % E := by
        have e : (T : ZMod E) = ((c % E : ℕ) : ZMod E) := by rw [ZMod.natCast_mod, xe]
        rw [CharP.natCast_eq_natCast (ZMod E) E] at e
        have h1 := Nat.mod_lt c hE0
        unfold Nat.ModEq at e
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_mod] at e
      exact Or.inl ⟨E, s.dvd_right, hD.succ s, dvd_rfl, hTE, x0⟩

end Short

namespace Short

/-- **`prop:upper-chain`, the confinement, at `c < d` from the two end items.**  A positive item at
each end, at an offset that is a multiple of `b`, with gauges one below `b` and items of width at
most `b + c` in its first `b` positions.  No cut is assumed beyond those of the two items. -/
theorem upper_chain_of_end_items [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcd : c < d)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 8 * b + 2 * c ≤ l)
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
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm) (big : ∀ T y : ℕ, diffZ h b T y ≠ 0 → T ≤ Tm)
    (margins : 2 * c = d → 2 * b ≤ A ∧ 2 * b ≤ A' ∧ A + A' + c < l)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  set Δ := diffZ h b with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y := fun T y => diffZ_supp h
  have ec : c % d = c := Nat.mod_eq_of_lt hcd
  have m0 : ∀ T, c < T → b + (c - T) = b := fun T h => by omega
  have left : ∀ y T : ℕ, c % d < T → T ≤ Tm → 0 < y → y < b + (c - T) →
      cI h y (y + T) = cI h (y + A) (y + A + T) := by
    intro y T h1 h2 h3 h4
    rw [ec] at h1
    rw [m0 T h1] at h4
    have k := first_strip_copy_all h.left h.span_left hI hn hU hUt width (x := y) (T := T)
      h3 h4 (by omega) (by omega) (by omega)
    unfold cI
    rw [Nat.add_comm y A]
    exact k
  have right : ∀ y T : ℕ, c % d < T → T ≤ Tm → y + T < l → l < y + T + (b + (c - T)) →
      cI h y (y + T) = cI h (y - A') (y - A' + T) := by
    intro y T h1 h2 h3 h4
    rw [ec] at h1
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
  -- the cuts of the two end items, seen from both headings
  have cutQ : IsCut F₀ (l - A') := by
    have h1 := hI'.cut_left
    have h2 := hI'.one_le
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have h3 := h1.1
    rw [span_rotate, h.span_left] at h3
    have h4 := h1.2
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left] at h4
    rwa [show l - 1 - (A' - 1) = l - A' by omega] at h4
  have cutP : IsCut (rotate F₀) (l - A) := by
    have h1 := hI.cut_left
    have h2 := hI.one_le
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show l - 1 - (l - A) = A - 1 by omega]
    exact h1.2
  have castQ : ∀ X : ℕ, b ∣ X → X ≤ l → ((l - X : ℕ) : ZMod b) = c := by
    intro X hX hXl
    rw [Nat.cast_sub hXl, hlc, (ZMod.natCast_eq_zero_iff _ _).2 hX, sub_zero]
  -- the vanishings in the end strips
  have stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0 :=
    fun y R h1 h2 h3 => strip_entry_eq_zero h.left h.span_left hI hn hU width h1 h2 h3
  have stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0 :=
    fun y R h1 h2 h3 =>
      strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' width' h1 h2 h3
  have stripRR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot.rot y (y + R) = 0 := by
    intro y R h1 h2 h3
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    have k := Short.cI_rot h.rot (reach_rot hreach) (z := y) (T := R) (by omega)
    have k' := Short.cI_rot h hreach (z := l - y - R) (T := R) (by omega)
    rw [show l - y - R + R = l - y by omega] at k'
    rw [k, k', show l - (l - y - R) - R = y by omega,
      show l - (l - y - R) = y + R by omega]
    exact stripL y R h1 h2 h3
  have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
      = -(h.board 0 hreach).arm u i := by
    intro u i
    change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
      = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
    unfold armF
    split_ifs
    · rw [h.ent_rot]
    · rw [neg_zero]
  have rper : ∀ u i, u < i → i < l →
      (h.rot.board 0 (reach_rot hreach)).arm u i = -F u (i : ZMod b) :=
    fun u i hu hi => by rw [rarm, periodic u i hu hi]
  have rotsum : ∀ (T x : ℕ) (r : ZMod b),
      (∑ u ∈ range (l + 1),
        ((-F u ((x : ZMod b) + r) - -F u (r + u)) * diffZ h.rot b (T + u) (x - u)
          + (-F u ((x : ZMod b) + T + u) + -F u (r + u))
            * diffZ h.rot b (T + u) (x + upShift r)))
      = ∑ u ∈ range (l + 1),
        ((F u ((x : ZMod b) + r) - F u (r + u)) * Short.flip l b Δ (T + u) (x - u)
          + (F u ((x : ZMod b) + T + u) + F u (r + u))
            * Short.flip l b Δ (T + u) (x + upShift r)) := by
    intro T x r
    refine sum_congr rfl fun u _ => ?_
    rw [Short.diffZ_rot h hreach, Short.diffZ_rot h hreach, ← hΔ]
    ring
  -- the unpaired entry vanishes, in either heading
  have tail₁ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b + c ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Δ R z' = 0) →
      cI h z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    exact tail_zero h hreach hlc stripR cutQ (castQ A' hA' (by omega)) (by omega) (by omega)
      hD h1 h2 h3 h4 h5
  have tail₂ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b + c ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Short.flip l b Δ R z' = 0) →
      cI h.rot z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    refine tail_zero h.rot (reach_rot hreach) hlc stripRR cutP (castQ A hA (by omega))
      (by omega) (by omega) hD h1 h2 h3 h4 fun z' a1 a2 a3 => ?_
    rw [Short.diffZ_rot h hreach, ← hΔ, h5 z' a1 a2 a3, neg_zero]
  have castS : ∀ {D : ℕ} (hD : D ∣ b) (x : ℕ) (r : ZMod b),
      ((x + upShift r : ℕ) : ZMod D) = (x : ZMod D) + ZMod.castHom hD (ZMod D) r := by
    intro D hD x r
    rw [Nat.cast_add, Short.cast_shift hD]
  -- the identity away from the closing end
  have low₁ : Short.OrderedLow (c % d) hdb l c (l + 1) F Δ := by
    intro T x r hT hx hr _ _
    have hx' := hx
    unfold Short.Id at hx'
    exact ordered_of_strips h hreach periodic stripL stripR (by omega) hx.1 hr (by omega) r
  have low₂ : Short.OrderedLow (c % d) hdb l c (l + 1) F (Short.flip l b Δ) := by
    intro T x r hT hx hr _ _
    have hx' := hx
    unfold Short.Id at hx'
    have key := ordered_of_strips (F := fun u r => -F u r) h.rot (reach_rot hreach) rper stripR
      stripRR (T := T) (x := x) (by omega) hx.1 hr (by omega) r
    rwa [rotsum] at key
  -- the identity at any start, once the unpaired entry vanishes
  have step₁ : Short.OrderedStep (c % d) hdb l c (l + 1) B F Δ := by
    intro T x r hT hTb hx hp hq hvan h0
    have hx' := hx
    unfold Short.Id at hx'
    refine ordered_of_tail h hreach periodic stripL (by omega) hx.1 hx.2 r fun u a1 a2 a3 => ?_
    have sb := Short.upShift_le r
    have hp' : ((x + upShift r : ℕ) : ZMod d) ≠ 0 := by rwa [castS hdb]
    rw [show x + upShift r + (T + u) = x + upShift r + T + u by omega] at *
    have zero : (∀ z', b + c ≤ z' → z' + b ≤ x + upShift r → (z' : ZMod d) ≠ 0 →
        Δ (T + u) z' = 0) → cI h (x + upShift r) (x + upShift r + T + u) = 0 := fun k => by
      have := tail₁ hdb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp' k
      rwa [← Nat.add_assoc] at this
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rcases h0 with h0 | h0
      · have m : F 0 ((x : ZMod b) + T + (0 : ℕ)) + F 0 (r + (0 : ℕ)) = 0 := by
          rw [L.leading, L.leading, Nat.cast_zero, add_zero, add_zero, map_add, map_natCast,
            map_natCast]
          exact h0
        rw [m, zero_mul]
      · rw [zero h0, mul_zero]
    · rw [zero fun z' _ _ hz => hvan _ _ (by omega) hz, mul_zero]
  have step₂ : Short.OrderedStep (c % d) hdb l c (l + 1) B F (Short.flip l b Δ) := by
    intro T x r hT hTb hx hp hq hvan h0
    have hx' := hx
    unfold Short.Id at hx'
    have key := ordered_of_tail (F := fun u r => -F u r) h.rot (reach_rot hreach) rper stripR
      (T := T) (x := x) (by omega) hx.1 hx.2 r fun u a1 a2 a3 => by
        have sb := Short.upShift_le r
        have hp' : ((x + upShift r : ℕ) : ZMod d) ≠ 0 := by rwa [castS hdb]
        have zero : (∀ z', b + c ≤ z' → z' + b ≤ x + upShift r → (z' : ZMod d) ≠ 0 →
            Short.flip l b Δ (T + u) z' = 0) →
            cI h.rot (x + upShift r) (x + upShift r + (T + u)) = 0 := fun k =>
          tail₂ hdb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp' k
        rcases Nat.eq_zero_or_pos u with rfl | hu
        · rcases h0 with h0 | h0
          · have m : -F 0 ((x : ZMod b) + T + (0 : ℕ)) + -F 0 (r + (0 : ℕ)) = 0 := by
              rw [L.leading, L.leading, Nat.cast_zero, add_zero, add_zero, map_add, map_natCast,
                map_natCast, ← neg_add, neg_eq_zero]
              exact h0
            rw [m, zero_mul]
          · rw [zero h0, mul_zero]
        · rw [zero fun z' _ _ hz => hvan _ _ (by omega) hz, mul_zero]
    rwa [rotsum] at key
  have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
  have col0 : ∀ x p, l ≤ p → cI h x p = 0 := fun x p hp => by
    unfold cI
    rw [show l - p = 0 by omega]
    exact ent_cM_col_zero _ _ _
  have priv : ∀ x T : ℕ, b ≤ T → (x : ZMod d) ≠ 0 → cI h x (x + T) = 0 := by
    intro x T hT hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact row0 _
    by_cases h1 : l ≤ x + T
    · exact col0 _ _ h1
    by_contra hc
    exact hx (long x T hT hx0 (by omega) hc).1
  have longd : ∀ T, b ≤ T → CompAt d c Δ T := by
    intro T hT z hne'
    have hz := supp _ _ hne'
    have e : ((z + b : ℕ) : ZMod d) = z := by rw [Nat.cast_add, bd, add_zero]
    rw [hΔ, diffZ_valid h hz] at hne'
    unfold Valid at hz
    by_cases h1 : cI h z (z + T) = 0
    · have h2 : cI h (z + b) (z + b + T) ≠ 0 := by
        intro h2
        exact hne' (by rw [h1, h2, sub_zero])
      obtain ⟨a1, a2⟩ := long (z + b) T hT (by omega) (by omega) h2
      exact ⟨e ▸ a1, a2⟩
    · exact long z T hT hz.1 (by omega) h1
  -- every nonzero difference is seen at an inner start
  have rep : Represented (c % d) l b c Tm Δ := by
    intro T z hT hTm hz hne'
    have qb : (A : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hA
    have qb' : (A' : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hA'
    rw [hΔ, diffZ_valid h hz] at hne'
    unfold Valid at hz
    set m := b + (c - T) with hm
    have copy : ∀ p : ℕ, 0 < p → p + T < l → ∃ a : ℕ, m ≤ a ∧ a + T + m ≤ l ∧
        (a : ZMod b) = p ∧ cI h p (p + T) = cI h a (a + T) := by
      intro p hp hpl
      by_cases h1 : p < m
      · exact ⟨p + A, by omega, by omega, by rw [Nat.cast_add, qb, add_zero],
          left p T hT hTm hp h1⟩
      by_cases h2 : p + T + m ≤ l
      · exact ⟨p, by omega, h2, rfl, rfl⟩
      exact ⟨p - A', by omega, by omega,
        by rw [Nat.cast_sub (by omega), qb', sub_zero], right p T hT hTm hpl (by omega)⟩
    obtain ⟨a1, m1, n1, r1, e1⟩ := copy z hz.1 (by omega)
    obtain ⟨a2, m2, n2, r2, e2⟩ := copy (z + b) (by omega) (by omega)
    rw [e1, e2] at hne'
    rw [shiftb] at r2
    -- two inner starts of one residue with different entries have a nonzero step between them
    have chain : ∀ k a : ℕ, m ≤ a → a + k * b + T + m ≤ l →
        cI h a (a + T) ≠ cI h (a + k * b) (a + k * b + T) →
        ∃ w, Inner l b c T w ∧ (w : ZMod b) = a ∧ Δ T w ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro a _ _ h0
        exact absurd (by rw [Nat.zero_mul, Nat.add_zero]) h0
      | succ k ih =>
        intro a ha hak h0
        have ek : a + (k + 1) * b = a + b + k * b := by rw [Nat.succ_mul]; omega
        rw [Nat.succ_mul] at hak
        by_cases hstep : cI h a (a + T) = cI h (a + b) (a + b + T)
        · obtain ⟨w, w1, w2, w3⟩ := ih (a + b) (by omega) (by omega)
            (by rw [← hstep, ← ek]; exact h0)
          exact ⟨w, w1, by rw [w2, shiftb], w3⟩
        have hI : Inner l b c T a := by
          unfold Inner
          omega
        refine ⟨a, hI, rfl, ?_⟩
        rw [hΔ, diffZ_valid h (hI.valid hb0)]
        exact sub_ne_zero.2 hstep
    have mods : a1 % b = a2 % b := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by rw [r1, r2])
    have between : ∀ s t : ℕ, s ≤ t → s % b = t % b → ∃ k, t = s + k * b := by
      intro s t hst hm'
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hst).1 hm'
      exact ⟨k, by rw [mul_comm]; omega⟩
    rcases le_total a1 a2 with h12 | h12
    · obtain ⟨k, hk⟩ := between a1 a2 h12 mods
      obtain ⟨w, w1, w2, w3⟩ := chain k a1 m1 (by rw [← hk]; exact n2)
        (by rw [← hk]; exact sub_ne_zero.1 hne')
      exact ⟨w, w1, w2.trans r1, w3⟩
    · obtain ⟨k, hk⟩ := between a2 a1 h12 mods.symm
      obtain ⟨w, w1, w2, w3⟩ := chain k a2 m2 (by rw [← hk]; exact n1)
        (by rw [← hk]; exact (sub_ne_zero.1 hne').symm)
      exact ⟨w, w1, w2.trans r2, w3⟩
  -- the zero-shift line
  have hZ : Line (c % d) c l b B Δ := by
    intro T x hT hTb ih hxb hxl hp hend
    have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
      intro p u hp
      change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
      rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
      rfl
    have T0 : 0 < T := by omega
    have xv : Valid l b T x := by
      unfold Valid
      omega
    have ends : ∀ u < b - T, yI h (x + T + u) (x + T) = yI h (x + b + T + u) (x + b + T) := by
      intro u hu
      rw [yarm _ _ (by omega), yarm _ _ (by omega), periodic _ _ (by omega) (by omega),
        periodic _ _ (by omega) (by omega), show x + b + T + u = x + T + u + b by omega, shiftb]
    have starts : ∀ s < b - T, s ≤ x → s ≤ x + b →
        yI h x (x - s) = yI h (x + b) (x + b - s) := by
      intro s hs h1 h2
      have e1 := yarm (x - s) s (by omega)
      have e2 := yarm (x + b - s) s (by omega)
      rw [Nat.sub_add_cancel h1] at e1
      rw [Nat.sub_add_cancel h2] at e2
      rw [e1, e2, periodic _ _ (by omega) (by omega), periodic _ _ (by omega) (by omega),
        shiftb]
    have xb : ((x + b : ℕ) : ZMod d) = x := by rw [Nat.cast_add, bd, add_zero]
    have farC : ∀ s, b - T ≤ s → ∀ z : ℕ, (z : ZMod d) = x → cI h z (z + T + s) = 0 := by
      intro s hs z ez
      rw [Nat.add_assoc]
      exact priv _ _ (by omega) (by rwa [ez])
    have farO : ∀ s, b - T ≤ s → ∀ z : ℕ, ((z + T : ℕ) : ZMod d) = (x : ZMod d) + T →
        z + T < l → cI h (z - s) (z + T) = 0 := by
      intro s hs z ez hz
      by_cases hsz : s ≤ z
      swap
      · rw [show z - s = 0 by omega, row0]
      rcases Nat.eq_zero_or_pos (z - s) with e0 | e0
      · rw [e0, row0]
      by_contra hc
      rw [show z + T = z - s + (T + s) by omega] at hc
      have a := long (z - s) (T + s) (by omega) e0 (by omega) hc
      apply hend
      rw [← ez, show z + T = z - s + (T + s) by omega, Nat.cast_add, a.1, a.2, zero_add]
    have eC : ((x + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add]
    have eO : ((x + b + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add, xb]
    have longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h (x + b) (x + b + T + s) := by
      intro s hs
      by_cases hs' : b - T ≤ s
      · rw [farC s hs' x rfl, farC s hs' (x + b) xb]
      have hv : Valid l b (T + s) x := by
        unfold Valid
        omega
      have z : Δ (T + s) x = 0 := (ih _ (by omega)).zero _ (Or.inl hp)
      rw [hΔ, diffZ_valid h hv, ← Nat.add_assoc, ← Nat.add_assoc] at z
      exact sub_eq_zero.1 z
    have longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x + b - s) (x + b + T) := by
      intro s hs
      by_cases hs' : b - T ≤ s
      · rw [farO s hs' x eC (by omega), farO s hs' (x + b) eO (by omega)]
      have hv : Valid l b (T + s) (x - s) := by
        unfold Valid
        omega
      have z : Δ (T + s) (x - s) = 0 := by
        refine (ih _ (by omega)).zero _ (Or.inr ?_)
        have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
          ring
        rwa [er]
      rw [hΔ, diffZ_valid h hv, show x - s + (T + s) = x + T by omega,
        show x - s + b = x + b - s by omega,
        show x + b - s + (T + s) = x + b + T by omega] at z
      exact sub_eq_zero.1 z
    have key := zero_line_trunc h hreach (x := x) (x' := x + b) (n := b - T) T0 (by omega)
      (by omega) (by omega) ends starts longC longO (fun s hs => farC s hs x rfl)
      (fun s hs => farO s hs x eC (by omega))
    have d0 : yI h x x = B x := by
      have e := yarm x 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega), L.leading, map_natCast]
    have dT : yI h (x + T) (x + T) = -B ((c : ZMod d) - T - x) := by
      have e := yarm (x + T) 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega), L.leading, map_natCast, Nat.cast_add, sub_sub,
        add_comm (T : ZMod d), L.refl, neg_neg]
    rw [d0, dT] at key
    rw [hΔ, diffZ_valid h xv]
    linear_combination key
  -- the descent at `d`
  have base : ∀ T, c % d < T → CompAt d c Δ T := by
    intro T hT
    refine Short.compared_tail (U := l + 1) L hdb' (by omega) hlc hl supp low₁ low₂ step₁ step₂
      hZ (fun T z h0 _ hz hne' => rep T z h0 (by omega) hz hne') longd
      (fun T y => cI h y (y + T)) (fun T y hv => Short.diffZ_valid h hv)
      (fun T h1 h2 h3 h4 => ?_) T hT
    rw [ec] at h1 h3
    obtain ⟨m1, m2, m3⟩ := margins (by omega)
    have dA : (A : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans hA)
    have twoc : (c : ZMod d) + c = 0 := by
      rw [← Nat.cast_add, ← two_mul, h3, ZMod.natCast_self]
    have hTc : c + d ≤ T := by
      have m : c ≡ T [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h4.symm
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 m)
      omega
    have hdvd : b ∣ l - A' - c - A := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), castQ A' hA' (by omega),
        (ZMod.natCast_eq_zero_iff _ _).2 hA, sub_self, sub_zero]
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hk
      omega
    have e1 : A - c + k * b = l - A' - c - c := by
      rw [mul_comm]
      omega
    refine ⟨A - c, k, hk0, by omega, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), dA]
      linear_combination -twoc
    · have z : ∀ (c' y : ℕ), IsCut F₀ c' → y ≤ c' → c' < y + T → y + T ≤ l →
          cI h y (y + T) = 0 := fun c' y hc' a1 a2 a3 =>
        cM_eq_zero_of_cut h.left h.span_left hc' a1 a2 a3
      rw [e1, z (A - 1) _ hI.cut_left (by omega) (by omega) (by omega),
        z (l - A') _ cutQ (by omega) (by omega) (by omega)]
  -- the growth
  have refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w := by
    intro i hi w
    set j := b + (w - (b : ZMod b)).val with hj
    have j1 : b ≤ j := Nat.le_add_right _ _
    have j2 : j < b + b := Nat.add_lt_add_left (ZMod.val_lt _) _
    have jw : (j : ZMod b) = w := by
      rw [hj, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have e := (h.board 0 hreach).arm_skew (u := i) (i := l + i - j) (j := j)
      (by change l + i - j + j + 0 = l + i; omega)
    rw [periodic _ _ (by omega) (by omega), periodic _ _ (by omega) (by omega),
      Nat.cast_sub (by omega), Nat.cast_add, hlc, jw] at e
    exact e
  have hΔne : Δ T y ≠ 0 := by
    rw [hΔ, diffZ_valid h ⟨hy, hyl⟩]
    exact sub_ne_zero.2 hne
  refine Short.confined_tail (U := l + 1) (Tm := Tm) (hdb := hdb) (by omega) hlc supp
    (fun {D} hDb _ above => ?_) refl base big rep hD T y (by rwa [ec]) hΔne
  have level : ∀ R z : ℕ, c % D < R → (z : ZMod D) ≠ 0 → Δ R z = 0 := by
    intro R z hR hz
    by_contra h0
    exact hz (above R z hR h0).1
  have levelf : ∀ R z : ℕ, c % D < R → (z : ZMod D) ≠ 0 → Short.flip l b Δ R z = 0 := by
    intro R z hR hz
    by_contra h0
    have hy := Short.flip_supp h0
    rw [Short.flip_valid hy] at h0
    obtain ⟨a1, a2⟩ := above R _ hR h0
    rw [Short.cast_flip hDb hlc hy] at a1
    exact hz (by linear_combination -a1 - a2)
  constructor
  · intro T x r hT hx _ hq
    have hx' := hx
    unfold Short.Id at hx'
    refine ordered_of_tail h hreach periodic stripL (by omega) hx.1 hx.2 r fun u a1 a2 a3 => ?_
    have sb := Short.upShift_le r
    have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
    have z0 := tail₁ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
      fun z' _ _ hz => level _ _ (by omega) hz
    rw [z0, mul_zero]
  · intro T x r hT hx _ hq
    have hx' := hx
    unfold Short.Id at hx'
    have key := ordered_of_tail (F := fun u r => -F u r) h.rot (reach_rot hreach) rper stripR
      (T := T) (x := x) (by omega) hx.1 hx.2 r fun u a1 a2 a3 => by
        have sb := Short.upShift_le r
        have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
        have z0 := tail₂ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
          fun z' _ _ hz => levelf _ _ (by omega) hz
        rw [z0, mul_zero]
    rwa [rotsum] at key

end Short

end SkewExistenceAyb.Tests
