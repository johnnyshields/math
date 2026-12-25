/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Pass1

/-!
# The comparisons at every reach above `c mod d`, the pass `T <= c` included

Once the end strips copy at every reach and their longer entries vanish, the descent runs with
start margins `b` at every reach.  In the exceptional progression the two equal entries are the
copies at `c mod d` and `A + c mod d`; the first start lies below `b`, where the identity holds
because the entries at negative starts cross the cut before `A`.

* `ordered_of_ends`, `compared_two`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **`eq:nested-upper-law` at any start**, given the entries at negative starts (`neg`) and the
unpaired entries (`tail`). -/
theorem ordered_of_ends [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {T x : ℕ} (hT : 0 < T) (hxl : x + T + 2 * b ≤ l) (r : ZMod b)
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

namespace Short

section

variable {U θ : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {B : ZMod d → 𝕜}
  {F : ℕ → ZMod b → 𝕜} {Δ : ℕ → ℕ → 𝕜}

/-- The identity of the family `Γ` at a start below `b` in the exceptional progression, at the
shift `d`, once the higher reaches of `Γ` are compared. -/
def LowStarts {d : ℕ} (θ c l b U : ℕ) (F : ℕ → ZMod b → 𝕜) (_Δ Γ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ T y : ℕ, θ < T → 0 < y → y < b → y + T + 2 * b ≤ l → (y : ZMod d) = c → (T : ZMod d) = c →
    (c : ZMod d) + c = 0 → (c : ZMod d) ≠ 0 → (∀ T', T < T' → CompAt d c Γ T') →
    ∑ u ∈ range U,
      ((F u ((y : ZMod b) + (d : ZMod b)) - F u ((d : ZMod b) + u)) * Γ (T + u) (y - u)
        + (F u ((y : ZMod b) + T + u) + F u ((d : ZMod b) + u))
          * Γ (T + u) (y + upShift (d : ZMod b))) = 0

/-- A nonzero difference off the aligned set `b ∣ y`, `T = c` mod `b` is seen at a start with
margins `b` of the same residue. -/
def Represented2 (θ l b c Tm : ℕ) (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ T y, θ < T → T ≤ Tm → Valid l b T y → Δ T y ≠ 0 →
    ((y : ZMod b) ≠ 0 ∨ (T : ZMod b) ≠ c) →
    ∃ z, Inner l b 0 T z ∧ (z : ZMod b) = y ∧ Δ T z ≠ 0

omit [CharZero 𝕜] in
/-- Turning preserves the representatives. -/
lemma Represented2.flip {θ Tm : ℕ} {Δ : ℕ → ℕ → 𝕜} (hb : 0 < b) (hl : (l : ZMod b) = c)
    (h : Represented2 θ l b c Tm Δ) : Represented2 θ l b c Tm (Short.flip l b Δ) := by
  intro T y hθ hT hy hne hal
  rw [flip_valid hy] at hne
  have e := cast_flip (n := b) dvd_rfl hl hy
  obtain ⟨z, hz, hzb, hzΔ⟩ := h T _ hθ hT (valid_flip hy) hne (by
    rw [e]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rcases hal with h3 | h3
    · exact h3 (by linear_combination -h1 - h2)
    · exact h3 h2)
  refine ⟨l - b - T - z, inner_flip hz, ?_, ?_⟩
  · rw [cast_flip dvd_rfl hl (hz.valid hb), hzb, cast_flip dvd_rfl hl hy]
    ring
  · rwa [flip_flip (hz.valid hb)]

/-- The identity at the starts with margins `b`, once the higher reaches are compared. -/
def OrderedAt2 {d : ℕ} (θ : ℕ) (hdb : d ∣ b) (l c U : ℕ) (F : ℕ → ZMod b → 𝕜)
    (Δ : ℕ → ℕ → 𝕜) : Prop :=
  ∀ (T x : ℕ) (r : ZMod b), θ < T → Id l b 0 T x → (x : ZMod d) ≠ 0 →
    (x : ZMod d) + ZMod.castHom hdb (ZMod d) r ≠ 0 → (∀ T', T < T' → CompAt d c Δ T') →
    ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Δ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Δ (T + u) (x + upShift r)) = 0

/-- **The descent with start margins `b`**, with no lower bound on the span. -/
theorem compared_two [NeZero d] [NeZero b] {hdb : d ∣ b} (L : ListsZero hdb B F c)
    (hdb' : d < b) (hU : 0 < U) (hlc : (l : ZMod b) = c)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (low₁ : OrderedAt2 θ hdb l c U F Δ) (low₂ : OrderedAt2 θ hdb l c U F (flip l b Δ))
    (step₁ : OrderedAll θ hdb l 0 U B F Δ)
    (step₂ : OrderedAll θ hdb l 0 U B F (flip l b Δ))
    (hZ : LineAll θ c l b B Δ) {Tm : ℕ} (rep : Represented2 θ l b c Tm Δ)
    (high : ∀ T, Tm < T → CompAt d c Δ T)
    (E : ℕ → ℕ → 𝕜) (hE : ∀ T y, Valid l b T y → Δ T y = E T y - E T (y + b))
    (low0₁ : LowStarts (d := d) θ c l b U F Δ Δ) (low0₂ : LowStarts (d := d) θ c l b U F Δ (flip l
        b Δ))
    (twin : ∀ T, θ < T → T ≤ Tm → T + 3 * b ≤ l → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ 0 < y ∧ y + k * b + T < l ∧ (y : ZMod d) = c ∧
        E T y = E T (y + k * b))
    (T : ℕ) (hT : θ < T) : CompAt d c Δ T := by
  rcases lt_or_ge 1 d with hd1 | hd1
  swap
  · have : d = 1 := le_antisymm hd1 (Nat.pos_of_ne_zero (NeZero.ne d))
    subst this
    exact fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hlarge : Tm < T
    · exact high T hlarge
    have hTb : T ≤ Tm := by omega
    have ih : ∀ T', T < T' → CompAt d c Δ T' := fun T' h' =>
      IH (Tm + 1 - T') (by omega) T' (by omega) rfl
    have ih' : ∀ T', T < T' → CompAt d c (flip l b Δ) T' := fun T' h' =>
      (ih T' h').flip hdb hlc
    have τlift : ∀ q : ZMod d, ((upShift (q.val : ZMod b) : ℕ) : ZMod d) = q := by
      intro q
      have e : ((upShift (q.val : ZMod b) : ℕ) : ZMod b) = ((q.val : ℕ) : ZMod b) :=
        cast_upShift _
      rw [cast_of_cast hdb e, ZMod.natCast_zmod_val]
    have rep' := rep.flip hb0 hlc
    -- two private endpoints at a movable start
    have data : ∀ Γ : ℕ → ℕ → 𝕜, OrderedAt2 θ hdb l c U F Γ → LineAll θ c l b B Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        Represented2 θ l b c Tm Γ →
        LowStarts (d := d) θ c l b U F Δ Γ →
        ∀ x, Inner l b 0 T x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
        (x : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧ (c : ZMod d) ≠ 0 ∧
          B c = -B 0 ∧ B c ≠ 0 ∧ B ((c : ZMod d) - T - x) = B x ∧
          ∀ y, 0 < y → y + T + 2 * b ≤ l → (y : ZMod d) = c →
            (y < b → (T : ZMod d) = c) → Γ T (y + d) = Γ T y := by
      intro Γ hOΓ hZΓ suppΓ ihΓ repΓ lowΓ x lx hne hp hq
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
      have hP : WeakData B (c : ZMod d) ((c : ZMod d) - T) (fun y : ℕ => (y : ZMod d))
          (fun y q => Γ T (y + upShift (q.val : ZMod b)))
          (fun y => Id l b 0 T y) (fun y => Inner l b 0 T y) (fun y => Γ T y) := by
        refine ⟨fun y h => h.id, fun y q _ hπ hV => ?_, L.refl, fun y hy hp hq => ?_,
          fun y q hy hp hq hpq => ?_⟩
        · have πz : ((y + upShift (q.val : ZMod b) : ℕ) : ZMod d) = y + q := by
            rw [Nat.cast_add, τlift]
          obtain ⟨z, z1, z2, z3⟩ := repΓ T _ hT hTb (suppΓ _ _ hV) hV (Or.inl fun e => hπ (by
              have k := cast_of_cast hdb (y := y + upShift (q.val : ZMod b)) (z := 0)
                (by rw [e, Nat.cast_zero])
              rw [← πz, k, Nat.cast_zero]))
          exact ⟨z, z1.id, by rw [cast_of_cast hdb z2, πz], z3⟩
        · unfold Id at hy
          exact hZΓ T y hT ihΓ (by omega) hy.2 hp fun e => hq (by linear_combination -e)
        · have hyq : (y : ZMod d) + T ≠ c := fun e => hq (by linear_combination -e)
          have hε : ZMod.castHom hdb (ZMod d) (q.val : ZMod b) = q := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          have h0 := reduce L hU ihΓ y (q.val : ZMod b) (by rwa [hε])
            (hOΓ T y _ hT hy hp (by rwa [hε]) ihΓ) (fun u h1 => first y u hyq h1)
          rw [hε, mirror] at h0
          linear_combination h0
      have hact : Active ((c : ZMod d) - (T : ZMod d)) (fun y : ℕ => (y : ZMod d))
          (fun y => Id l b 0 T y) (fun y => Γ T y) x := ⟨lx.id, hne, hp, hq⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP.exceptional L.least lx hact
      have hsec := hP.second_level hact
      refine ⟨h1, h2, h3, h4, h5, hsec, fun y y0 yT hy hlow => ?_⟩
      have εd : ZMod.castHom hdb (ZMod d) (d : ZMod b) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      have sd : upShift (d : ZMod b) = d := upShift_natCast (by omega) hdb'.le
      have hy0 : (y : ZMod d) ≠ 0 := by rwa [hy]
      have hyc : (y : ZMod d) + T ≠ c := by
        intro h
        exact hq (by linear_combination (-1 : ZMod d) * h + hy - h1)
      have law : ∑ u ∈ range U,
          ((F u ((y : ZMod b) + (d : ZMod b)) - F u ((d : ZMod b) + u)) * Γ (T + u) (y - u)
            + (F u ((y : ZMod b) + T + u) + F u ((d : ZMod b) + u))
              * Γ (T + u) (y + upShift (d : ZMod b))) = 0 := by
        by_cases hb' : b ≤ y
        · refine hOΓ T y _ hT ?_ hy0 (by rwa [εd, add_zero]) ihΓ
          unfold Id
          omega
        · have ρ := Nat.lt_of_not_le hb'
          exact lowΓ T y hT y0 ρ yT hy (hlow ρ) h2 h3 ihΓ
      have h0 := reduce L hU ihΓ y (d : ZMod b) (by rwa [εd, add_zero]) law
        (fun u a1 => first y u hyc a1)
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
    have kill : ∀ Γ Γ' : ℕ → ℕ → 𝕜, OrderedAt2 θ hdb l c U F Γ → LineAll θ c l b B Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        Represented2 θ l b c Tm Γ → Represented2 θ l b c Tm Γ' →
        OrderedAt2 θ hdb l c U F Γ' → LineAll θ c l b B Γ' →
        (∀ T y, Γ' T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ' T') →
        (∀ y, Valid l b T y → Γ' T (l - b - T - y) = Γ T y) →
        LowStarts (d := d) θ c l b U F Δ Γ → LowStarts (d := d) θ c l b U F Δ Γ' →
        ∀ x, Inner l b 0 T x → Γ T x ≠ 0 → (x : ZMod d) ≠ 0 → (c : ZMod d) - T - x ≠ 0 →
        2 * (c % d) = d ∧ (T : ZMod d) = c ∧ (c : ZMod d) + c = 0 ∧
          (∀ y, Inner l b 0 T y → (y : ZMod d) = c → Γ T y = Γ T x) ∧
          (∀ y, 0 < y → y < b → (y : ZMod d) = c → Γ T y = Γ T x) := by
      intro Γ Γ' hO1 hZ1 supp1 ih1 r1 r2 hO2 hZ2 supp2 ih2 turn lw lw' x lx hne hp hq
      obtain ⟨h1, h2, h3, h4, h5, -, step⟩ := data Γ hO1 hZ1 supp1 ih1 r1 lw x lx hne hp hq
      have const : ∀ n z, Inner l b 0 T z → Inner l b 0 T (z + n * d) →
          (z : ZMod d) = c → Γ T (z + n * d) = Γ T z := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          intro z hz1 hz2 hzc
          have hz3 : Inner l b 0 T (z + n * d) := by
            rw [Nat.succ_mul] at hz2
            unfold Inner at hz1 hz2 ⊢
            omega
          have hzc' : ((z + n * d : ℕ) : ZMod d) = c := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hzc]
          have hz3b : b ≤ z + n * d := by
            have h := hz3.1
            omega
          rw [Nat.succ_mul, ← Nat.add_assoc,
            step _ (by omega) (by have h := hz3.2; omega) hzc'
              (fun h => absurd h (Nat.not_lt.2 hz3b)),
            ihn z hz1 hz3 hzc]
      have conn : ∀ p q, Inner l b 0 T p → Inner l b 0 T q →
          (p : ZMod d) = c → (q : ZMod d) = c → p ≤ q → Γ T q = Γ T p := by
        intro p q hp hq hpc hqc hpq
        have e : (p : ZMod d) = q := by rw [hpc, hqc]
        obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hpq).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e)
        have hq' : q = p + n * d := by rw [mul_comm]; omega
        rw [hq'] at hq ⊢
        exact const n p hp hq hpc
      have all : ∀ y, Inner l b 0 T y → (y : ZMod d) = c → Γ T y = Γ T x := by
        intro y hy hyc
        rcases le_total x y with h | h
        · exact conn x y lx hy h1 hyc h
        · exact (conn y x hy lx hyc h1 h).symm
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
      have hTc : (T : ZMod d) = c := by
        -- an active start of the turned family
        have wv := lx.valid hb0
        have e := cast_flip hdb hlc wv
        rw [h1] at e
        have g := (data Γ' hO2 hZ2 supp2 ih2 r2 lw' _ (inner_flip lx)
          (by rw [turn x wv]; exact hne)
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
      refine ⟨hρ, hTc, h2, all, fun y y0 yb hy => ?_⟩
      have xb' : b ≤ x := by
        have h := lx.1
        omega
      have yx : y ≤ x := by omega
      obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' yx).1
        ((ZMod.natCast_eq_natCast_iff _ _ _).1 (show (y : ZMod d) = x by rw [hy, h1]))
      have ex : x = y + n * d := by rw [mul_comm]; omega
      have chain : ∀ j, j ≤ n → Γ T (y + j * d) = Γ T y := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          have jn : j * d + d ≤ n * d := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right d hj
          have hx2 := lx.2
          have hc' : ((y + j * d : ℕ) : ZMod d) = c := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hy]
          rw [Nat.succ_mul, ← Nat.add_assoc,
            step _ (by omega) (by omega) hc' (fun _ => hTc), ih (by omega)]
      rw [ex, chain n le_rfl]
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
      obtain ⟨z, hz, hzb, hzne⟩ := rep T y hT hTb (supp _ _ hne0) hne0 (Or.inl fun e => hy0 (by
          rw [cast_of_cast hdb (y := y) (z := 0) (by rw [e, Nat.cast_zero]), Nat.cast_zero]))
      have hzd : (z : ZMod d) = y := cast_of_cast hdb hzb
      have zv := hz.valid hb0
      have hp : (z : ZMod d) ≠ 0 := by rwa [hzd]
      have hq : (c : ZMod d) - T - z ≠ 0 := by
        rw [hzd]
        exact fun e => hyc (by linear_combination -e)
      have prog : 2 * (c % d) = d ∧ (T : ZMod d) = c ∧ ∃ δ : 𝕜, δ ≠ 0 ∧
          (∀ y, Inner l b 0 T y → (y : ZMod d) = c → Δ T y = δ) ∧
          (∀ y, 0 < y → y < b → (y : ZMod d) = c → Δ T y = δ) ∧
          (∀ y, Valid l b T y → l < y + T + 2 * b → (y : ZMod d) = c → Δ T y = δ) := by
        obtain ⟨a1, a2, a3, a4, a6⟩ := kill Δ (flip l b Δ) low₁ hZ supp ih rep rep' low₂ hZ'
          suppf ih' turn1 low0₁ low0₂ z hz hzne hp hq
        -- the turned family has the same value
        have e := cast_flip hdb hlc zv
        have hne' : flip l b Δ T (l - b - T - z) ≠ 0 := by rwa [turn1 z zv]
        have hp' : ((l - b - T - z : ℕ) : ZMod d) ≠ 0 := by
          rw [e]; exact hq
        have hq' : (c : ZMod d) - T - ((l - b - T - z : ℕ) : ZMod d) ≠ 0 := by
          rw [e]; intro h; exact hp (by linear_combination h)
        obtain ⟨-, -, -, b4, b6⟩ := kill (flip l b Δ) Δ low₂ hZ' suppf ih' rep' rep low₁ hZ
          supp ih turn2 low0₂ low0₁ _ (inner_flip hz) hne' hp' hq'
        refine ⟨a1, a2, _, hzne, a4, a6, fun y yv yr yc => ?_⟩
        rw [← turn1 y yv]
        have v2 := yv
        unfold Valid at v2
        refine (b6 _ (by omega) (by omega) ?_).trans (turn1 z zv)
        rw [cast_flip hdb hlc yv, yc, a2]
        linear_combination -a3
      obtain ⟨hρ, hTc, δ, hδ, all, alow, ahigh⟩ := prog
      obtain ⟨y0, k, hk0, hy0m, hyl, hyc0, hEq⟩ := twin T hT hTb (by
        have h1 := hz.1
        have h2 := hz.2
        omega) hρ hTc
      have tele : ∀ j, j ≤ k → E T (y0 + j * b) = E T y0 - j * δ := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          intro hj
          have hjk : j * b + b ≤ k * b := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right b hj
          have hv : Valid l b T (y0 + j * b) := by
            unfold Valid
            omega
          have hc' : ((y0 + j * b : ℕ) : ZMod d) = c := by
            have eb : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
            rw [Nat.cast_add, Nat.cast_mul, eb, mul_zero, add_zero, hyc0]
          have val : Δ T (y0 + j * b) = δ := by
            by_cases hb' : b ≤ y0 + j * b
            · by_cases hr : y0 + j * b + T + 2 * b ≤ l
              · refine all _ ?_ hc'
                unfold Inner
                omega
              · exact ahigh _ hv (by omega) hc'
            · exact alow _ (by omega) (Nat.lt_of_not_le hb') hc'
          have h := hE T _ hv
          rw [val, ihj (by omega)] at h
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
    have mixedAll : ∀ Γ : ℕ → ℕ → 𝕜, OrderedAll θ hdb l 0 U B F Γ →
        (∀ T y, Γ T y ≠ 0 → Valid l b T y) → (∀ T', T < T' → CompAt d c Γ T') →
        (∀ y : ℕ, (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → Γ T y = 0) →
        ∀ x, Id l b 0 T x → (x : ZMod d) ≠ 0 → (x : ZMod d) + T = c → Γ T x = 0 := by
      intro Γ hstep suppΓ ihΓ twoΓ x
      induction x using Nat.strong_induction_on with
      | _ x IH =>
        intro hx hp hend
        refine mixed_short L hU suppΓ ihΓ twoΓ x hp hend fun r hr => ?_
        refine hstep T x r hT hx hp hr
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
    by_cases hal : (y : ZMod b) = 0 ∧ (T : ZMod b) = c
    · refine ⟨?_, ?_⟩
      · rw [cast_of_cast hdb (y := y) (z := 0) (by rw [hal.1, Nat.cast_zero]), Nat.cast_zero]
      · exact cast_of_cast hdb hal.2
    obtain ⟨x, hx, hxb, hxne⟩ := rep T y hT hTb (supp _ _ hne) hne (not_and_or.1 hal)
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

end

end Short

end SkewExistenceAyb.Tests
