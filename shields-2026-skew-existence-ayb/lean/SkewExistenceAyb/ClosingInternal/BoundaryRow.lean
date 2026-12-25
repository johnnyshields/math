/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Domains

/-!
# The ordered subtraction on a boundary column

`boundary_row`: the ordered subtraction of `subsec:intermediate-overshoot` at the start `x = 0`
with `c < D`, for two domains, at the directions `t = e + h`, `1 ≤ h ≤ D`.  The singular second
arm and its fixed mate vanish at the exceptional grade.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' e b c d D n p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The data of the ordered subtraction that do not depend on the origin of the compared head. -/
structure BoundaryRowData (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (b c D : ℕ) (Q : ℕ → ZMod b → HField) : Prop where
  /-- Separated heads in the first domain. -/
  cuts : HeadCuts F l b c
  /-- Separated heads in the second domain. -/
  cuts' : HeadCuts F' l' b c
  /-- The common low units. -/
  units : CommonUnits h.left h'.left (2 * b)
  /-- The lists on the first domain, with its exceptional grade free. -/
  reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q
  /-- The lists on the second domain, with its exceptional grade free. -/
  reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q
  /-- No large-reach entry survives. -/
  long : ∀ x r : ℤ, (b : ℤ) + c + 1 - D ≤ r →
    (h.board e hreach).ent x (x + r) = 0 ∧ (h'.board e hreach').ent x (x + r) = 0
  /-- The actual end strips agree. -/
  strips : ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
    (h.board e hreach).ent x t = (h'.board e hreach').ent x t ∧
    (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - x)
      = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - x)

/-- The individual-entry difference at literal origins `a,a'`; either origin may be zero. -/
noncomputable def originDiff
    (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (a a' : ℕ) (i j : ℤ) : HField :=
  (h.board e hreach).ent (a + i) (a + j) - (h'.board e hreach').ent (a' + i) (a' + j)

/-- **The ordered subtraction on a boundary column**, at actual aligned origins. At origin
zero the exceptional arm uses the actual cut at `b - 1`, not a fictitious predecessor. -/
theorem boundary_row_at_origin [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q)
    (S : BoundaryRowData h h' hreach hreach' b c D Q)
    {a a' : ℕ} (room : a + 2 * b + c + c ≤ l) (room' : a' + 2 * b + c + c ≤ l')
    (free : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e) ∧
      (h'.board e hreach').arm u (l' - c) = -Q u ((c : ZMod b) - e))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : (a : ZMod b) = 0) (phase' : (a' : ZMod b) = 0)
    (cb : c < b) (cD : c < D) (Db : D ∣ b) (ltD : D < b) (heD : e < D) (ec : e ≤ c)
    {k g : ℕ} (g1 : 1 ≤ g) (gD : g ≤ D) (hk : k < D) :
    (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      originDiff h h' hreach hreach' a a' ((k : ℤ) + g) ((g : ℤ) + c + u) = 0) ∧
    0 = ∑ u ∈ range b,
      (originDiff h h' hreach hreach' a a' ((k : ℤ) - u) c
          * (Q u ((g : ZMod b) + ((k : ZMod b) - u)) - Q u g)
        + originDiff h h' hreach hreach' a a' ((k : ℤ) + g) ((g : ℤ) + c + u)
          * (Q u ((c : ZMod b) - e) + Q u g)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨x, hx0⟩ : ∃ x : ℕ, x = 0 := ⟨0, rfl⟩
  have D0 : 0 < D := by omega
  have DD : 2 * D ≤ b := by
    obtain ⟨q, hq⟩ := Db
    rcases q with _ | _ | q
    · omega
    · omega
    rw [hq, mul_comm 2 D]
    exact Nat.mul_le_mul_left D (by omega)
  set B := h.board e hreach with hB
  set B' := h'.board e hreach' with hB'
  obtain ⟨s, hs⟩ : ∃ s : ZMod b, s = (g : ZMod b) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = e + g := ⟨_, rfl⟩
  have tres : (t : ZMod b) = s + e := by
    rw [ht, hs, Nat.cast_add, add_comm]
  have et : e < t := by omega
  have t0 : 0 < t := by omega
  have gk : g + k < b := by omega
  have tb : t + k < b + c := by omega
  have hI : s + x + k ≠ 0 := by
    rw [hs, hx0, Nat.cast_zero, add_zero, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
    intro dv
    have := Nat.le_of_dvd (by omega) dv
    omega
  set U := b + e + l + l' + 1 with hU
  set I₁ := a + x + k + t - e with hI₁
  set I₂ := a' + x + k + t - e with hI₂
  set J₁ := a + x + c with hJ₁
  set J₂ := a' + x + c with hJ₂
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  have rr : r = (c : ZMod b) - e := by rw [hr]; push_cast; ring
  have lres : ∀ {m : ℕ} {E : Diagram}, HeadCuts E m b c → (m : ZMod b) = c := by
    intro m E H
    obtain ⟨q, hq⟩ := H.form
    rw [hq]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  have rI₁ : (I₁ : ZMod b) = s + x + k := by
    rw [hI₁, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add, phase, tres]
    ring
  have rI₂ : (I₂ : ZMod b) = s + x + k := by
    rw [hI₂, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add, phase', tres]
    ring
  have rJ₁ : (J₁ : ZMod b) = x + c := by rw [hJ₁, Nat.cast_add, Nat.cast_add, phase, zero_add]
  have rJ₂ : (J₂ : ZMod b) = x + c := by rw [hJ₂, Nat.cast_add, Nat.cast_add, phase', zero_add]
  have vT₁ : ((l - t : ℕ) : ZMod b) = r - s := by
    rw [Nat.cast_sub (by omega), lres S.cuts, tres, rr]
    ring
  have vT₂ : ((l' - t : ℕ) : ZMod b) = r - s := by
    rw [Nat.cast_sub (by omega), lres S.cuts', tres, rr]
    ring
  have vJ₁ : ((l - J₁ : ℕ) : ZMod b) = r - (x + c - e) := by
    rw [Nat.cast_sub (by omega), lres S.cuts, rJ₁, rr]
    ring
  have vJ₂ : ((l' - J₂ : ℕ) : ZMod b) = r - (x + c - e) := by
    rw [Nat.cast_sub (by omega), lres S.cuts', rJ₂, rr]
    ring
  -- every position used fits, below the grade `b`
  have rd : ∀ {m : ℕ} {D₀ : Board HField}, ReadsOff D₀ b r Q → D₀.l = m → D₀.e = e →
      ∀ i ≤ m, ∀ v : ZMod b, (i : ZMod b) = v → ∀ u < b, u ≤ i + e → i + e ≤ m + u →
      ¬(0 < u ∧ r + u = 0 ∧ v = 0) → D₀.arm u i = Q u (v - u) := by
    intro m D₀ R hl he i im v hv u hu f1 f2 ex
    rw [R u hu i (by omega) (by omega) (by omega) (by rwa [hv]), hv]
  -- the exceptional grade
  have excu : ∀ u < b, 0 < u → r + (u : ZMod b) = 0 → u + c = b + e := by
    intro u hu u0 z
    have h1 : ((c - e + u : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_add, Nat.cast_sub ec, ← rr]
      exact z
    rw [ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have q1 : q = 1 := by
      rcases q with _ | _ | q
      · omega
      · rfl
      · have : b * 2 ≤ b * (q + 1 + 1) := Nat.mul_le_mul_left b (by omega)
        omega
    rw [q1, mul_one] at hq
    omega
  have aI₁ : ∀ u < b, u ≤ k + g → B.arm u I₁ = Q u (s + x + k - u) := fun u hu fit =>
    rd (m := l) S.reads rfl rfl I₁ (by omega) _ rI₁ u hu (by omega) (by omega) fun c' => hI c'.2.2
  have aI₂ : ∀ u < b, u ≤ k + g → B'.arm u I₂ = Q u (s + x + k - u) := fun u hu fit =>
    rd (m := l') S.reads' rfl rfl I₂ (by omega) _ rI₂ u hu (by omega) (by omega) fun c' => hI c'.2.2
  have aJ₁ : ∀ u < b, ¬(0 < u ∧ r + (u : ZMod b) = 0) →
      B.arm u (l - J₁) = Q u (r - (x + c - e) - u) := fun u hu ne =>
    rd (m := l) S.reads rfl rfl _ (by omega) _ vJ₁ u hu (by omega) (by omega)
      fun c' => ne ⟨c'.1, c'.2.1⟩
  have aJ₂ : ∀ u < b, ¬(0 < u ∧ r + (u : ZMod b) = 0) →
      B'.arm u (l' - J₂) = Q u (r - (x + c - e) - u) := fun u hu ne =>
    rd (m := l') S.reads' rfl rfl _ (by omega) _ vJ₂ u hu (by omega) (by omega)
      fun c' => ne ⟨c'.1, c'.2.1⟩
  -- the skew reflection off the exceptional point
  have refl : ∀ u < b, ∀ v : ZMod b, ¬(r + (u : ZMod b) = 0 ∧ v = r ∧ 0 < u) →
      Q u (r - v - u) = -Q u v := by
    intro u hu v ne
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [Nat.cast_zero, sub_zero]
      exact hQ.lead_skew v
    rw [show r - v - u = r - u - v by ring]
    refine hQ.skew u v u0 hu fun c' => ne ⟨?_, c'.2, u0⟩
    have := c'.1
    rwa [Int.cast_add, ← hr, Int.cast_natCast] at this
  -- the arm at the input column
  have aT : ∀ u < b, B.arm u (l - t) = -Q u s ∧ B'.arm u (l' - t) = -Q u s := by
    intro u hu
    by_cases ex : 0 < u ∧ r + (u : ZMod b) = 0 ∧ r - s = 0
    · obtain ⟨u0, zu, zs⟩ := ex
      have es : s = r := (sub_eq_zero.1 zs).symm
      have tc : t = c := by
        have h1 : (g : ZMod b) = ((c - e : ℕ) : ZMod b) := by
          rw [← hs, es, rr, Nat.cast_sub ec]
        rw [CharP.natCast_eq_natCast (ZMod b) b] at h1
        have := Nat.ModEq.eq_of_lt_of_lt h1 (by omega) (by omega)
        omega
      have zu' : ((c : ℤ) - e + u : ZMod b) = 0 := by
        rw [rr] at zu
        push_cast
        exact zu
      have v := free u hu u0 zu'
      rw [tc, es, rr]
      exact v
    have T₁ : B.arm u (l - t) = Q u (r - s - u) :=
      rd (m := l) S.reads rfl rfl _ (by omega) _ vT₁ u hu (by omega) (by omega) ex
    have T₂ : B'.arm u (l' - t) = Q u (r - s - u) :=
      rd (m := l') S.reads' rfl rfl _ (by omega) _ vT₂ u hu (by omega) (by omega) ex
    have R := refl u hu s fun c' => ex ⟨c'.2.2, c'.1, by rw [c'.2.1, sub_self]⟩
    exact ⟨T₁.trans R, T₂.trans R⟩
  -- the differentiated entry
  have val : SkewExistenceAyb.ent h.xM I₁ (l - J₁) = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) ∧
      ∃ L ≤ 2 * b, L ≤ l ∧ L ≤ l' ∧
        ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0 := by
    by_cases neg : t + k < c
    · have z : SkewExistenceAyb.ent h.xM I₁ (l - J₁) = 0 := hreach _ _ (by omega)
      refine ⟨by rw [z, hreach' _ _ (by omega)], 0, by omega, by omega, by omega, fun m _ => ?_⟩
      rw [z]
      exact map_zero (dhHom _)
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v + c = t + k := ⟨t + k - c, by omega⟩
    have e1 : B.arm v I₁ = SkewExistenceAyb.ent h.xM I₁ (l - J₁) := by
      change armF (SkewExistenceAyb.ent h.xM) l e v I₁ = _
      rw [armF, ite_eq_left (by omega), show l + v - e - I₁ = l - J₁ by omega]
    have e2 : B'.arm v I₂ = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
      change armF (SkewExistenceAyb.ent h'.xM) l' e v I₂ = _
      rw [armF, ite_eq_left (by omega), show l' + v - e - I₂ = l' - J₂ by omega]
    refine ⟨by rw [← e1, ← e2, aI₁ v (by omega) (by omega), aI₂ v (by omega) (by omega)],
      b + v + 1, by omega, by omega, by omega, fun m hm => ?_⟩
    rw [← e1, aI₁ v (by omega) (by omega)]
    exact letters v (by omega) _ m (by omega)
  obtain ⟨val, L, L2, Ll, Ll', hV⟩ := val
  have deriv : B.deriv I₁ (l - J₁) (l - t) = B'.deriv I₂ (l' - J₂) (l' - t) :=
    deriv_eq_deriv h h' hreach hreach' (by omega) (by omega) Ll Ll' val hV fun m hm =>
      weights_of_units (h := h) (h' := h') S.units (by omega)
  have quad : quadPart B.X I₁ (l - J₁) (l - t) = quadPart B'.X I₂ (l' - J₂) (l' - t) := by
    by_cases neg : k + e < c
    · have z₁ : quadPart B.X I₁ (l - J₁) (l - t) = 0 := by
        refine B.quadPart_eq_zero ?_
        change I₁ + (l - J₁) + (l - t) + 2 * e < 2 * l
        omega
      have z₂ : quadPart B'.X I₂ (l' - J₂) (l' - t) = 0 := by
        refine B'.quadPart_eq_zero ?_
        change I₂ + (l' - J₂) + (l' - t) + 2 * e < 2 * l'
        omega
      rw [z₁, z₂]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N + c = k + e := ⟨k + e - c, by omega⟩
    refine quadPart_eq_of_arms B B' (N := N) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_)
    · change I₁ + (l - J₁) + (l - t) + 2 * e = N + 2 * l
      omega
    · change I₂ + (l' - J₂) + (l' - t) + 2 * e = N + 2 * l'
      omega
    · rw [aI₁ u (by omega) (by omega), aI₂ u (by omega) (by omega)]
    · have ne : ¬(0 < u ∧ r + (u : ZMod b) = 0) := fun c' => by
        have := excu u (by omega) c'.1 c'.2
        omega
      rw [aJ₁ u (by omega) ne, aJ₂ u (by omega) ne]
    · rw [(aT u (by omega)).1, (aT u (by omega)).2]
  -- the two ordered identities
  set T : ℤ := (c : ℤ) - k with hT
  set x₁ : ℤ := (a : ℤ) + (x + k) with hx₁
  set x₂ : ℤ := (a' : ℤ) + (x + k) with hx₂
  have h1 := ordered_arms_int B (x := x₁) (T := T) (t := t) (I := I₁) (J := J₁) (U := U)
    (by change (I₁ : ℤ) = x₁ + t - e; omega) (by omega) (by change I₁ ≤ l; omega)
    (by change J₁ ≤ l; omega) t0 (by change t ≤ l; omega) (by change e + l < U; omega)
  have h2 := ordered_arms_int B' (x := x₂) (T := T) (t := t) (I := I₂) (J := J₂) (U := U)
    (by change (I₂ : ℤ) = x₂ + t - e; omega) (by omega) (by change I₂ ≤ l'; omega)
    (by change J₂ ≤ l'; omega) t0 (by change t ≤ l'; omega) (by change e + l' < U; omega)
  change B.deriv I₁ (l - J₁) (l - t) = _ + quadPart B.X I₁ (l - J₁) (l - t) at h1
  change B'.deriv I₂ (l' - J₂) (l' - t) = _ + quadPart B'.X I₂ (l' - J₂) (l' - t) at h2
  rw [← deriv, h1, ← quad] at h2
  replace h2 := add_right_cancel h2
  change ∑ u ∈ range U,
      ((B.arm u I₁ + B.arm u (l - t)) * B.ent (x₁ - u) J₁
        - (B.arm u (l - J₁) + B.arm u (l - t)) * B.ent I₁ ((J₁ : ℤ) + t - e + u)
        + B.arm u (l - J₁) * B.ent ((t : ℤ) - T - u) t
        - B.arm u I₁ * B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u))
    = ∑ u ∈ range U,
      ((B'.arm u I₂ + B'.arm u (l' - t)) * B'.ent (x₂ - u) J₂
        - (B'.arm u (l' - J₂) + B'.arm u (l' - t)) * B'.ent I₂ ((J₂ : ℤ) + t - e + u)
        + B'.arm u (l' - J₂) * B'.ent ((t : ℤ) - T - u) t
        - B'.arm u I₂ * B'.ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u)) at h2
  -- the four entries of a grade
  have i1 : ∀ u : ℕ, (J₁ : ℤ) + t - e + u = (I₁ : ℤ) + (T + u) := fun u => by omega
  have i2 : ∀ u : ℕ, (J₂ : ℤ) + t - e + u = (I₂ : ℤ) + (T + u) := fun u => by omega
  have f1 : ∀ u : ℕ, (J₁ : ℤ) = (x₁ - u) + (T + u) := fun u => by omega
  have f2 : ∀ u : ℕ, (J₂ : ℤ) = (x₂ - u) + (T + u) := fun u => by omega
  have o : ∀ u : ℕ, (t : ℤ) = ((t : ℤ) - T - u) + (T + u) := fun u => by ring
  have cl : ∀ (m : ℤ) (u : ℕ), m - t + T + u = (m - t) + (T + u) := fun m u => by ring
  -- from the grade `b` on they vanish
  have big : ∀ u, b ≤ u → ∀ y : ℤ, B.ent y (y + (T + u)) = 0 ∧ B'.ent y (y + (T + u)) = 0 :=
    fun u hu y => S.long y _ (by omega)
  have short : ∀ f : ℕ → HField, (∀ u, b ≤ u → f u = 0) →
      ∑ u ∈ range U, f u = ∑ u ∈ range b, f u := fun f hf =>
    (sum_subset (range_mono (by omega)) fun u _ hu =>
      hf u (not_lt.1 fun c' => hu (mem_range.2 c'))).symm
  rw [short _ fun u hu => by
      have a := (big u hu (x₁ - u)).1
      rw [← f1] at a
      have c' := (big u hu I₁).1
      rw [← i1] at c'
      have d' := (big u hu ((t : ℤ) - T - u)).1
      rw [← o] at d'
      have e' := (big u hu ((l : ℤ) - t)).1
      rw [← cl] at e'
      rw [a, c', d', e']
      ring,
    short _ fun u hu => by
      have a := (big u hu (x₂ - u)).2
      rw [← f2] at a
      have c' := (big u hu I₂).2
      rw [← i2] at c'
      have d' := (big u hu ((t : ℤ) - T - u)).2
      rw [← o] at d'
      have e' := (big u hu ((l' : ℤ) - t)).2
      rw [← cl] at e'
      rw [a, c', d', e']
      ring] at h2
  -- the fixed entries agree below the grade `b`
  have fixed : ∀ u < b,
      B.ent ((t : ℤ) - T - u) t = B'.ent ((t : ℤ) - T - u) t ∧
      B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u)
        = B'.ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u) := by
    intro u hu
    have xb : (t : ℤ) - T - u < b := by omega
    by_cases tlt : t < b
    · have H := S.strips t t0 tlt _ xb
      refine ⟨H.1, ?_⟩
      rw [show (l : ℤ) - t + T + u = (l : ℤ) - ((t : ℤ) - T - u) by ring,
        show (l' : ℤ) - t + T + u = (l' : ℤ) - ((t : ℤ) - T - u) by ring]
      exact H.2
    have opening : ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0},
        HeadCuts E m b c → b + c ≤ m → t ≤ m →
        (g.board e gr).ent ((t : ℤ) - T - u) t = 0 := by
      intro m E E₀ g gr H hm htm
      by_cases neg : (t : ℤ) - T - u < 0
      · exact board_ent_outside (Or.inl neg)
      obtain ⟨y, hy⟩ : ∃ y : ℕ, (t : ℤ) - T - u = y := ⟨((t : ℤ) - T - u).toNat, by omega⟩
      rw [hy]
      exact board_ent_cut (H.fixed hb hm).1 (by omega) (by omega) htm
    have closing : ∀ {m : ℕ} {E E₀ : Diagram} {g : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g.xM i j = 0},
        HeadCuts E m b c → 2 * b + c ≤ m →
        (g.board e gr).ent ((m : ℤ) - t) ((m : ℤ) - t + T + u) = 0 := by
      intro m E E₀ g gr H hm
      by_cases neg : (t : ℤ) - T - u < 0
      · exact board_ent_outside (Or.inr (by omega))
      obtain ⟨y, hy⟩ : ∃ y : ℕ, (m : ℤ) - t + T + u = y :=
        ⟨((m : ℤ) - t + T + u).toNat, by omega⟩
      rw [hy, show (m : ℤ) - t = ((m - t : ℕ) : ℤ) by omega]
      exact board_ent_cut (H.fixed hb (by omega)).2 (by omega) (by omega) (by omega)
    exact ⟨(opening S.cuts (by omega) (by omega)).trans
        (opening S.cuts' (by omega) (by omega)).symm,
      (closing S.cuts (by omega)).trans (closing S.cuts' (by omega)).symm⟩
  -- the exceptional grade: the singular second arm and its fixed mate
  have sing : ∀ u < b, 0 < u → r + (u : ZMod b) = 0 →
      B.ent I₁ ((I₁ : ℤ) + (T + u)) = 0 ∧ B'.ent I₂ ((I₂ : ℤ) + (T + u)) = 0 ∧
      B.ent ((t : ℤ) - T - u) t = 0 ∧ B'.ent ((t : ℤ) - T - u) t = 0 := by
    intro u hu u0 z
    have eu := excu u hu u0 z
    have col : ∀ {m q : ℕ} {E E₀ : Diagram} {g₀ : Coequal E E₀ m}
        {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g₀.xM i j = 0},
        HeadCuts E m b c → (q : ZMod b) = 0 → q + 2 * b + c + c ≤ m →
        (g₀.board e gr).ent ((q + k + g : ℕ) : ℤ) (((q + k + g : ℕ) : ℤ) + (T + u))
          = 0 := by
      intro m q E E₀ g₀ gr H ph le
      obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ _).1 ph
      have e1 : (v + 1) * b = q + b := by rw [add_mul, one_mul, mul_comm, ← hv]
      have C : IsCut E (q + b - 1) := by
        have := H.before (v + 1) (by omega) (by omega)
        rwa [e1] at this
      rw [show ((q + k + g : ℕ) : ℤ) + (T + u) = ((q + b + g + e : ℕ) : ℤ) by omega]
      exact board_ent_cut C (by omega) (by omega) (by omega)
    have i₁ : (I₁ : ℤ) = ((a + k + g : ℕ) : ℤ) := by omega
    have i₂ : (I₂ : ℤ) = ((a' + k + g : ℕ) : ℤ) := by omega
    have neg : (t : ℤ) - T - u < 0 := by omega
    refine ⟨?_, ?_, board_ent_outside (Or.inl neg), board_ent_outside (Or.inl neg)⟩
    · rw [i₁]
      exact col S.cuts phase room
    · rw [i₂]
      exact col S.cuts' phase' room'
  have absent {m q : ℕ} {E E₀ : Diagram} {g₀ : Coequal E E₀ m}
      {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g₀.xM i j = 0}
      (H : HeadCuts E m b c) (ph : (q : ZMod b) = 0) (le : q + c ≤ m)
      (u : ℕ) (hu : k + g < u) :
      (g₀.board e gr).ent ((q : ℤ) + (x + k) - u) (q + x + c : ℕ) = 0 := by
    by_cases neg : (q : ℤ) + (x + k) - u < 0
    · exact board_ent_outside (Or.inl neg)
    have q0 : 0 < q := by omega
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).1 ph
    have C : IsCut E (q - 1) := by
      have := H.before j (by
        by_contra j0
        have : j = 0 := by omega
        rw [this, mul_zero] at hj
        omega) (by rw [mul_comm, ← hj]; omega)
      rwa [mul_comm, ← hj] at this
    obtain ⟨row, er⟩ : ∃ row : ℕ, (row : ℤ) = (q : ℤ) + (x + k) - u :=
      ⟨((q : ℤ) + (x + k) - u).toNat, by omega⟩
    rw [← er]
    exact board_ent_cut C (by omega) (by omega) (by omega)
  have left1 (u : ℕ) (hu : k + g < u) : B.ent (x₁ - u) J₁ = 0 :=
    absent S.cuts phase (by omega) u hu
  have left2 (u : ℕ) (hu : k + g < u) : B'.ent (x₂ - u) J₂ = 0 :=
    absent S.cuts' phase' (by omega) u hu
  have end_absent {m : ℕ} {E E₀ : Diagram} {g₀ : Coequal E E₀ m}
      {gr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent g₀.xM i j = 0}
      (u : ℕ) (hu : k + g < u) :
      (g₀.board e gr).ent ((m : ℤ) - t) ((m : ℤ) - t + T + u) = 0 :=
    board_ent_outside (Or.inr (by omega))
  -- the difference, grade by grade
  set z : ℕ → HField := fun u => B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂ with hz
  set m : ℕ → HField := fun u =>
    B.ent I₁ ((I₁ : ℤ) + (T + u)) - B'.ent I₂ ((I₂ : ℤ) + (T + u)) with hm
  have key : ∑ u ∈ range b,
      ((B.arm u I₁ + B.arm u (l - t)) * z u - (B.arm u (l - J₁) + B.arm u (l - t)) * m u) = 0 := by
    rw [← sub_eq_zero.2 h2, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    by_cases fit : u ≤ k + g
    · by_cases ex : 0 < u ∧ r + (u : ZMod b) = 0
      · obtain ⟨s1, s2, s3, s4⟩ := sing u hu' ex.1 ex.2
        have m0 : m u = 0 := by simp only [hm, s1, s2, sub_self]
        rw [(fixed u hu').2, i1, i2, s1, s2, s3, s4, aI₁ u hu' fit, aI₂ u hu' fit, (aT u hu').1,
          (aT u hu').2, m0]
        simp only [hz]
        ring
      rw [(fixed u hu').1, (fixed u hu').2, i1, i2, aI₁ u hu' fit, aI₂ u hu' fit, (aT u hu').1,
        (aT u hu').2, aJ₁ u hu' ex, aJ₂ u hu' ex]
      simp only [hz, hm]
      ring
    have gt : k + g < u := Nat.lt_of_not_ge fit
    have z0 : z u = 0 := by simp only [hz, left1 u gt, left2 u gt, sub_zero]
    rw [left1 u gt, left2 u gt, end_absent (g₀ := h) (gr := hreach) u gt,
      end_absent (g₀ := h') (gr := hreach') u gt, z0, i1, i2]
    by_cases ex : 0 < u ∧ r + (u : ZMod b) = 0
    · obtain ⟨s1, s2, s3, s4⟩ := sing u hu' ex.1 ex.2
      simp only [hm, s1, s2, s3, s4, mul_zero, sub_self, add_zero]
    rw [(fixed u hu').1, aJ₁ u hu' ex, aJ₂ u hu' ex, (aT u hu').1, (aT u hu').2]
    simp only [hm]
    ring
  have a1 : ∀ u : ℕ, originDiff h h' hreach hreach' a a' ((k : ℤ) - u) c = z u := by
    intro u
    unfold originDiff
    simp only [hz]
    rw [show (a : ℤ) + ((k : ℤ) - u) = x₁ - u by omega,
      show (a' : ℤ) + ((k : ℤ) - u) = x₂ - u by omega,
      show (a : ℤ) + (c : ℤ) = J₁ by omega,
      show (a' : ℤ) + (c : ℤ) = J₂ by omega]
  have a2 : ∀ u : ℕ, originDiff h h' hreach hreach' a a' ((k : ℤ) + g) ((g : ℤ) + c + u)
      = m u := by
    intro u
    unfold originDiff
    simp only [hm]
    rw [show (a : ℤ) + ((k : ℤ) + g) = I₁ by omega,
      show (a' : ℤ) + ((k : ℤ) + g) = I₂ by omega,
      show (a : ℤ) + ((g : ℤ) + c + u) = I₁ + (T + u) by omega,
      show (a' : ℤ) + ((g : ℤ) + c + u) = I₂ + (T + u) by omega]
  refine ⟨fun u hu u0 zu => ?_, key.symm.trans (sum_congr rfl fun u hu => ?_)⟩
  · have zu' : r + (u : ZMod b) = 0 := by
      rw [rr]
      push_cast at zu
      exact zu
    obtain ⟨s1, s2, -, -⟩ := sing u hu u0 zu'
    rw [a2]
    simp only [hm, s1, s2, sub_self]
  have hu' := mem_range.1 hu
  have sx : s + x + k - u = s + ((k : ZMod b) - u) := by
    rw [hx0, Nat.cast_zero]
    ring
  have rx : r - ((x : ZMod b) + c - e) = 0 := by
    rw [hx0, Nat.cast_zero, rr]
    ring
  have first : (B.arm u I₁ + B.arm u (l - t)) * z u =
      z u * (Q u ((g : ZMod b) + ((k : ZMod b) - u)) - Q u g) := by
    by_cases fit : u ≤ k + g
    · rw [aI₁ u hu' fit, (aT u hu').1, sx, ← hs]
      ring
    · have gt : k + g < u := Nat.lt_of_not_ge fit
      simp only [hz, left1 u gt, left2 u gt, sub_zero, mul_zero, zero_mul]
  rw [a1, a2, first, (aT u hu').1, ← hs]
  by_cases ex : 0 < u ∧ r + (u : ZMod b) = 0
  · obtain ⟨s1, s2, -, -⟩ := sing u hu' ex.1 ex.2
    have m0 : m u = 0 := by simp only [hm, s1, s2, sub_self]
    rw [m0]
    ring
  have nX : Q u (0 - (u : ZMod b)) = -Q u ((c : ZMod b) - e) := by
    have := refl u hu' r fun c' => ex ⟨c'.2.2, c'.1⟩
    rw [← rr, show (0 : ZMod b) - u = r - r - u by ring]
    exact this
  rw [aJ₁ u hu' ex, rx, nX]
  ring

/-- **The ordered subtraction on a boundary column**, at the start `1 ≤ g ≤ D` of the two
interior translate windows. -/
theorem boundary_row [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q) (hn : c + 1 ≤ n)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e) ∧
      (h'.board e hreach').arm u (l' - c) = -Q u ((c : ZMod b) - e))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (phase' : ((p' + 1 : ℕ) : ZMod b) = 0)
    (cb : c < b) (cD : c < D) (Db : D ∣ b) (ltD : D < b) (heD : e < D) (ec : e ≤ c)
    {k g : ℕ} (g1 : 1 ≤ g) (gD : g ≤ D) (hk : k < D) :
    (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      winDiff h h' hreach hreach' p p' ((k : ℤ) + g) ((g : ℤ) + c + u) = 0) ∧
    0 = ∑ u ∈ range b,
      (winDiff h h' hreach hreach' p p' ((k : ℤ) - u) c
          * (Q u ((g : ZMod b) + ((k : ZMod b) - u)) - Q u g)
        + winDiff h h' hreach hreach' p p' ((k : ℤ) + g) ((g : ℤ) + c + u)
          * (Q u ((c : ZMod b) - e) + Q u g)) := by
  have a := S.room
  have a' := S.room'
  have eq := boundary_row_at_origin hQ ⟨S.cuts, S.cuts', S.units, S.reads, S.reads', S.long,
    S.strips⟩ (by omega) (by omega) free letters phase phase' cb cD Db ltD heD ec g1 gD hk
  simpa only [originDiff, winDiff, Nat.cast_add, Nat.cast_one] using eq

end SkewExistenceAyb.ClosingInternal
