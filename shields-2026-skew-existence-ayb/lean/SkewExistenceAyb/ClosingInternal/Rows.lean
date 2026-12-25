/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Refine
import SkewExistenceAyb.Slab.RowJoin

/-!
# The ordered subtractions of the refinement, from two domains

`eq:interior-direction`, `eq:internal-arms` and `eq:interior-sum` on the domains of two compared
words.

* `winDiff`: the difference of the two domains in window coordinates.
* `corner_row`: `eq:positioned-row` at one site and one residue, with both families summed over
  all grades below `b`.  The source `D` has `ρ = c mod D`, `e ≤ ρ`.
* `rows_of_domains`: the `RowEquations` of the sites and their turns, from the two orientations,
  the higher shifts (`higher`) and the two least residues (`shorter`).
* `internal_vanish_of_domains`: the internal comparisons.

**Differs from the paper's route**: the sources satisfy `e ≤ c mod D`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' n e b c d D D' p p' : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The difference of the two domains, the compared windows starting at `p + 1` and `p' + 1`. -/
noncomputable def winDiff (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (p p' : ℕ) (i j : ℤ) : HField :=
  (h.board e hreach).ent ((p : ℤ) + 1 + i) ((p : ℤ) + 1 + j)
    - (h'.board e hreach').ent ((p' : ℤ) + 1 + i) ((p' : ℤ) + 1 + j)

/-- The turned domains, on the turned windows of length `m + 1`, give the difference turned about
`m / 2`. -/
theorem winDiff_rot {m : ℕ} (room : p + m + 2 ≤ l) (room' : p' + m + 2 ≤ l') :
    winDiff h.rot h'.rot (reach_rot hreach) (reach_rot hreach') (l - (p + (m + 1) + 1))
        (l' - (p' + (m + 1) + 1))
      = turned m (winDiff h h' hreach hreach' p p') := by
  funext i j
  have a : ∀ {n q : ℕ} (i : ℤ), q + m + 2 ≤ n →
      (n : ℤ) - (((n - (q + (m + 1) + 1) : ℕ) : ℤ) + 1 + i) = (q : ℤ) + 1 + ((m : ℤ) - i) :=
    fun i le => by omega
  unfold turned winDiff
  rw [ent_board_rot, ent_board_rot, a i room, a j room, a i room', a j room']

/-- **`eq:positioned-row` at one site and one residue.**  The site is at the window index `x`,
`s` is off the lost arc, and the adjusted test `t ≡ s + e` is returned with the equation. -/
theorem corner_row [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c (D + (c - c % D)) n p p' Q) (hn : c + 1 ≤ n)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e) ∧
      (h'.board e hreach').arm u (l' - c) = -Q u ((c : ZMod b) - e))
    (letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (phase' : ((p' + 1 : ℕ) : ZMod b) = 0)
    (cb : c < b) (Db : D ∣ b) (ltD : D < b) (heD : e < D) (eρ : e ≤ c % D)
    {x k : ℕ} (x0 : 0 < x) (xb : x < b) (Dx : D ∣ x) (xa : x ≠ c - c % D) (hk : k < D)
    {s : ZMod b} (hI : s + x + k ≠ 0)
    (arc : ∀ j : ℕ, j + (c % D - e) ≤ k → s ≠ (((c % D : ℕ) : ℤ) - e - k + j : ℤ)) :
    ∃ t : ℕ, (t : ZMod b) = s + e ∧ e < t ∧ t + k < b + c % D ∧
      0 = ∑ u ∈ range b,
        (winDiff h h' hreach hreach' p p' ((x : ℤ) + k - u) ((x : ℤ) + (c % D : ℕ))
            * (Q u (s + ((x : ZMod b) + k - u)) - Q u s)
          + winDiff h h' hreach hreach' p p' ((x : ℤ) + k + t - e)
              ((x : ℤ) + k + t - e + (c % D : ℕ) - k + u)
            * (Q u ((x : ZMod b) + (c % D : ℕ) - e) + Q u s)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have low := S.low
  have low' := S.low'
  have room := S.room
  have room' := S.room'
  set ρ := c % D with hρ
  have D0 : 0 < D := by omega
  have ρD : ρ < D := Nat.mod_lt _ D0
  have ρc : ρ ≤ c := Nat.mod_le _ _
  have DD : 2 * D ≤ b := by
    obtain ⟨q, hq⟩ := Db
    rcases q with _ | _ | q
    · omega
    · omega
    rw [hq, mul_comm 2 D]
    exact Nat.mul_le_mul_left D (by omega)
  set B := h.board e hreach with hB
  set B' := h'.board e hreach' with hB'
  -- the representative of the test
  set w : ZMod b := s + e - ρ + k with hw
  have wlt := w.val_lt
  have wv := ZMod.natCast_zmod_val w
  have tlow : e + k < ρ + w.val := by
    by_contra bad
    refine arc w.val (by omega) ?_
    push_cast
    rw [wv, hw]
    ring
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t + k = ρ + w.val := ⟨ρ + w.val - k, by omega⟩
  have tres : (t : ZMod b) = s + e := by
    have := congrArg (Nat.cast : ℕ → ZMod b) ht
    push_cast at this
    rw [wv, hw] at this
    linear_combination this
  have et : e < t := by omega
  refine ⟨t, tres, et, by omega, ?_⟩
  have t0 : 0 < t := by omega
  have tb : t + k < b + ρ := by omega
  set U := b + e + l + l' + 1 with hU
  set I₁ := p + 1 + x + k + t - e with hI₁
  set I₂ := p' + 1 + x + k + t - e with hI₂
  set J₁ := p + 1 + x + ρ with hJ₁
  set J₂ := p' + 1 + x + ρ with hJ₂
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
  have rJ₁ : (J₁ : ZMod b) = x + ρ := by rw [hJ₁, Nat.cast_add, Nat.cast_add, phase, zero_add]
  have rJ₂ : (J₂ : ZMod b) = x + ρ := by rw [hJ₂, Nat.cast_add, Nat.cast_add, phase', zero_add]
  have vT₁ : ((l - t : ℕ) : ZMod b) = r - s := by
    rw [Nat.cast_sub (by omega), lres S.cuts, tres, rr]
    ring
  have vT₂ : ((l' - t : ℕ) : ZMod b) = r - s := by
    rw [Nat.cast_sub (by omega), lres S.cuts', tres, rr]
    ring
  have vJ₁ : ((l - J₁ : ℕ) : ZMod b) = r - (x + ρ - e) := by
    rw [Nat.cast_sub (by omega), lres S.cuts, rJ₁, rr]
    ring
  have vJ₂ : ((l' - J₂ : ℕ) : ZMod b) = r - (x + ρ - e) := by
    rw [Nat.cast_sub (by omega), lres S.cuts', rJ₂, rr]
    ring
  -- every position used fits, below the grade `b`
  have rd : ∀ {m : ℕ} {D₀ : Board HField}, ReadsOff D₀ b r Q → D₀.l = m → D₀.e = e →
      ∀ i ≤ m, ∀ v : ZMod b, (i : ZMod b) = v → ∀ u < b, u ≤ i + e → i + e ≤ m + u →
      ¬(0 < u ∧ r + u = 0 ∧ v = 0) → D₀.arm u i = Q u (v - u) := by
    intro m D₀ R hl he i im v hv u hu f1 f2 ex
    rw [R u hu i (by omega) (by omega) (by omega) (by rwa [hv]), hv]
  -- the column of the site is off the exceptional class
  have nJ : r - ((x : ZMod b) + ρ - e) ≠ 0 := by
    intro z
    have e1 : (((x + ρ : ℕ)) : ZMod b) = (c : ZMod b) := by
      rw [rr] at z
      push_cast
      linear_combination -z
    rw [CharP.natCast_eq_natCast (ZMod b) b] at e1
    have h1 : (x + ρ) % b = c := Eq.trans e1 (Nat.mod_eq_of_lt cb)
    have h2 := Nat.div_add_mod (x + ρ) b
    have h3 : (x + ρ) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
    · rw [Nat.lt_one_iff.1 h4] at h2
      omega
    · rw [h4] at h2
      have Dc : D ∣ c - ρ := Nat.dvd_sub_mod c
      have : D ∣ b + (c - ρ) - x := Nat.dvd_sub (dvd_add Db Dc) Dx
      have e2 : b + (c - ρ) - x = 0 := by omega
      omega
  have aI₁ : ∀ u < b, B.arm u I₁ = Q u (s + x + k - u) := fun u hu =>
    rd (m := l) S.reads rfl rfl I₁ (by omega) _ rI₁ u hu (by omega) (by omega) fun c' => hI c'.2.2
  have aI₂ : ∀ u < b, B'.arm u I₂ = Q u (s + x + k - u) := fun u hu =>
    rd (m := l') S.reads' rfl rfl I₂ (by omega) _ rI₂ u hu (by omega) (by omega) fun c' => hI c'.2.2
  have aJ₁ : ∀ u < b, B.arm u (l - J₁) = Q u (r - (x + ρ - e) - u) := fun u hu =>
    rd (m := l) S.reads rfl rfl _ (by omega) _ vJ₁ u hu (by omega) (by omega) fun c' => nJ c'.2.2
  have aJ₂ : ∀ u < b, B'.arm u (l' - J₂) = Q u (r - (x + ρ - e) - u) := fun u hu =>
    rd (m := l') S.reads' rfl rfl _ (by omega) _ vJ₂ u hu (by omega) (by omega) fun c' => nJ c'.2.2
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
        have hwk : w = ((c - ρ + k : ℕ) : ZMod b) := by
          rw [hw, es, rr, Nat.cast_add, Nat.cast_sub ρc]
          ring
        have : w.val = c - ρ + k := by
          have Dc : D ∣ c - ρ := Nat.dvd_sub_mod c
          have Dbc : D ∣ b - (c - ρ) := Nat.dvd_sub Db Dc
          have := Nat.le_of_dvd (by omega) Dbc
          rw [hwk, ZMod.val_natCast_of_lt (by omega)]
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
    by_cases neg : t + k < ρ
    · have z : SkewExistenceAyb.ent h.xM I₁ (l - J₁) = 0 := hreach _ _ (by omega)
      refine ⟨by rw [z, hreach' _ _ (by omega)], 0, by omega, by omega, by omega, fun m _ => ?_⟩
      rw [z]
      exact map_zero (dhHom _)
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v + ρ = t + k := ⟨t + k - ρ, by omega⟩
    have e1 : B.arm v I₁ = SkewExistenceAyb.ent h.xM I₁ (l - J₁) := by
      change armF (SkewExistenceAyb.ent h.xM) l e v I₁ = _
      rw [armF, ite_eq_left (by omega), show l + v - e - I₁ = l - J₁ by omega]
    have e2 : B'.arm v I₂ = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
      change armF (SkewExistenceAyb.ent h'.xM) l' e v I₂ = _
      rw [armF, ite_eq_left (by omega), show l' + v - e - I₂ = l' - J₂ by omega]
    refine ⟨by rw [← e1, ← e2, aI₁ v (by omega), aI₂ v (by omega)], b + v + 1, by omega,
      by omega, by omega, fun m hm => ?_⟩
    rw [← e1, aI₁ v (by omega)]
    exact letters v (by omega) _ m (by omega)
  obtain ⟨val, L, L2, Ll, Ll', hV⟩ := val
  have deriv : B.deriv I₁ (l - J₁) (l - t) = B'.deriv I₂ (l' - J₂) (l' - t) :=
    deriv_eq_deriv h h' hreach hreach' (by omega) (by omega) Ll Ll' val hV fun m hm =>
      weights_of_units (h := h) (h' := h') S.units (by omega)
  have quad : quadPart B.X I₁ (l - J₁) (l - t) = quadPart B'.X I₂ (l' - J₂) (l' - t) := by
    by_cases neg : k + e < ρ
    · have z₁ : quadPart B.X I₁ (l - J₁) (l - t) = 0 := by
        refine B.quadPart_eq_zero ?_
        change I₁ + (l - J₁) + (l - t) + 2 * e < 2 * l
        omega
      have z₂ : quadPart B'.X I₂ (l' - J₂) (l' - t) = 0 := by
        refine B'.quadPart_eq_zero ?_
        change I₂ + (l' - J₂) + (l' - t) + 2 * e < 2 * l'
        omega
      rw [z₁, z₂]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N + ρ = k + e := ⟨k + e - ρ, by omega⟩
    refine quadPart_eq_of_arms B B' (N := N) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_)
    · change I₁ + (l - J₁) + (l - t) + 2 * e = N + 2 * l
      omega
    · change I₂ + (l' - J₂) + (l' - t) + 2 * e = N + 2 * l'
      omega
    · rw [aI₁ u (by omega), aI₂ u (by omega)]
    · rw [aJ₁ u (by omega), aJ₂ u (by omega)]
    · rw [(aT u (by omega)).1, (aT u (by omega)).2]
  -- the two ordered identities
  set T : ℤ := (ρ : ℤ) - k with hT
  set x₁ : ℤ := (p : ℤ) + 1 + (x + k) with hx₁
  set x₂ : ℤ := (p' : ℤ) + 1 + (x + k) with hx₂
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
  -- the difference, grade by grade
  set z : ℕ → HField := fun u => B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂ with hz
  set m : ℕ → HField := fun u =>
    B.ent I₁ ((I₁ : ℤ) + (T + u)) - B'.ent I₂ ((I₂ : ℤ) + (T + u)) with hm
  have key : ∑ u ∈ range b,
      ((B.arm u I₁ + B.arm u (l - t)) * z u - (B.arm u (l - J₁) + B.arm u (l - t)) * m u) = 0 := by
    rw [← sub_eq_zero.2 h2, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    rw [(fixed u hu').1, (fixed u hu').2, i1, i2, aI₁ u hu', aI₂ u hu', (aT u hu').1,
      (aT u hu').2, aJ₁ u hu', aJ₂ u hu']
    simp only [hz, hm]
    ring
  refine (key.symm.trans (sum_congr rfl fun u hu => ?_))
  have hu' := mem_range.1 hu
  have a1 : winDiff h h' hreach hreach' p p' ((x : ℤ) + k - u) ((x : ℤ) + ρ) = z u := by
    unfold winDiff
    simp only [hz]
    rw [show (p : ℤ) + 1 + ((x : ℤ) + k - u) = x₁ - u by omega,
      show (p' : ℤ) + 1 + ((x : ℤ) + k - u) = x₂ - u by omega,
      show (p : ℤ) + 1 + ((x : ℤ) + ρ) = J₁ by omega,
      show (p' : ℤ) + 1 + ((x : ℤ) + ρ) = J₂ by omega]
  have a2 : winDiff h h' hreach hreach' p p' ((x : ℤ) + k + t - e)
      ((x : ℤ) + k + t - e + ρ - k + u) = m u := by
    unfold winDiff
    simp only [hm]
    rw [show (p : ℤ) + 1 + ((x : ℤ) + k + t - e) = I₁ by omega,
      show (p' : ℤ) + 1 + ((x : ℤ) + k + t - e) = I₂ by omega,
      show (p : ℤ) + 1 + ((x : ℤ) + k + t - e + ρ - k + u) = I₁ + (T + u) by omega,
      show (p' : ℤ) + 1 + ((x : ℤ) + k + t - e + ρ - k + u) = I₂ + (T + u) by omega]
  have nX : Q u (r - (x + ρ - e) - u) = -Q u (x + ρ - e) := refl u hu' _ fun c' => nJ (by
    rw [c'.2.1, sub_self])
  rw [a1, a2, aI₁ u hu', (aT u hu').1, aJ₁ u hu', nX,
    show s + ((x : ZMod b) + k - u) = s + x + k - u by ring]
  ring

end SkewExistenceAyb.ClosingInternal
