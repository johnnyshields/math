/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellRowWords

/-!
# The two words at positive displacement

`subsec:reverse-masks`: the lists `F_u(t) = [X]_{t+u-H,t}`, their reflection about `H - u`, the
`CellBoard` of reach `H`, and the period and blanks of the leading list.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset

variable {N n g H q M d : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {φ : PowerSeries HField}

/-- The lists `F_v(s) = [Y]_{s+v-H,s}`. -/
noncomputable def shiftedList (g H : ℕ) (h : Coequal F B N)
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (v : ℕ) (s : ZMod g) :
    HField :=
  stableList g H h hr v (s + v - H)

/-- `F_v(H - v - s) = -F_v(s)`. -/
theorem shiftedList_skew [NeZero g] (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0) {v : ℕ} (vg : v < g)
    (s : ZMod g) : shiftedList g H h hr v (H - v - s) = -shiftedList g H h hr v s := by
  have := stableList_reflect T hblank vg (s + v - H)
  rw [show (v : ZMod g) - H - (s + v - H) = -s by ring] at this
  unfold shiftedList
  rwa [show (H : ZMod g) - v - s + v - H = -s by ring]

/-- **The `CellBoard` of two words** at displacement `H`. -/
theorem cellBoard_shifted [NeZero g] (S : AtStable g H q M h hr) (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0) :
    CellBoard g M (shiftedList g H h hr) (h.turn.board H hr) := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have h5 := T.five
  have gdvd : g ∣ N := T.dvd
  have Hg := T.H_lt
  have out : ∀ (x : ℤ) (R : ℕ), ¬(0 ≤ x ∧ x + R ≤ N) →
      (h.turn.board H hr).ent x (x + R) = 0 := by
    intro x R hx
    change cint _ x ((N : ℤ) - (x + R)) = 0
    unfold cint
    exact ite_eq_right (by omega)
  refine ⟨Hg, S.span, fun u ug i il ui o o' => ?_, fun v vg s => shiftedList_skew T hblank vg s,
    fun x R R1 meet o => ?_, fun R y y' R1 Rg y0 yl y0' yl' c o => ?_, fun x R gR => ?_,
    fun a b a' b' k hX => h.turn.board_deriv_congr hr hX⟩
  · change u ≤ i + H at ui
    change u = 0 ∨ u = H → ¬g ∣ i at o
    change u = 0 → i + H ≠ g at o'
    change (h.turn.board H hr).arm u i = stableList g H h hr u ((i : ZMod g) - u + H + u - H)
    rw [show (i : ZMod g) - u + H + u - H = i by ring]
    have il' : i ≤ N := il
    by_cases gi : g ≤ i
    · exact arm_eq_stableList T ug gi il' fun c => o c.symm
    set j := N + u - H - i with hj
    have sk := (h.turn.board H hr).arm_skew (u := u) (i := i) (j := j)
      (show i + j + H = N + u by omega)
    have nj : u = H ∨ u = 0 → ¬g ∣ j := by
      intro c d
      rcases c with c | c
      · have d' : g ∣ N - i := by rwa [show j = N - i by omega] at d
        have := Nat.dvd_sub gdvd d'
        rw [show N - (N - i) = i by omega] at this
        exact o (Or.inr c) this
      · have d' : g ∣ N - (H + i) := by rwa [show j = N - (H + i) by omega] at d
        have dHi := Nat.dvd_sub gdvd d'
        rw [show N - (N - (H + i)) = H + i by omega] at dHi
        obtain ⟨k, hk⟩ := dHi
        have k2 : k < 2 := by
          by_contra c2
          have := Nat.mul_le_mul_left g (not_lt.1 c2)
          omega
        interval_cases k
        · have i0 : i = 0 := by omega
          exact o (Or.inl c) (i0 ▸ dvd_zero g)
        · exact o' c (by omega)
    have cj : (j : ZMod g) = (u : ZMod g) - H - i := by
      rw [hj, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ _).2 gdvd, zero_add]
    rw [sk, arm_eq_stableList T ug (by omega) (by omega) nj, cj,
      stableList_reflect T hblank ug, neg_neg]
  · by_cases v : 0 ≤ x ∧ x + R ≤ N
    swap
    · exact out x R v
    obtain ⟨a, ha⟩ : ∃ a : ℕ, x = a := ⟨x.toNat, by omega⟩
    subst ha
    obtain ⟨j, h1, h2⟩ := meet
    have j0 : 0 ≤ j := by
      by_contra c
      have : j * (g : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by exact_mod_cast g0)
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, by omega⟩
    subst hm
    change entry h.turn hr R a = 0
    rw [AtStable.entry_cM (h := h) (hr := hr) (by omega)]
    by_cases big : R ≤ g
    swap
    · have short : ShortItems F g := S.short
      exact (AtStable.entry_cM (h := h) (hr := hr) (a := a) (T := R) (by omega)).symm.trans
        (large_of_short (hreach := hr) short R a (not_le.1 big) v)
    refine S.vanish (j := m) R1 big (by exact_mod_cast h1) (by exact_mod_cast h2) (by omega) ?_
    rcases o with o | o
    · exact Or.inl fun d => o (by exact_mod_cast d)
    · exact Or.inr fun d => o (by exact_mod_cast d)
  · refine S.same R R1 Rg y y' y0 yl y0' yl' c ?_
    rcases o with o | o
    · exact Or.inl fun d => o ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d)
    · refine Or.inr fun d => o ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
      push_cast
      exact d
  · by_cases v : 0 ≤ x ∧ x + R ≤ N
    swap
    · exact out x R v
    have short : ShortItems F g := S.short
    exact large_of_short (hreach := hr) short R x gR v

/-- The leading list `F_0` has period `d`. -/
theorem shiftedList_lead {hdg : d ∣ g} {Bl : ZMod d → HField}
    (L : Leading hdg Bl (stableList g H h hr) H) :
    Function.Periodic (shiftedList g H h hr 0) (d : ZMod g) := by
  intro s
  unfold shiftedList
  rw [L.lead, L.lead]
  congr 1
  rw [Nat.cast_zero, add_zero, add_zero, map_sub, map_add, map_natCast, ZMod.natCast_self,
    add_zero, map_sub]

/-- `F_0` is blank on `0, ..., H`. -/
theorem shiftedList_blank {hdg : d ∣ g} {Bl : ZMod d → HField}
    (L : Leading hdg Bl (stableList g H h hr) H) (blank : ∀ j ≤ H, Bl (-(j : ZMod d)) = 0)
    {j : ℕ} (jH : j ≤ H) : shiftedList g H h hr 0 j = 0 := by
  unfold shiftedList
  rw [L.lead, Nat.cast_zero, add_zero]
  have e : (ZMod.castHom hdg (ZMod d)) ((j : ZMod g) - H) = -((H - j : ℕ) : ZMod d) := by
    rw [map_sub, map_natCast, map_natCast, Nat.cast_sub jH]
    ring
  rw [e, blank _ (Nat.sub_le _ _)]

/-- Every period of the lists of costs below `n > 0` is a multiple of `d`. -/
theorem dvd_of_periodic [NeZero g] {hdg : d ∣ g} {Bl : ZMod d → HField}
    (L : Leading hdg Bl (stableList g H h hr) H) {x : ZMod g}
    (per : Function.Periodic (shiftedList g H h hr 0) x) : d ∣ x.val := by
  have : NeZero d := ⟨fun c => by
    have := L.H_lt
    omega⟩
  have z := L.least (ZMod.castHom hdg (ZMod d) x) fun i => by
    obtain ⟨y, hy⟩ := ZMod.castHom_surjective hdg i
    have := per (y + H)
    unfold shiftedList at this
    rw [L.lead, L.lead, Nat.cast_zero, add_zero, add_zero] at this
    rwa [show y + H + x - H = x + y by ring, show y + (H : ZMod g) - H = y by ring, map_add,
      hy] at this
  rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := hdg)]

end SkewExistenceAyb.Placements
