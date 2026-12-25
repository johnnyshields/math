/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellCopies
import SkewExistenceAyb.Placements.CellShifted
import SkewExistenceAyb.Placements.CellSteps

/-!
# The delay-zero test at positive displacement

`subsec:reverse-masks`: the row at `n = 0` on two words.  `eq:simultaneous-change` enters as a
hypothesis: the leading list vanishes at a changed position and `H` sites after it.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset

/-- A function whose nonzero values are preserved backwards by a translation of a finite group is
periodic. -/
theorem periodic_of_backward {G K : Type*} [AddGroup G] [Finite G] [Zero K] (F : G → K) (a : G)
    (back : ∀ t, F (t + a) ≠ 0 → F t = F (t + a)) : Function.Periodic F a := by
  intro t
  by_cases ht : F t = 0
  · by_contra c
    rw [ht] at c
    exact c ((back t c).symm.trans ht)
  have maps : Set.MapsTo (fun s => s + -a) {s | F s = F t} {s | F s = F t} := fun s hs => by
    have := back (s + -a) (by
      rw [neg_add_cancel_right, show F s = F t from hs]
      exact ht)
    rw [neg_add_cancel_right] at this
    exact this.trans hs
  have inj : Set.InjOn (fun s => s + -a) {s | F s = F t} := fun x _ y _ e => add_right_cancel e
  have onto : Set.SurjOn (fun s => s + -a) {s | F s = F t} {s | F s = F t} :=
    (((Set.toFinite _).injOn_iff_bijOn_of_mapsTo maps).1 inj).surjOn
  obtain ⟨s, hs, e⟩ := onto (show t ∈ {s | F s = F t} from rfl)
  have : s = t + a := by rw [← e, neg_add_cancel_right]
  exact this ▸ hs

variable {N n g H q M d L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {φ : PowerSeries HField}

/-- The cell differences as entries of the board, at any displacement. -/
theorem board_cellDiff (S : AtStable g H q M h hr) (k k₀ : Fin M) (r j : ℕ) (rg : r < g)
    (jg : j < g) :
    (h.turn.board H hr).ent ((k.val * g + r : ℕ) : ℤ) (k.val * g + j : ℕ)
      - (h.turn.board H hr).ent ((k₀.val * g + r : ℕ) : ℤ) (k₀.val * g + j : ℕ)
      = cellDiff g h k r j - cellDiff g h k₀ r j := by
  have inrange : ∀ m s : ℕ, m < M → s < g → m * g + s ≤ N := fun m s mM sg => by
    have : (m + 1) * g ≤ M * g := Nat.mul_le_mul_right _ mM
    rw [Nat.add_mul, Nat.one_mul] at this
    have := S.span
    omega
  have bent : ∀ x y : ℕ, y ≤ N → (h.turn.board H hr).ent x y
      = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - y) := by
    intro x y yN
    change cint _ (x : ℤ) ((N : ℤ) - y) = _
    unfold cint
    rw [ite_eq_left (by omega), Int.toNat_natCast, show ((N : ℤ) - y).toNat = N - y by omega]
    rfl
  rw [bent _ _ (inrange _ _ k.isLt jg), bent _ _ (inrange _ _ k₀.isLt jg)]
  unfold cellDiff
  ring

/-- **The step at delay zero** at positive displacement: a diagonal change at `a` makes `a` a
period of the leading list.  `simul` is `eq:simultaneous-change`. -/
theorem cell_zero_shifted [NeZero g] (S : AtStable g H q M h hr) (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0)
    {hdg : d ∣ g} {Bl : ZMod d → HField} (L : Leading hdg Bl (stableList g H h hr) H)
    (blank : ∀ j ≤ H, Bl (-(j : ZMod d)) = 0)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁)
    (simul : ∀ (k : Fin M) x, 0 < x → x < g → cellDiff g h k x x ≠ 0 →
      shiftedList g H h hr 0 x = 0 ∧ shiftedList g H h hr 0 ((x : ZMod g) + H) = 0)
    (k : Fin M) (a : ℕ) (a0 : 0 < a) (ag : a < g) (change : cellDiff g h k a a ≠ 0) :
    Function.Periodic (shiftedList g H h hr 0) (a : ZMod g) := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg := T.H_lt
  have C := cellBoard_shifted S T hblank
  obtain ⟨m₀, m00, m0M, zero, inner⟩ := cells_interior S R R'
  have k0 : 0 < k.val := Nat.pos_of_ne_zero fun c => change (by
    unfold cellDiff
    rw [c, Nat.zero_mul, Nat.zero_add, sub_self])
  obtain ⟨k', k'0, k'M, copy⟩ := inner k k0
  have change' : cellDiff g h k' a a ≠ 0 := by rwa [← copy a a a0 ag a0 ag]
  set F₀ := shiftedList g H h hr 0 with hF
  have Fa : F₀ a = 0 := (simul k' a a0 ag change').1
  have FH : F₀ H = 0 := shiftedList_blank L blank le_rfl
  refine periodic_of_backward F₀ _ fun s ne => ?_
  have cast : ((s.val : ℕ) : ZMod g) = s := ZMod.natCast_zmod_val s
  have sg := ZMod.val_lt s
  set t := s.val with ht
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun c => ne ?_
    rw [← cast, c, Nat.cast_zero, zero_add, Fa]
  -- the omitted destinations are blank
  have far : H < a + t := by
    by_contra c
    refine ne ?_
    rw [← cast, ← Nat.cast_add, add_comm]
    exact shiftedList_blank L blank (by omega)
  set x := a + t - H with hx
  have cx : (x : ZMod g) + H = s + a := by
    rw [hx, Nat.cast_sub far.le, Nat.cast_add, cast]
    ring
  have off : ¬g ∣ x := fun c => by
    refine ne ?_
    rw [← cx, (ZMod.natCast_eq_zero_iff _ _).2 c, zero_add]
    exact FH
  have split : ∀ m, m + 2 ≤ M → ∀ u, g ≤ u →
      (h.turn.board H hr).ent ((m * g + a + 0 + t - H : ℕ) : ℤ)
        ((m * g + a + t + u - H : ℕ) : ℤ) = 0 := by
    intro m hm u ug
    have e1 : ((m * g + a + t + u - H : ℕ) : ℤ) = ((m * g + a + 0 + t - H : ℕ) : ℤ) + u := by
      omega
    rw [e1]
    rcases ug.lt_or_eq with big | eq
    · exact C.large _ _ big
    set y := m * g + a + 0 + t - H with hy
    have ey : y = m * g + x := by omega
    refine C.meet _ _ (by omega) ⟨((y / g + 1 : ℕ) : ℤ), ?_, ?_⟩ (Or.inl fun c => off ?_)
    iterate 2
      have h1 := Nat.div_add_mod y g
      have h2 := Nat.mod_lt y g0
      have e2 : (y / g + 1) * g = g * (y / g) + g := by ring
      exact_mod_cast (by omega)
    have c' := Int.natCast_dvd_natCast.1 c
    rw [ey, Nat.dvd_add_right (dvd_mul_left g m)] at c'
    exact c'
  have row := C.row (n := 0) (a := a) (t := t) (k := k'.val) (k₀ := m₀.val) (δ := H) rfl a0 far
    (by omega) (by omega) t0 (by omega) (by rwa [Nat.add_zero, ← hx]) k'M m0M
    (Or.inr ⟨k'0, m00⟩) split
  simp only [zero_add, sum_range_one, Nat.add_zero, Nat.sub_zero, Nat.cast_zero,
    add_zero, sub_zero] at row
  have e3 : ∀ m : ℕ, m * g + a + t - H = m * g + x := fun m => by omega
  have e4 : ∀ m : ℕ, m * g + a + t + 0 - H = m * g + x := fun m => by omega
  simp only [e3, Nat.add_zero] at row
  -- the two differences
  have xg2 : x < g ∨ g < x := by
    rcases lt_trichotomy x g with c | c | c
    · exact Or.inl c
    · exact absurd (c ▸ dvd_refl g) off
    · exact Or.inr c
  have D0 : (h.turn.board H hr).ent ((k'.val * g + a : ℕ) : ℤ) (k'.val * g + a : ℕ)
      - (h.turn.board H hr).ent ((m₀.val * g + a : ℕ) : ℤ) (m₀.val * g + a : ℕ)
        = cellDiff g h k' a a := by
    rw [board_cellDiff S k' m₀ a a ag ag, zero a a a0 ag a0 ag, sub_zero]
  rw [D0] at row
  set E := (h.turn.board H hr).ent ((k'.val * g + x : ℕ) : ℤ) (k'.val * g + x : ℕ)
      - (h.turn.board H hr).ent ((m₀.val * g + x : ℕ) : ℤ) (m₀.val * g + x : ℕ) with hE
  -- a nonzero destination has no diagonal change
  have E0 : E = 0 := by
    by_contra c
    have key : ∀ (k₁ k₂ : Fin M) (y : ℕ), 0 < y → y < g → (y : ZMod g) = x →
        cellDiff g h k₁ y y - cellDiff g h k₂ y y ≠ 0 → False := by
      intro k₁ k₂ y y0 yg cy c'
      have : cellDiff g h k₁ y y ≠ 0 ∨ cellDiff g h k₂ y y ≠ 0 := by
        by_contra o
        push Not at o
        exact c' (by rw [o.1, o.2, sub_self])
      refine ne ?_
      rw [← cx, ← cy]
      rcases this with c1 | c1
      · exact (simul k₁ y y0 yg c1).2
      · exact (simul k₂ y y0 yg c1).2
    rcases xg2 with lo | hi
    · rw [hE, board_cellDiff S k' m₀ x x lo lo] at c
      exact key k' m₀ x (by omega) lo rfl c
    have x2 : x < 2 * g := by omega
    have k'1 : k'.val + 1 < M := by omega
    have m01 : m₀.val + 1 < M := by omega
    have up : ∀ m : ℕ, m * g + x = (m + 1) * g + (x - g) := fun m => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hE, up, up, board_cellDiff S ⟨_, k'1⟩ ⟨_, m01⟩ (x - g) (x - g) (by omega) (by omega)]
      at c
    refine key _ _ (x - g) (by omega) (by omega) ?_ c
    rw [Nat.cast_sub hi.le, ZMod.natCast_self, sub_zero]
  rw [E0, mul_zero, add_zero] at row
  have z := (mul_eq_zero.1 row).resolve_right change'
  rw [sub_eq_zero] at z
  rw [add_comm s, ← cast]
  exact z.symm

end SkewExistenceAyb.Placements
