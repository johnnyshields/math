/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellAssembly
import SkewExistenceAyb.Wide.Main

/-!
# The diagonal entries at positive displacement, from the lists of the pair

`subsec:reverse-masks`, items no wider than the step: the lists of the two words are the profiles
of the pair, so their growth is that of the chain.

* `shifted_grow`: the growth of the lists `F_v(t) = Φ_v(t + v - H)`.
* `stationary_shifted`: the diagonal entries of the cells agree and the private labels are
  stationary.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Wide SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset

variable {N n g H q M d d' L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
  {φ : PowerSeries HField} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}

/-- **The growth of the lists** `F_v(t) = Φ_v(t + v - H)`: a translation preserving the lists
below a grade exceeds it, and one preserving all of them is zero. -/
theorem shifted_grow [NeZero d] [NeZero g] (C : Chain H d g B₀ Φ) {Fp : ℕ → ZMod g → HField}
    (eq : ∀ v < g, ∀ s : ZMod g, Fp v s = Φ v (s + v - H)) :
    (∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (Fp v) x) → n < x.val) ∧
    ∀ x : ZMod g, (∀ v < g, Function.Periodic (Fp v) x) → x = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have shift : ∀ v < g, ∀ x : ZMod g, Function.Periodic (Fp v) x →
      Function.Periodic (Φ v) x := fun v vg x p z => by
    have := p (z - v + H)
    rw [eq v vg, eq v vg] at this
    rwa [show z - v + H + x + v - H = z + x by ring,
      show z - v + H + v - H = z by ring] at this
  obtain ⟨m, D, G⟩ := C.growth
  have val : ∀ (e : ℕ) (he : e ∣ g) (x : ZMod g),
      ZMod.castHom he (ZMod e) x = (x.val : ZMod e) := fun e he x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have climb : ∀ (n : ℕ) (x : ZMod g), 0 < n → n ≤ g → x ≠ 0 → x.val ≤ n →
      (∀ v < n, Function.Periodic (Fp v) x) → False := by
    intro n x n0 ng x0 xn per
    have v0 : 0 < x.val := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
    have all : ∀ i ≤ m, D i ∣ x.val := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [G.base, ← ZMod.natCast_eq_zero_iff, ← val d C.dvd x]
        refine C.least _ fun s => ?_
        obtain ⟨z, rfl⟩ := ZMod.castHom_surjective C.dvd s
        have p := shift 0 g0 x (per 0 n0) z
        rwa [C.lead, C.lead, map_add] at p
      | succ i ih =>
        intro hi
        have dv := ih (by omega)
        have le : D i ≤ x.val := Nat.le_of_dvd v0 dv
        refine G.least i (by omega) x.val dv fun v _ vD y _ => ?_
        rw [ZMod.natCast_zmod_val]
        exact shift v (by omega) x (per v (by omega)) y
    have := Nat.le_of_dvd v0 (G.top ▸ all m le_rfl)
    have := ZMod.val_lt x
    omega
  refine ⟨fun n n0 ng x x0 per => ?_, fun x per => ?_⟩
  · by_contra c
    exact climb n x n0 ng.le x0 (by omega) per
  · by_contra c
    exact climb g x g0 le_rfl c (ZMod.val_lt x).le per

/-- **The diagonal entries at positive displacement, no item wider than the step**
(`subsec:reverse-masks`): from the stable step, the lists with their growth chain and the
repetition of the word near both ends, the diagonal entries of the cells agree and the private
labels are stationary. -/
theorem stationary_shifted [NeZero d] [NeZero g] (S : AtStable g H q M h hr)
    (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0)
    {hdg : d' ∣ g} {Bl : ZMod d' → HField} (Ld : Leading hdg Bl (stableList g H h hr) H)
    (blank : ∀ j ≤ H, Bl (-(j : ZMod d')) = 0)
    (L : Lists h.turn H g Φ) (C : Chain H d g B₀ Φ)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁) :
    (∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a)) ∧
    StationaryPrivate F g := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg := T.H_lt
  have five := T.five
  obtain ⟨Φ', -, L', C', odd⟩ := exists_reflected L C (by omega) T.dvd
  have list : ∀ v < g, ∀ s : ZMod g, shiftedList g H h hr v s = Φ' v (s + v - H) := by
    intro v vg s
    unfold shiftedList stableList
    set z : ZMod g := s + v - H with hz
    split_ifs with c
    · rw [c.1]
      rcases c.2 with e | e
      · have o := odd H Hg 0
        rw [sub_self, sub_zero] at o
        have : (2 : HField) * Φ' H 0 = 0 := by linear_combination o
        rw [e]
        exact ((mul_eq_zero.1 this).resolve_left two_ne_zero).symm
      · rw [e, C'.lead, map_zero]
        have := C'.blank 0 (Nat.zero_le _)
        rw [Nat.cast_zero, neg_zero] at this
        exact this.symm
    have zv := ZMod.val_lt z
    have cast : ((2 * g + z.val : ℕ) : ZMod g) = z := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ZMod.natCast_zmod_val]
    have off : ((2 * g + z.val : ℕ) : ZMod g) ≠ 0 ∨ v ≠ H := by
      by_cases e : v = H
      · exact Or.inl (by rw [cast]; exact fun q => c ⟨q, Or.inl e⟩)
      · exact Or.inr e
    have a := L'.arms v vg (2 * g + z.val) (by omega) (by omega) (by omega) off
    change armF (SkewExistenceAyb.ent h.turn.xM) N H v (2 * g + z.val) = _
    rw [armF, ite_eq_left (by omega), a, cast]
  have G := shifted_grow C' list
  have diag := cellDiff_shifted_diag S T hblank Ld blank R R' G.1 G.2 (M := M)
  have cells : ∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a) := fun k hk a a0 ag => by
    have := diag ⟨k, hk⟩ a a0 ag
    exact sub_eq_zero.1 this
  exact ⟨cells, S.stationary_of_diag cells⟩

end SkewExistenceAyb.Placements
