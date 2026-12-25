/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellRow
import SkewExistenceAyb.Placements.DelayWords
import SkewExistenceAyb.Placements.FullLists
import SkewExistenceAyb.Placements.Idempotence

/-!
# The diagonal entries at displacement `0`

`subsec:empty-colors` on two words with `n = N`.  The two words give a `CellBoard`, on the board
and on its turn; compensated idempotence gives `B_x (c(x,x) - c(x',x')) = 0`; hence the step at
delay `0` and `eq:delayed-row`.  The diagonal entries of the cells agree given the two crossing
statements (`eq:hole-force` and the splitting by the changing phase), the copies of the two end
cells and the growth chain.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset

namespace CellBoard

variable {K : Type*} [CommRing K] {g M : ℕ} {Fp : ℕ → ZMod g → K} {B B' : Board K}

/-- The turned board. -/
theorem turned (C : CellBoard g M Fp B) (e' : B'.e = B.e) (l' : B'.l = B.l)
    (ent' : ∀ x j : ℤ, B'.ent x j = B.ent (B.l - j) (B.l - x))
    (arm' : ∀ u i, B'.arm u i = -B.arm u i)
    (deriv' : ∀ a b a' b' k, B'.X a b = B'.X a' b' → B'.deriv a b k = B'.deriv a' b' k) :
    CellBoard g M (fun v s => -Fp v s) B' := by
  have NZ : (g : ℤ) ∣ (B.l : ℤ) := by
    rw [C.span]
    exact ⟨M, by push_cast; ring⟩
  have e : ∀ (x : ℤ) (T : ℕ), B'.ent x (x + T)
      = B.ent (B.l - x - T) ((B.l - x - T) + T) := fun x T => by
    rw [ent']
    congr 1 <;> ring
  have off : ∀ (x : ℤ) (T : ℕ), (¬(g : ℤ) ∣ x ∨ ¬(g : ℤ) ∣ x + T) →
      ¬(g : ℤ) ∣ B.l - x - T ∨ ¬(g : ℤ) ∣ (B.l - x - T) + T := by
    rintro x T (o | o)
    · refine Or.inr fun c => o ?_
      have := NZ.sub c
      rwa [show (B.l : ℤ) - (B.l - x - T + T) = x by ring] at this
    · refine Or.inl fun c => o ?_
      have := NZ.sub c
      rwa [show (B.l : ℤ) - (B.l - x - T) = x + T by ring] at this
  refine ⟨e' ▸ C.reach, l' ▸ C.span, fun u ug i il ui o o' => ?_, fun v vg s => ?_,
    fun x T T1 meet o => ?_, fun T y y' T1 Tg y0 yl y0' yl' c o => ?_, fun x T gT => ?_, deriv'⟩
  · rw [e'] at ui o o' ⊢
    rw [arm', C.arms u ug i (l' ▸ il) ui o o']
  · rw [e', C.skew v vg]
  · rw [e]
    obtain ⟨j, h1, h2⟩ := meet
    obtain ⟨m, hm⟩ := NZ
    refine C.meet _ _ T1 ⟨m - j, ?_, ?_⟩ (off x T o)
    · rw [sub_mul, mul_comm m]; omega
    · rw [sub_mul, mul_comm m]; omega
  · rw [e, e]
    refine C.same T _ _ T1 Tg (by omega) (by omega) (by omega) (by omega) ?_ (off y T o)
    push_cast
    rw [c]
  · rw [e]
    exact C.large _ _ gT

end CellBoard

variable {N g q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {φ : PowerSeries HField}

/-- The lists `[Y]_{s+v,s}`. -/
noncomputable def wordList (g : ℕ) (h : Coequal F B N)
    (hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (v : ℕ) (s : ZMod g) :
    HField :=
  stableList g 0 h hr v (s + v)

theorem wordList_skew [NeZero g] (T : Stable N g 0 h hr φ) {v : ℕ} (vg : v < g) (s : ZMod g) :
    wordList g h hr v (-v - s) = -wordList g h hr v s := by
  have := stableList_reflect T (fun c => absurd c (by omega)) vg (s + v)
  rw [Nat.cast_zero, sub_zero, show (v : ZMod g) - (s + v) = -s by ring] at this
  unfold wordList
  rwa [show -(v : ZMod g) - s + v = -s by ring]

/-- **The `CellBoard` of two words** at displacement `0`. -/
theorem cellBoard [NeZero g] (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ) :
    CellBoard g M (wordList g h hr) (h.turn.board 0 hr) := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have h5 := T.five
  have gdvd : g ∣ N := T.dvd
  have out : ∀ (x : ℤ) (R : ℕ), ¬(0 ≤ x ∧ x + R ≤ N) →
      (h.turn.board 0 hr).ent x (x + R) = 0 := by
    intro x R hx
    change cint _ x ((N : ℤ) - (x + R)) = 0
    unfold cint
    exact ite_eq_right (by omega)
  have skew0 : ∀ v < g, ∀ s : ZMod g,
      wordList g h hr v (((0 : ℕ) : ZMod g) - v - s) = -wordList g h hr v s := fun v vg s => by
    rw [Nat.cast_zero, zero_sub]
    exact wordList_skew T vg s
  refine ⟨g0, S.span, fun u ug i il ui o _ => ?_, skew0,
    fun x R R1 meet o => ?_, fun R y y' R1 Rg y0 yl y0' yl' c o => ?_, fun x R gR => ?_,
    fun a b a' b' k hX => h.turn.board_deriv_congr hr hX⟩
  · change u ≤ i + 0 at ui
    change (h.turn.board 0 hr).arm u i = stableList g 0 h hr u ((i : ZMod g) - u + (0 : ℕ) + u)
    rw [Nat.cast_zero, add_zero, sub_add_cancel]
    have il' : i ≤ N := il
    have ex : ∀ j, (g ∣ i ↔ g ∣ j) → u = 0 ∨ u = 0 → ¬g ∣ j := fun j e c d =>
      o (show u = 0 ∨ u = 0 from c) (e.2 d)
    by_cases gi : g ≤ i
    · exact arm_eq_stableList T ug gi il' (ex i Iff.rfl)
    set j := N + u - i with hj
    have sk := (h.turn.board 0 hr).arm_skew (u := u) (i := i) (j := j)
      (show i + j + 0 = N + u by omega)
    have nj : u = 0 ∨ u = 0 → ¬g ∣ j := by
      intro c d
      have u0 : u = 0 := by tauto
      have d' : g ∣ N - i := by rwa [show j = N - i by omega] at d
      have := Nat.dvd_sub gdvd d'
      rw [show N - (N - i) = i by omega] at this
      exact o (show u = 0 ∨ u = 0 from Or.inl u0) this
    have cj : (j : ZMod g) = (u : ZMod g) - (0 : ℕ) - i := by
      rw [hj, Nat.cast_sub (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 gdvd,
        zero_add, Nat.cast_zero, sub_zero]
    rw [sk, arm_eq_stableList T ug (by omega) (by omega) nj, cj,
      stableList_reflect T (fun c => absurd c (by omega)) ug, neg_neg]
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

end SkewExistenceAyb.Placements
