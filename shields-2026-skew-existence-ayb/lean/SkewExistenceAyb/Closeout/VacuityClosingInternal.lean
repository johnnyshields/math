/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Domains

/-!
# The hypotheses of `internal_vanish_of_domains` force `d = b`

The turned domains are asked to read the same lists `Q` as the pair's own domains, while the arms
of the turn are the negatives.  So one step of the growth forces `Q = 0`, and then the growth
cannot leave `d`.
-/

namespace SkewExistenceAyb.Closeout

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
open SkewExistenceAyb.ClosingInternal Finset

variable {F G F' G' : Diagram} {l l' e b c d p p' : ℕ}

private theorem arm_rot {h : Coequal F G l}
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) (v i : ℕ) :
    (h.rot.board e (reach_rot hreach)).arm v i = -(h.board e hreach).arm v i := by
  change armF (SkewExistenceAyb.ent h.rot.xM) l e v i = -armF (SkewExistenceAyb.ent h.xM) l e v i
  unfold armF
  split_ifs
  · exact h.ent_rot _ _
  · rw [neg_zero]

/-- One pair of domains, the pair's and the turned one, reading the same `Q` with the free
columns, forces `Q = 0`. -/
theorem lists_zero_of_domains [NeZero b] {Q : ℕ → ZMod b → HField} {h : Coequal F G l}
    {h' : Coequal F' G' l'}
    {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
    {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0} {D D' n n' : ℕ}
    {q q' r r' : ℕ} (eb : e < b)
    (S : SlabDomains h h' hreach hreach' b c D n q q' Q)
    (T : SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D' n' r r' Q)
    (room : 2 * b ≤ n)
    (free : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e))
    (free' : ∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
      (h.rot.board e (reach_rot hreach)).arm u (l - c) = -Q u ((c : ZMod b) - e)) :
    ∀ u < b, ∀ z : ZMod b, Q u z = 0 := by
  intro u ub z
  have half : ∀ x : HField, x = -x → x = 0 := fun x hx => by
    have : (2 : HField) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have long := S.room
  by_cases exc : 0 < u ∧ (((c : ℤ) - e : ℤ) : ZMod b) + (u : ZMod b) = 0 ∧ z = (c : ZMod b) - e
  · obtain ⟨u0, ru, rfl⟩ := exc
    have ru' : ((c : ℤ) - e + u : ZMod b) = 0 := by
      push_cast at ru ⊢
      exact ru
    have h1 := free u ub u0 ru'
    have h2 := free' u ub u0 ru'
    rw [arm_rot hreach, h1, neg_neg] at h2
    exact half _ h2
  -- a representative in `[b, 2b)`
  obtain ⟨i, bi, ib, hi⟩ : ∃ i : ℕ, b ≤ i ∧ i < 2 * b ∧ (i : ZMod b) = z + (u : ZMod b) := by
    refine ⟨b + (z + (u : ZMod b)).val, by omega, ?_, ?_⟩
    · have := ZMod.val_lt (z + (u : ZMod b))
      omega
    · rw [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have hz : (i : ZMod b) - u = z := by rw [hi]; ring
  have off : ¬(0 < u ∧ (((c : ℤ) - e : ℤ) : ZMod b) + (u : ZMod b) = 0 ∧ (i : ZMod b) = 0) := by
    rintro ⟨u0, ru, i0⟩
    refine exc ⟨u0, ru, ?_⟩
    rw [i0] at hz
    rw [← hz, zero_sub]
    push_cast at ru ⊢
    linear_combination -ru
  have il : i ≤ l := by omega
  have r1 := S.reads u ub i il (show u ≤ i + e by omega) (show i + e ≤ l + u by omega) off
  have r2 := T.reads u ub i il (show u ≤ i + e by omega) (show i + e ≤ l + u by omega) off
  rw [hz] at r1 r2
  rw [arm_rot hreach, r1] at r2
  exact half _ r2.symm

/-- A growth with zero lists does not leave its base. -/
theorem step_of_zero [NeZero b] {Q : ℕ → ZMod b → HField} (zero : ∀ u < b, ∀ z, Q u z = 0)
    {D D' : ℕ} (Db : D ∣ b) (s : IsSucc c e Q D D') : D' = D := by
  refine Nat.dvd_antisymm ?_ s.dvd
  have mem : (D : ZMod b) ∈ H b D := AddSubgroup.mem_zmultiples _
  have D0 : 0 < D := Nat.pos_of_dvd_of_pos Db (Nat.pos_of_ne_zero (NeZero.ne b))
  have keeps : Preserves c e D Q (D : ZMod b) := fun u uD x _ => by
    have ub : u < b := lt_of_lt_of_le uD (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) Db)
    rw [zero u ub, zero u ub]
  have := s.least _ mem keeps
  have h2 := (mem_H s.dvd_b (D : ℤ)).1 (by exact_mod_cast this)
  exact_mod_cast h2

/-- A growth which leaves `d` has a first step. -/
theorem first_step {Q : ℕ → ZMod b → HField} {D : ℕ} (g : SlabStep b d c e Q D) (ne : D ≠ d) :
    ∃ D', IsSucc c e Q d D' := by
  induction g with
  | base => exact absurd rfl ne
  | @succ D D' _ s ih =>
    by_cases c' : D = d
    · exact ⟨D', c' ▸ s⟩
    · exact ih c'

/-- **The hypotheses of `internal_vanish_of_domains` are unsatisfiable when `d < b`.**  The
binders `hQ`, `growth`, `base`, `steps` are those of that theorem, `steps` cut down to the parts
used. -/
theorem internal_hypotheses_false [NeZero b] {Q : ℕ → ZMod b → HField} {h : Coequal F G l}
    {h' : Coequal F' G' l'}
    {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
    {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}
    (hQ : SlabLists b d c e Q) (growth : SlabStep b d c e Q b) (db : d < b)
    (base : OnGrid b c (winDiff h h' hreach hreach' p p') d)
    (steps : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' → D < b →
      OnGrid b c (winDiff h h' hreach hreach' p p') D →
      SlabDomains h h' hreach hreach' b c (D + (c - c % D)) (2 * b) p p' Q ∧
      SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c (D + (c - c % D))
        (2 * b) (l - (p + (c + 1) + 1)) (l' - (p' + (c + 1) + 1)) Q ∧
      (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
        (h.board e hreach).arm u (l - c) = -Q u ((c : ZMod b) - e)) ∧
      (∀ u < b, 0 < u → ((c : ℤ) - e + u : ZMod b) = 0 →
        (h.rot.board e (reach_rot hreach)).arm u (l - c) = -Q u ((c : ZMod b) - e))) :
    False := by
  obtain ⟨D', s⟩ := first_step growth db.ne'
  obtain ⟨S, T, free, free'⟩ := steps d D' .base s db base
  have eb : e < b := hQ.e_lt.trans db
  have zero := lists_zero_of_domains eb S T le_rfl free free'
  have stuck : ∀ D, SlabStep b d c e Q D → D = d := by
    intro D g
    induction g with
    | base => rfl
    | @succ D E _ s' ih =>
      have Db : D ∣ b := by
        rw [ih]
        exact hQ.d_dvd
      exact (step_of_zero zero Db s').trans ih
  exact db.ne (stuck b growth).symm

end SkewExistenceAyb.Closeout
