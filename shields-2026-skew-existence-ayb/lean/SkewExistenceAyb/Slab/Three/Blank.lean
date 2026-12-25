/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Three.Final

/-!
# The zeros of the lists at missing positions, and the short slab without them

The zeros of the lists at the positions missing before the opening follow from a cut before the
second head on both words of the comparison: at a later copy of the same residue the arm crosses
it.

* `blank_of_reads`: `Q_u(-v) = 0` for `u < v ≤ e - c`.
* `short_slab`: `lem:short-slab` with that hypothesis discharged.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix

variable {F G F' G' : Diagram} {l l' m m' e b c d : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- **The zeros at missing positions** follow from the head cuts and `eq:slab-period`. -/
theorem blank_of_reads {Q : ℕ → ZMod b → HField} (hlm : l = m * b + c) (m2 : 2 ≤ m)
    (hcb : c < b) (eb : e < b) (cuts : HeadCuts F l b c)
    (cutG : IsCut G (b - 1))
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q) :
    ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0 := by
  intro u hu v uv ve
  have mb := Nat.mul_le_mul_right b m2
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i + v = b + u := ⟨b + u - v, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + i + e = l + u := ⟨l + u - e - i, by omega⟩
  have res : (i : ZMod b) - u = -(v : ZMod b) := by
    have z := congrArg (Nat.cast : ℕ → ZMod b) hi
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add] at z
    linear_combination z
  have inonzero : (i : ZMod b) ≠ 0 := by
    intro z
    rw [ZMod.natCast_eq_zero_iff] at z
    have : i = 0 := by
      have h1 : i < b := by omega
      exact Nat.eq_zero_of_dvd_of_lt z h1
    omega
  have il : i ≤ l := by omega
  have r := reads u hu i il (show u ≤ i + e by omega) (show i + e ≤ l + u by omega)
    fun c' => inonzero c'.2.2
  rw [res] at r
  rw [← r]
  -- the arm is an interval crossing the cut before the second head, on both words
  have hs := h.span_left
  have hs' := h.span_right
  have arm : (h.board e hreach).arm u i = SkewExistenceAyb.ent h.xM i j := by
    change armF (SkewExistenceAyb.ent h.xM) l e u i = _
    rw [armF, ite_eq_left (by omega), show l + u - e - i = j by omega]
  have cut1 : IsCut F (b - 1) := by
    have := cuts.before 1 le_rfl (by omega)
    rwa [one_mul] at this
  have zero : ∀ {E : Diagram} (hE : IsConnectedSkew E) (hl : span E = l), IsCut E (b - 1) →
      SkewExistenceAyb.ent (cM hE hl) i j = 0 := by
    intro E hE hl cut
    have := cM_eq_zero_of_cut hE hl cut (i := i) (j := l - j) (by omega) (by omega) (by omega)
    rwa [show l - (l - j) = j by omega] at this
  have sub : SkewExistenceAyb.ent h.xM i j = SkewExistenceAyb.ent (cM h.right h.span_right) i j
      - SkewExistenceAyb.ent (cM h.left h.span_left) i j := by
    unfold SkewExistenceAyb.ent
    by_cases hij : i < l + 1 ∧ j < l + 1
    · rw [dite_eq_left hij, dite_eq_left hij, dite_eq_left hij]
      rfl
    · rw [dite_eq_right hij, dite_eq_right hij, dite_eq_right hij, sub_zero]
  rw [arm, sub, zero h.right h.span_right cutG, zero h.left h.span_left cut1, sub_zero]

/-- **`lem:short-slab` without the zeros at missing positions** as a hypothesis: the partner of
each word is also cut before the second head. -/
theorem short_slab [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (m3 : 3 ≤ m) (m3' : 3 ≤ m')
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c) (cutG : IsCut G (b - 1))
    (units : CommonUnits h.left h'.left b)
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : HeadBounds F F l b c) (bounds' : HeadBounds F F' l' b c)
    (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (rbounds' : HeadBounds (rotate F) (rotate F') l' b c)
    (placed : ∀ j < m, ∀ w : Window h.left h.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧
        ∀ w₁ : Window h.left h.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    (placed' : ∀ j < m', ∀ w : Window h'.left h'.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m' ∧
        ∀ w₁ : Window h'.left h'.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁)
    {j j' : ℕ} (hj : j < m) (hj' : j' < m')
    (w₀ : Window h.left h.span_left (j * b + c) (b - c - 1))
    (w₀' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)) :
    wK w₀ = wK w₀' ∧ wS w₀ = wS w₀' ∧ wP w₀ = wP w₀' := by
  have eb : e < b := lt_of_lt_of_le hQ.e_lt (Nat.le_of_dvd hQ.b_pos hQ.d_dvd)
  exact short_slab_of_assumptions hQ c0 hcd hcb hlm hlm' m3 m3' cuts cuts' units reads reads'
    upper hgrowth (blank_of_reads hlm (by omega) hcb eb cuts cutG reads) masks rmasks bounds
    bounds' rbounds rbounds' placed placed' hj hj' w₀ w₀'

end SkewExistenceAyb.Slab.Three
