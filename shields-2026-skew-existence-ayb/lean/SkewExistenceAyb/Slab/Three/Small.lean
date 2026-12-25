/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Three.Final

/-!
# One and two slabs

The first slab of a word lies in its first end strip and the last slab in its last one, so these
two agree between words with equal end strips and common units, with no row equation.

* `first_slab_eq`, `last_slab_eq`.
* `short_slab_small`: for words of the same number `m ≤ 2` of slabs, the slabs agree one by one.

With two slabs this does not give the agreement of the two slabs of one word: the second has no
following slab, and `lem:short-slab` asks for a placement of it.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Offsets SkewExistenceAyb.Slab
  SkewGluing SkewRestorationClock.Words Finset Matrix

variable {F G F' G' : Diagram} {l l' m m' b c : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}

private lemma sub_window {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {M M' : ℕ} {hM : span A = M} {hM' : span B = M'} {s s' : ℕ}
    (v : Window hA hM 0 (b - 1)) (v' : Window hB hM' 0 (b - 1)) (mS : wS v = wS v')
    (mP : wP v = wP v') (units : CommonUnits hA hB (b - 1)) (hs : s = c) (hs' : s' = c)
    (w : Window hA hM s (b - c - 1)) (w' : Window hB hM' s' (b - c - 1)) : wK w = wK w' := by
  ext i j
  have := i.isLt
  have := j.isLt
  have H := ent_eq_of_windows v v' mS mP units (i := c + i.val) (j := c + j.val) (by omega)
    (by omega)
  change SkewExistenceAyb.ent (cM hA hM) (s + 1 + i.val) (M - (s + 1 + j.val))
    = SkewExistenceAyb.ent (cM hB hM') (s' + 1 + i.val) (M' - (s' + 1 + j.val))
  have e1 : s + 1 + i.val = 0 + 1 + (c + i.val) := by omega
  have e2 : s + 1 + j.val = 0 + 1 + (c + j.val) := by omega
  have e3 : s' + 1 + i.val = 0 + 1 + (c + i.val) := by omega
  have e4 : s' + 1 + j.val = 0 + 1 + (c + j.val) := by omega
  rw [e1, e2, e3, e4]
  exact H

/-- **The first slabs agree.** -/
theorem first_slab_eq (units : CommonUnits h.left h'.left (b - 1))
    (v : Window h.left h.span_left 0 (b - 1)) (v' : Window h'.left h'.span_left 0 (b - 1))
    (mS : wS v = wS v') (mP : wP v = wP v')
    (w : Window h.left h.span_left (0 * b + c) (b - c - 1))
    (w' : Window h'.left h'.span_left (0 * b + c) (b - c - 1)) : wK w = wK w' :=
  sub_window v v' mS mP units (by omega) (by omega) w w'

/-- **The last slabs agree.** -/
theorem last_slab_eq (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (hcb : c < b)
    (m0 : 0 < m) (m0' : 0 < m') (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (units : CommonUnits h.left h'.left (b - 1))
    (v : Window h.rot.left h.rot.span_left 0 (b - 1))
    (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)) (mS : wS v = wS v') (mP : wP v = wP v')
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    (w : Window h.left h.span_left ((m - 1) * b + c) (b - c - 1))
    (w' : Window h'.left h'.span_left ((m' - 1) * b + c) (b - c - 1)) : wK w = wK w' := by
  have slab : ∀ {L M : ℕ} {E E₀ : Diagram} (g : Coequal E E₀ L), HeadCuts E L b c →
      L = M * b + c → 0 < M → Window g.rot.left g.rot.span_left (0 * b + c) (b - c - 1) := by
    intro L M E E₀ g H hL M0
    have := Nat.le_mul_of_pos_left b M0
    exact slabWindow (H.rotate g.left g.span_left hcb) g.rot.left g.rot.span_left hcb 0
      (by omega)
  have r := slab h cuts hlm m0
  have r' := slab h' cuts' hlm' m0'
  have eq : wK r = wK r' := sub_window v v' mS mP (CommonUnits.rotate units) (by omega)
    (by omega) r r'
  have e1 := wK_rot_slab (e := 0) hlm hcb (j := 0) (j₂ := m - 1) (by omega) r w hreach
  have e2 := wK_rot_slab (e := 0) hlm' hcb (j := 0) (j₂ := m' - 1) (by omega) r' w' hreach'
  ext x y
  have := x.isLt
  have := y.isLt
  have E := congrFun (congrFun eq ⟨b - c - 1 - 1 - y.val, by omega⟩)
    ⟨b - c - 1 - 1 - x.val, by omega⟩
  rw [e1, e2] at E
  have i1 : (⟨b - c - 1 - 1 - (b - c - 1 - 1 - x.val), by omega⟩ : Fin (b - c - 1)) = x :=
    Fin.ext (by change b - c - 1 - 1 - (b - c - 1 - 1 - x.val) = x.val; omega)
  have i2 : (⟨b - c - 1 - 1 - (b - c - 1 - 1 - y.val), by omega⟩ : Fin (b - c - 1)) = y :=
    Fin.ext (by change b - c - 1 - 1 - (b - c - 1 - 1 - y.val) = y.val; omega)
  rwa [i1, i2] at E

/-- **Words of one or two slabs**: the slabs of the two words agree one by one. -/
theorem short_slab_small (hlm : l = m * b + c) (hlm' : l' = m * b + c) (hcb : c < b)
    (m2 : m ≤ 2) (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (units : CommonUnits h.left h'.left (b - 1))
    (v : Window h.left h.span_left 0 (b - 1)) (v' : Window h'.left h'.span_left 0 (b - 1))
    (mS : wS v = wS v') (mP : wP v = wP v')
    (rv : Window h.rot.left h.rot.span_left 0 (b - 1))
    (rv' : Window h'.rot.left h'.rot.span_left 0 (b - 1)) (rS : wS rv = wS rv')
    (rP : wP rv = wP rv')
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + 0 < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    {j : ℕ} (hj : j < m) (w : Window h.left h.span_left (j * b + c) (b - c - 1))
    (w' : Window h'.left h'.span_left (j * b + c) (b - c - 1)) : wK w = wK w' := by
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · exact first_slab_eq (h := h) (h' := h') units v v' mS mP w w'
  obtain rfl : j = 1 := by omega
  obtain rfl : m = 2 := by omega
  exact last_slab_eq hlm hlm' hcb (by omega) (by omega) cuts cuts' units rv rv' rS rP hreach
    hreach' w w'

end SkewExistenceAyb.Slab.Three
