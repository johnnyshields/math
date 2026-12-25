/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Comparison
import SkewExistenceAyb.Slab.RowJoin

/-!
# The agreement off the compared windows, from the passage through a head

`lem:short-slab`: `short_slab_of_domains` asks that the two domains agree off the compared
windows.  Through a head this is `passage_of_upper`, read in the two domains.

* `board_ent_window`: an entry of a domain inside a window of its word is the window kernel.
* `ent_eq_of_passage`: the two domains agree at every entry of the passage windows whose row is
  after the opening of the head, in the coordinates of the compared windows.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words

variable {F G F' G' : Diagram} {l l' n e c : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- An entry of a domain inside a window of its word is the entry of the window kernel. -/
theorem board_ent_window {q : ℕ} (v : Window h.left h.span_left q n) (i j : Fin n) :
    (h.board e hreach).ent ((q : ℤ) + 1 + i.val) ((q : ℤ) + 1 + j.val) = wK v i j := by
  have := v.le
  have := i.isLt
  have := j.isLt
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - _)
    = SkewExistenceAyb.ent (cM h.left h.span_left) (q + 1 + i.val) (l - (q + 1 + j.val))
  unfold cint
  rw [ite_eq_left (by omega), show ((q : ℤ) + 1 + i.val).toNat = q + 1 + i.val by omega,
    show ((l : ℤ) - ((q : ℤ) + 1 + j.val)).toNat = l - (q + 1 + j.val) by omega]

/-- **The domains agree through a head.**  The passage windows start at `s + 1`, `s' + 1`, at the
offset `o` from the compared windows of the two domains. -/
theorem ent_eq_of_passage {g k N s s' p p' : ℕ} {o : ℤ} (os : (s : ℤ) = p + o)
    (os' : (s' : ℤ) = p' + o) {R : Diagram} {hR : IsConnectedSkew R} {hN : span R = N}
    (w : Window h.left h.span_left s (g + (c + 1 + k)))
    (w' : Window h'.left h'.span_left s' (g + (c + 1 + k)))
    (pre : Window h.left h.span_left s g) (pre' : Window h'.left h'.span_left s' g)
    (tail : Window h.left h.span_left (s + 1 + g + c) k)
    (tail' : Window h'.left h'.span_left (s' + 1 + g + c) k)
    (root : Window hR hN c k)
    (units : CommonUnits hR h.left (g + (c + 1 + k)))
    (units' : CommonUnits hR h'.left (g + (c + 1 + k)))
    (before : ∀ i j : Fin g, i ≤ j → wK pre i j = wK pre' i j)
    (after : ∀ i j : Fin k, i ≤ j → wK tail i j = wK root i j)
    (after' : ∀ i j : Fin k, i ≤ j → wK tail' i j = wK root i j)
    (head : ∀ t ≤ c, (s + 1 + g + t ∈ boundaryY F → t ∈ boundaryY R) ∧
      (t ∈ boundaryX R → t ≠ span R →
        s + 1 + g + t ∈ boundaryX F ∧ s + 1 + g + t ≠ span F))
    (head' : ∀ t ≤ c, (s' + 1 + g + t ∈ boundaryY F' → t ∈ boundaryY R) ∧
      (t ∈ boundaryX R → t ≠ span R →
        s' + 1 + g + t ∈ boundaryX F' ∧ s' + 1 + g + t ≠ span F'))
    {a a' : Fin (g + (c + 1 + k))} (ha : g < a.val) :
    (h.board e hreach).ent ((p : ℤ) + 1 + (o + a.val)) ((p : ℤ) + 1 + (o + a'.val))
      = (h'.board e hreach').ent ((p' : ℤ) + 1 + (o + a.val))
          ((p' : ℤ) + 1 + (o + a'.val)) := by
  have H := passage_of_upper w w' pre pre' tail tail' root units units' before after after' head
    head' (i := a) (j := a') ha
  rw [← board_ent_window (e := e) (hreach := hreach) w,
    ← board_ent_window (e := e) (hreach := hreach') w'] at H
  rw [show (p : ℤ) + 1 + (o + a.val) = (s : ℤ) + 1 + a.val by omega,
    show (p : ℤ) + 1 + (o + a'.val) = (s : ℤ) + 1 + a'.val by omega,
    show (p' : ℤ) + 1 + (o + a.val) = (s' : ℤ) + 1 + a.val by omega,
    show (p' : ℤ) + 1 + (o + a'.val) = (s' : ℤ) + 1 + a'.val by omega]
  exact H

end SkewExistenceAyb.Slab
