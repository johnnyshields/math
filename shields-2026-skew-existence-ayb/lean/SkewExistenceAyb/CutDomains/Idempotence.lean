/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutIdem
import SkewExistenceAyb.Boxes.CutLeaf

/-!
# Compensated idempotence in the smallest domain

On a domain of the lower comparison of `lem:two-cuts`, at a derivative pair `(x, x + T)` with two
private endpoints which no wide item contains strictly (`subsec:full-read`):

* `kernel_eq_dom_of_covers`: every interval containing `[x, x + T]` with an endpoint in common has
  the same entry in the domain and in the smallest domain.
* `idempotence_dom`: compensated idempotence reads in smallest-domain entries, and only the
  extensions shorter than `b - T` enter.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G : Diagram} {N b c x T : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- An interval containing a private pair lies in no wide item, if no wide item contains the pair
strictly. -/
theorem kernel_eq_dom_of_covers (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) + T ≠ c)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < x ∧ x + T < a + l))
    {x' j' : ℕ} (xx : x' ≤ x) (jj : x + T ≤ j') :
    domEntry (b + c) F h.left x' j'
      = SkewExistenceAyb.ent (cM h.left h.span_left) x' (N - j') := by
  refine domEntry_root h.left h.span_left fun a l w => ?_
  have alN : a + l < N := h.span_left ▸ w.2.1
  have long := w.2.2.1
  have ax := w.2.2.2.1
  have ja := w.2.2.2.2
  obtain ⟨E, hE⟩ := exists_itemWord h.left w.1 w.2.1
  obtain ⟨d, e⟩ := wide_alignment L cb least hE w.1 (by omega)
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  refine outer a l w.1 alN long ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (by omega) fun ae => x1 ?_
    rw [← ae, az]
  · refine lt_of_le_of_ne (by omega) fun ae => x2 ?_
    rw [← Nat.cast_add, ae, Nat.cast_add, az, e, zero_add]

/-- **Compensated idempotence in the smallest domain.** -/
theorem idempotence_dom (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (Tb : T < b) (xT : x + T ≤ N) (x1 : (x : ZMod b) ≠ 0)
    (x2 : (x : ZMod b) + T ≠ c)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < x ∧ x + T < a + l)) :
    -(∑ s ∈ range (b - T), mulR h hreach s (x + T) * domEntry (b + c) F h.left x (x + T + s))
      - ∑ s ∈ range (b - T), mulL h hreach s x * domEntry (b + c) F h.left (x - s) (x + T)
      = if T = 0 then (h.board 0 hreach).arm 0 x + (h.board 0 hreach).arm 0 x ^ 2 else 0 := by
  have lN : (h.board 0 hreach).l = N := rfl
  have board : ∀ p q : ℕ, q ≤ N →
      (h.board 0 hreach).ent p q = SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q) := by
    intro p q qN
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) p ((N : ℤ) - q) = _
    rw [cint, ite_eq_left (by omega), show ((p : ℤ)).toNat = p by omega,
      show ((N : ℤ) - q).toNat = N - q by omega]
  have covers := fun {x' j' : ℕ} (xx : x' ≤ x) (jj : x + T ≤ j') =>
    kernel_eq_dom_of_covers (h := h) (hreach := hreach) L cb least x1 x2 outer xx jj
  -- the right extensions
  have right : ∀ s, (h.board 0 hreach).ent x (x + T + s : ℕ)
      = domEntry (b + c) F h.left x (x + T + s) := by
    intro s
    rw [covers le_rfl (by omega)]
    rcases le_or_gt (x + T + s) N with q | q
    · exact board x _ q
    rw [ent_past (by rw [lN]; exact_mod_cast q), Nat.sub_eq_zero_of_le q.le,
      ent_cM_col_zero h.left h.span_left]
  have left : ∀ s : ℕ, (h.board 0 hreach).ent ((x : ℤ) - s) (x + T : ℕ)
      = domEntry (b + c) F h.left (x - s) (x + T) := by
    intro s
    rcases le_or_gt s x with q | q
    · rw [covers (by omega) le_rfl, show (x : ℤ) - s = ((x - s : ℕ) : ℤ) by omega]
      exact board _ _ xT
    rw [ent_neg (by omega), Nat.sub_eq_zero_of_le q.le, domEntry_opening]
  have main := idempotence_entry (h := h) (hreach := hreach) (x := x) (T := T) xT
  simp only [right, left] at main
  -- the long extensions vanish
  have short : range (b - T) ⊆ range (N + 1) := range_mono (by omega)
  rw [← sum_subset short, ← sum_subset short] at main
  · exact main
  · intro s _ hs
    rw [mem_range, not_lt] at hs
    rcases le_or_gt s x with q | q
    · rw [canon_large_zero L cb N2 least (by omega) xT
        (Or.inr (by rwa [Nat.cast_add])), mul_zero]
    rw [Nat.sub_eq_zero_of_le q.le, domEntry_opening, mul_zero]
  · intro s _ hs
    rw [mem_range, not_lt] at hs
    rcases le_or_gt (x + T + s) N with q | q
    · rw [canon_large_zero L cb N2 least (by omega) q (Or.inl x1), mul_zero]
    rw [← right s, ent_past (by rw [lN]; exact_mod_cast q), mul_zero]

end SkewExistenceAyb.CutDomains
