/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutLeaf
import SkewExistenceAyb.Placements.CellSimultaneous

/-!
# Entries near the ends of a domain of the lower comparison

On the lower comparison of `lem:two-cuts`, with the domains of `subsec:full-domains` (the word and
the positive items wider than `b + c`; `FullDiagonal.domEntry`):

* `not_wide_near_opening`, `not_wide_near_closing`: no wide item contains an interval starting
  within `b` of the opening, or ending within `b` of the closing.
* `domEntry_near_end`: the entry of the smallest domain of such an interval is that of the word.
* `kernel_near_closing`: strictly inside a child and within `b` of its closing, the entry of the
  parent's kernel is that of the child's.
* `kernel_eq_domEntry`: strictly inside a wide item and within `b` of either of its ends, the entry
  of the word is the entry of the smallest domain.
-/

namespace SkewExistenceAyb.CutDomains

open Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c x j : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- No wide item contains an interval starting within `b` of the opening. -/
theorem not_wide_near_opening (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (xb : x < b) : ¬Wide F (b + c) x j a l := by
  intro w
  obtain ⟨E, hE⟩ := exists_itemWord h.left w.1 w.2.1
  have long := w.2.2.1
  obtain ⟨d, -⟩ := wide_alignment L cb least hE w.1 (by omega)
  have a1 := w.1.one_le
  have := Nat.le_of_dvd (by omega) d
  have := w.2.2.2.1
  omega

/-- No wide item contains an interval ending within `b` of the closing. -/
theorem not_wide_near_closing (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (jb : N - j < b) : ¬Wide F (b + c) x j a l := by
  intro w
  obtain ⟨E, hE⟩ := exists_itemWord h.left w.1 w.2.1
  have long := w.2.2.1
  obtain ⟨d, e⟩ := wide_alignment L cb least hE w.1 (by omega)
  have alN : a + l < N := h.span_left ▸ w.2.1
  have NL : (N : ZMod b) = c := L.span
  have rest : b ∣ N - (a + l) := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub alN.le, Nat.cast_add, NL, (ZMod.natCast_eq_zero_iff _ _).2 d, e, zero_add,
      sub_self]
  have := Nat.le_of_dvd (by omega) rest
  have := w.2.2.2.2
  omega

/-- **Near either end of the word the entry of the smallest domain is that of the word.** -/
theorem domEntry_near_end (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (near : x < b ∨ N - j < b) :
    domEntry (b + c) F h.left x j = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - j) :=
  domEntry_root h.left h.span_left fun _ _ w =>
    near.elim (fun xb => not_wide_near_opening L cb least xb w)
      (fun jb => not_wide_near_closing L cb least jb w)

/-- **Strictly inside a child and within `b` of its closing, the entry of the parent's kernel is
that of the child's.** -/
theorem kernel_near_closing (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (x0 : 0 < x) (xj : x < j)
    (jl : j < l) (jb : l - j < b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - j) := by
  have hN := M.lt_top
  have NL : (N : ZMod b) = c := L.span
  have ha' : b ∣ N - (a + l) := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub hN.le, Nat.cast_add, NL, (ZMod.natCast_eq_zero_iff _ _).2 ha, hl, zero_add,
      sub_self]
  have e : M.turn.left.mu h.rot.left = M.left.nu h.left := by
    change uS (isConnectedSkew_rotate M.turn.left.connected)
        * (uS (isConnectedSkew_rotate h.rot.left))⁻¹ = uS M.left.connected * (uS h.left)⁻¹
    rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
        (SkewGluing.rotate_rotate (D := D)),
      uS_congr_diagram (isConnectedSkew_rotate h.rot.left) h.left
        (SkewGluing.rotate_rotate (D := F))]
  have turned := kernel_near_end (h := h.rot) (hreach := reach_rot hreach) (L.turned) cb N2
    (fun p hp => least p fun z => neg_injective (hp z)) M.turn ha' hl long μ1
    (fun s s0 sb => e ▸ ν1 s s0 sb) (x := l - j) (j := l - x) (by omega) jb (by omega) (by omega)
  rw [show N - (a + l) + (l - j) = N - (a + j) by omega,
    show N - (N - (a + l) + (l - x)) = a + x by omega, show l - (l - x) = x by omega,
    cM_rotate_ent h.left h.span_left, cM_rotate_ent M.left.connected M.left.span_eq] at turned
  exact turned

/-- **Strictly inside a wide item and within `b` of either of its ends, the entry of the word is
the entry of the smallest domain.** -/
theorem kernel_eq_domEntry (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (alN : a + l < N) (wide : b + c < l)
    (x0 : 0 < x) (xj : x < j) (jl : j < l) (near : x < b ∨ l - j < b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = domEntry (b + c) F h.left (a + x) (a + j) := by
  have alF : a + l < span F := h.span_left.symm ▸ alN
  have hD := itemWord_spec h.left hpos alF
  have W : Wide F (b + c) (a + x) (a + j) a l := ⟨hpos, alF, wide, by omega, by omega⟩
  rw [domEntry_item h.left (by omega) W, show a + x - a = x by omega,
    show a + j - a = j by omega]
  obtain ⟨ha, hl, long, ν1, μ1⟩ := lower_alignment L cb N2 least hD hpos wide
  have rr : h.ReachLE 0 := fun i j _ _ ij => hreach i j (by omega)
  obtain ⟨D', M, -⟩ := h.reach_match_item rr hD hpos (by omega)
  have reach := item_reach hreach M
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, V⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt V cb (funext fun z => ite_eq_left rfl) L.odd hl
  rw [show domEntry (b + c) (itemWord h.left hpos alF) hD.connected x j
      = domEntry (b + c) (itemWord h.left hpos alF) M.coequal.left x j from rfl,
    domEntry_near_end L' cb least near]
  rcases near with xb | jb
  · exact kernel_near_end L cb N2 least M ha hl long ν1 μ1 x0 xb xj jl.le
  · exact kernel_near_closing L cb N2 least M ha hl long ν1 μ1 x0 xj jl jb

end SkewExistenceAyb.CutDomains
