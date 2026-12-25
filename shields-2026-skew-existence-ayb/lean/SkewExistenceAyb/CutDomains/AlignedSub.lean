/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.AlignedEntries
import SkewExistenceAyb.CutDomains.Tower

/-!
# Domains from alignment

The domains of `subsec:full-domains` with the alignment of their wide items (`AlignedWide`) in
place of a least period: the comparison of an aligned item has reach `0` and the lists of the word
(`AlignedSub.child`), so its differentiated values are those of the word (`AlignedSub.arm`).

The alignment of the items of a domain is a hypothesis at each step.  The end strips and the
derivatives of `Sub` are not carried.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l o b c v x i w : ℕ} {h : Coequal F G N}
  {Φ : ℕ → ZMod b → HField}

/-- A domain of span `l`, at the offset `o` of the word, with the lists `Φ` of grades below `b`. -/
structure AlignedSub (h : Coequal F G N) (b c : ℕ) (Φ : ℕ → ZMod b → HField)
    {D D' : Diagram} {l : ℕ} (k : Coequal D D' l) (o : ℕ) : Prop where
  reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0
  lists : ListsAt k b c Φ
  span : (l : ZMod b) = c
  two : 2 * b ≤ l
  offset : b ∣ o
  fit : o + l ≤ N
  letters : ∀ m ≤ l, wordX D m = wordX F (o + m) ∧ wordY D m = wordY F (o + m)
  units : Slab.CommonUnits h.left k.left b
  entries : ∀ p q, p < q → q ≤ l →
    domEntry (b + c) D k.left p q = domEntry (b + c) F h.left (o + p) (o + q)

/-- The word is a domain, from its reach and its lists. -/
theorem AlignedSub.root (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (lists : ListsAt h b c Φ) (span : (N : ZMod b) = c) (two : 2 * b ≤ N) :
    AlignedSub h b c Φ h 0 where
  reach := reach
  lists := lists
  span := span
  two := two
  offset := dvd_zero _
  fit := by omega
  letters m _ := by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩
  units := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  entries p q _ _ := by rw [Nat.zero_add, Nat.zero_add]

/-- **A wide item of a domain whose wide items are aligned is a domain**, with the same lists. -/
theorem AlignedSub.child {k : Coequal D D' l} (S : AlignedSub h b c Φ k o) (cb : c < b)
    (al : AlignedWide k b c) (pos : IsPositiveItem (wordX D) (wordY D) a (a + w))
    (aw : a + w < l) (wide : b + c < w) :
    ∃ (alD : a + w < SkewGluing.span D) (D'' : Diagram)
      (M : Matched (D := itemWord k.left pos alD) (D' := D'') k a w),
      b ∣ a ∧ AlignedSub h b c Φ M.coequal (o + a) := by
  have alD : a + w < SkewGluing.span D := k.span_left.symm ▸ aw
  have hD := itemWord_spec k.left pos alD
  obtain ⟨ha, hw, long, ν1, μ1⟩ := al a w _ hD pos wide
  have rr : k.ReachLE 0 := fun i j _ _ ij => S.reach i j (by omega)
  obtain ⟨E', M, -⟩ := k.reach_match_item rr hD pos (by omega)
  obtain ⟨reach, lists⟩ := child_lists S.reach S.lists cb M ha (by omega) ν1 μ1
  have U := Offsets.commonUnits_item (g := b) (n := b) M.left k.left ν1 μ1 le_rfl
  have fit := S.fit
  refine ⟨alD, E', M, ha, ?_⟩
  exact
    { reach := reach
      lists := lists
      span := hw
      two := by omega
      offset := Nat.dvd_add S.offset ha
      fit := by omega
      letters := fun m mw => by
        rw [hD.wordX_eq m mw, hD.wordY_eq m mw, show o + a + m = o + (a + m) by omega]
        exact S.letters (a + m) (by omega)
      units := ⟨fun t ht => (S.units.left t ht).trans (U.left t ht),
        fun t ht => (S.units.right t ht).trans (U.right t ht)⟩
      entries := fun p q pq ql => by
        have W : Wide D (b + c) (a + p) (a + q) a w := ⟨pos, alD, wide, by omega, by omega⟩
        have down : domEntry (b + c) (itemWord k.left pos alD) M.coequal.left p q
            = domEntry (b + c) D k.left (a + p) (a + q) := by
          rw [domEntry_item k.left (by omega) W, show a + p - a = p by omega,
            show a + q - a = q by omega]
        rw [down, S.entries (a + p) (a + q) (by omega) (by omega),
          show o + (a + p) = o + a + p by omega, show o + (a + q) = o + a + q by omega] }

/-- **The differentiated values of a domain are those of the word**, at positions of one class. -/
theorem AlignedSub.arm {k : Coequal D D' l} (S : AlignedSub h b c Φ k o)
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (lists : ListsAt h b c Φ) (vb : v < b) (V : Valid l b c v x) (V' : Valid N b c v i)
    (e : (x : ZMod b) = i) :
    (k.board 0 S.reach).arm v x = (h.board 0 hreach).arm v i := by
  have one : ∀ {X X' : Diagram} {len p : ℕ} {j : Coequal X X' len}
      {jr : ∀ i j', i + j' + 0 < len → SkewExistenceAyb.ent j.xM i j' = 0},
      ListsAt j b c Φ → Valid len b c v p → (j.board 0 jr).arm v p = Φ v p := by
    intro X X' len p j jr L W
    have le := W.le
    have fit := W.fit
    rw [arm_eq_ent le fit, show len - (p - v) = len + v - p by omega]
    refine L v vb p le fit fun ex => ?_
    rcases ex with ⟨v0, q⟩ | ⟨c0, vc, d⟩
    · obtain ⟨d1, d2, d3⟩ := W.diag v0
      rcases q with q | q | ⟨q1, q2⟩
      · omega
      · omega
      · exact d3 q1 q2
    · exact W.joint c0 vc d
  rw [one S.lists V, one lists V', e]

end SkewExistenceAyb.CutDomains
