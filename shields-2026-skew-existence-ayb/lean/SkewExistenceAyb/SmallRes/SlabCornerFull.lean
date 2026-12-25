/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.SlabCornerLemma

/-!
# The surviving corner, on a slab

`lem:slab-corner` for the corners inside a slab: a window of both words bounded by actual cuts, with
common lower units through its width.  An item covering a corner of the slab cannot cross the
bounding cuts, so it is narrower than the slab and no separate bound on wider pieces is needed.
-/

namespace SkewExistenceAyb.SmallRes

open SkewGluing SkewRestorationClock.Words Finset Matrix SkewExistenceAyb.Slab

variable {N c d n s D : ℕ} {A B : Diagram}

/-- The positions `s + 1, …, s + n` of a word, bounded on each side by a cut or by the end of the
word. -/
structure CutSlab (A : Diagram) (N s n : ℕ) : Prop where
  le : s + n ≤ N
  left : s = 0 ∨ IsCut A s
  right : s + n = N ∨ IsCut A (s + n)

/-- A cut slab is a window. -/
lemma CutSlab.window (h : CutSlab A N s n) (hA : IsConnectedSkew A) (hN : span A = N) :
    Window hA hN s n :=
  ⟨h.le, h.left.elim (fun e => e ▸ sep_zero hA hN) (sep_of_isCut hA hN),
    h.right.elim (fun e => e ▸ sep_end hA hN) (sep_of_isCut hA hN)⟩

/-- An item covering a corner of a cut slab lies inside the slab. -/
lemma CutSlab.item_lt (h : CutSlab A N s n) (hA : IsConnectedSkew A) (hN : span A = N) {a b z : ℕ}
    (hpos : IsPositiveItem (wordX A) (wordY A) a b) (ha : a ≤ z) (hzb : z + c ≤ b)
    (hsz : s < z) (hzs : z + c ≤ s + n) (hc : 0 < c) : b - a < n := by
  have hcut : ∀ p, IsCut A p → a ≤ p → p < b → False := by
    intro p hp h1 h2
    have h3 := hpos.above p h1 h2
    have h4 : heightB A p = 1 := hp.2
    unfold heightB at h4
    omega
  have h1 : s < a := by
    by_contra hsa
    rcases h.left with e | e
    · have := hpos.one_le
      omega
    · exact hcut s e (by omega) (by omega)
  have h2 : b ≤ s + n := by
    by_contra hbs
    rcases h.right with e | e
    · have h3 := hpos.above N (by omega) (by omega)
      have h4 := (closedWord_wordX_wordY hA).height_span
      rw [hN] at h4
      omega
    · exact hcut _ e (by omega) (by omega)
  have := hpos.lt
  omega

/-- **`lem:slab-corner`.**  Two words whose upper triangles differ only at corners `(x, x + c)`,
the varying starts on `D`, and a slab of both words with common lower units through its width.  At
each varying corner `(z, z + c)` of the slab: `D ∣ z`, an item of width `c` occurs on one of the
words, and both cuts hold on both.  On the slab (the two windows of `CutSlab.window`), a nonzero
difference at adjusted length below `D` factors through a unique varying corner
(`eq:corner-factor`). -/
theorem slab_corner (h : CornerPair A B N c d) (hdD : d ∣ D)
    (hstarts : ∀ z, z + c ≤ N → ent (cM h.left h.span_left) z (N - (z + c))
      ≠ ent (cM h.right h.span_right) z (N - (z + c)) → D ∣ z)
    (hU : CommonUnits h.left h.right n) (sA : CutSlab A N s n) (sB : CutSlab B N s n) :
    (∀ z, s < z → z + c ≤ s + n → ent (cM h.left h.span_left) z (N - (z + c))
        ≠ ent (cM h.right h.span_right) z (N - (z + c)) →
      D ∣ z ∧ ((∃ E, ItemOf A z c E) ∨ ∃ E, ItemOf B z c E) ∧
        IsCut A (z - 1) ∧ IsCut A (z + c) ∧ IsCut B (z - 1) ∧ IsCut B (z + c)) ∧
    (∀ (w : Window h.left h.span_left s n) (w' : Window h.right h.span_right s n) (i j : Fin n),
      (wK w - wK w') i j ≠ 0 → j.val ≤ i.val + c → i.val + c - j.val < D →
        ∃ x y : Fin n, y.val = x.val + c ∧ D ∣ s + 1 + x.val ∧ j.val ≤ x.val + c ∧
          x.val ≤ i.val ∧
          (wK w - wK w') i j * (wK w - wK w') x y
            = (wK w - wK w') i y * (wK w - wK w') x j ∧
          (wK w - wK w') x y ≠ 0 ∧ (wK w - wK w') i y ≠ 0 ∧ (wK w - wK w') x j ≠ 0 ∧
          ∀ x' : Fin n, D ∣ s + 1 + x'.val → j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x) := by
  refine ⟨fun z hsz hzs hne => ?_, fun w w' i j hne hj hD => ?_⟩
  · have hz : z + c ≤ N := hzs.trans sA.le
    have hDz := hstarts z hz hne
    have hdz : d ∣ z := hdD.trans hDz
    have hitem := corner_item h hU hz
      (fun a b hpos ha hb _ => sA.item_lt h.left h.span_left hpos ha hb hsz hzs h.c_pos)
      (fun a b hpos ha hb _ => sB.item_lt h.right h.span_right hpos ha hb hsz hzs h.c_pos) hne
    refine ⟨hDz, hitem, ?_⟩
    rcases hitem with ⟨E, hE⟩ | ⟨E, hE⟩
    · have cutB := h.cuts hE hdz
      exact ⟨hE.cut_left, hE.cut_right, cutB.1, cutB.2⟩
    · have cutA := h.symm.cuts hE hdz
      exact ⟨cutA.1, cutA.2, hE.cut_left, hE.cut_right⟩
  · have vis : CornersOnly w w' c D (s + 1) := by
      intro a b hab hdiff
      have ha := a.isLt
      have hb := b.isLt
      have hle := w.le
      rw [Matrix.sub_apply, wK, wK, of_apply, of_apply, sub_ne_zero] at hdiff
      have hab' : a.val ≤ b.val := hab
      have corner : s + 1 + b.val = s + 1 + a.val + c := by
        by_contra hc
        exact hdiff (h.upper _ _ (by omega) (by omega) fun k => hc k.1)
      refine ⟨by omega, hstarts _ (by omega) ?_⟩
      rwa [← corner]
    exact (Slab.slab_corner w w' hU vis hne).2 hj hD

/-- **The hypotheses are satisfiable with a varying corner**: a coequal pair of span `7`, `c = 1`,
`d = D = 2`, the slab of width `2` after position `1`, with a corner of the slab which differs. -/
theorem slab_corner_nonvacuous :
    ∃ (A B : Diagram) (h : CornerPair A B 7 1 2), cellSchur A = cellSchur B ∧
      (∀ z, z + 1 ≤ 7 → ent (cM h.left h.span_left) z (7 - (z + 1))
        ≠ ent (cM h.right h.span_right) z (7 - (z + 1)) → 2 ∣ z) ∧
      CommonUnits h.left h.right 2 ∧ CutSlab A 7 1 2 ∧ CutSlab B 7 1 2 ∧
      ent (cM h.left h.span_left) 2 (7 - (2 + 1))
        ≠ ent (cM h.right h.span_right) 2 (7 - (2 + 1)) := by
  obtain ⟨A, B, h, hs, hU, -, hwA, hwB, hne⟩ := corner_item_nonvacuous
  have item := corner_item h hU (z := 2) (by omega) hwA hwB hne
  have cuts : IsCut A 1 ∧ IsCut A 3 ∧ IsCut B 1 ∧ IsCut B 3 := by
    rcases item with ⟨E, hE⟩ | ⟨E, hE⟩
    · have cutB := h.cuts hE dvd_rfl
      exact ⟨hE.cut_left, hE.cut_right, cutB.1, cutB.2⟩
    · have cutA := h.symm.cuts hE dvd_rfl
      exact ⟨cutA.1, cutA.2, hE.cut_left, hE.cut_right⟩
  refine ⟨A, B, h, hs, ?_, hU, ⟨by omega, Or.inr cuts.1, Or.inr cuts.2.1⟩,
    ⟨by omega, Or.inr cuts.2.2.1, Or.inr cuts.2.2.2⟩, hne⟩
  intro z hz hd
  by_contra hodd
  exact hd (h.upper z (z + 1) (by omega) hz fun k => hodd k.2)

end SkewExistenceAyb.SmallRes
