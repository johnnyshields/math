/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.CornerItem

/-!
# The surviving corner

`lem:slab-corner` in one statement: two words whose upper triangles differ only at corners
`(x, x + c)`, the varying starts on `D`, common units below `n`.  At each varying corner an item
of width `c` occurs on one of the words and both cuts hold on both; on a window of width at most
`n`, a nonzero difference at adjusted length below `D` factors through a unique varying corner.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix

variable {N c d n D : ℕ} {A B : Diagram}

/-- **`lem:slab-corner`.** -/
theorem slab_corner_lemma (h : CornerPair A B N c d) (hdD : d ∣ D)
    (hstarts : ∀ z, z + c ≤ N → ent (cM h.left h.span_left) z (N - (z + c))
      ≠ ent (cM h.right h.span_right) z (N - (z + c)) → D ∣ z)
    (hU : CommonUnits h.left h.right n)
    (hwA : ∀ z a b, IsPositiveItem (wordX A) (wordY A) a b → a ≤ z → z + c ≤ b → c < b - a →
      b - a < n)
    (hwB : ∀ z a b, IsPositiveItem (wordX B) (wordY B) a b → a ≤ z → z + c ≤ b → c < b - a →
      b - a < n) :
    (∀ z, z + c ≤ N → ent (cM h.left h.span_left) z (N - (z + c))
        ≠ ent (cM h.right h.span_right) z (N - (z + c)) →
      D ∣ z ∧ ((∃ E, ItemOf A z c E) ∨ ∃ E, ItemOf B z c E) ∧
        IsCut A (z - 1) ∧ IsCut A (z + c) ∧ IsCut B (z - 1) ∧ IsCut B (z + c)) ∧
    (∀ s m (w : Window h.left h.span_left s m) (w' : Window h.right h.span_right s m), m ≤ n →
      ∀ i j : Fin m, (wK w - wK w') i j ≠ 0 → j.val ≤ i.val + c → i.val + c - j.val < D →
        ∃ x y : Fin m, y.val = x.val + c ∧ D ∣ s + 1 + x.val ∧ j.val ≤ x.val + c ∧
          x.val ≤ i.val ∧
          (wK w - wK w') i j * (wK w - wK w') x y
            = (wK w - wK w') i y * (wK w - wK w') x j ∧
          (wK w - wK w') x y ≠ 0 ∧ (wK w - wK w') i y ≠ 0 ∧ (wK w - wK w') x j ≠ 0 ∧
          ∀ x' : Fin m, D ∣ s + 1 + x'.val → j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x) := by
  refine ⟨fun z hz hne => ?_, fun s m w w' hm i j hne hj hD => ?_⟩
  · have hDz := hstarts z hz hne
    have hdz : d ∣ z := hdD.trans hDz
    have hitem := corner_item h hU hz (hwA z) (hwB z) hne
    refine ⟨hDz, hitem, ?_⟩
    rcases hitem with ⟨E, hE⟩ | ⟨E, hE⟩
    · have cutB := h.cuts hE hdz
      exact ⟨hE.cut_left, hE.cut_right, cutB.1, cutB.2⟩
    · have cutA := h.symm.cuts hE hdz
      exact ⟨cutA.1, cutA.2, hE.cut_left, hE.cut_right⟩
  · have hU' : CommonUnits h.left h.right m :=
      ⟨fun k hk => hU.left k (by omega), fun k hk => hU.right k (by omega)⟩
    have vis : CornersOnly w w' c D (s + 1) := by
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
    exact (slab_corner w w' hU' vis hne).2 hj hD

/-- **The window clause is not vacuous**: the coequal pair of `corner_item_nonvacuous` has a window
of width `n = 2` with a nonzero difference at adjusted length `0`. -/
theorem slab_corner_window_nonvacuous :
    ∃ (A B : Diagram) (h : CornerPair A B 7 1 2), cellSchur A = cellSchur B ∧
      CommonUnits h.left h.right 2 ∧
      ∃ (w : Window h.left h.span_left 1 2) (w' : Window h.right h.span_right 1 2),
        (wK w - wK w') 0 1 ≠ 0 := by
  obtain ⟨A, B, h, hs, hU, -, hwA, hwB, hne⟩ := corner_item_nonvacuous
  have item := corner_item h hU (z := 2) (by omega) hwA hwB hne
  have cuts : IsCut A 1 ∧ IsCut A 3 ∧ IsCut B 1 ∧ IsCut B 3 := by
    rcases item with ⟨E, hE⟩ | ⟨E, hE⟩
    · have cutB := h.cuts hE dvd_rfl
      exact ⟨hE.cut_left, hE.cut_right, cutB.1, cutB.2⟩
    · have cutA := h.symm.cuts hE dvd_rfl
      exact ⟨cutA.1, cutA.2, hE.cut_left, hE.cut_right⟩
  refine ⟨A, B, h, hs, hU,
    ⟨by omega, sep_of_isCut _ _ cuts.1, sep_of_isCut _ _ cuts.2.1⟩,
    ⟨by omega, sep_of_isCut _ _ cuts.2.2.1, sep_of_isCut _ _ cuts.2.2.2⟩, ?_⟩
  rw [Matrix.sub_apply, wK, wK, of_apply, of_apply, sub_ne_zero]
  exact hne

end SkewExistenceAyb.Slab
