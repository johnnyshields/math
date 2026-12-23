/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/HeadFlags.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowLists
import SkewRestorationClock.Ribbon.WindowShift
import SkewRestorationClock.Ribbon.BoardFlags

/-!
# The flags of a head board are the head lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`): the flags `boardFlags` of the local board of the
head `[j p, j p + w]` of the proper board of a profile are the head lists `headLists` of its words:
rows `{r ≤ w : X (j p + r) = 1}`, columns `{r ≤ w : Y (j p + r) = 1}`, and for the initial head the
columns without `0` (`boardFlags_winPair_rows`, `boardFlags_winPair_cols`,
`boardFlags_winPair_cols_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

theorem boardFlags_winPair_rows {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1)
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))) :
    (boardFlags (winPair hw e hwin)).1 = (winSel a w hw I).map Fin.valEmbedding := by
  classical
  unfold boardFlags winSel
  ext x
  simp [Finset.mem_image, Finset.mem_map]

theorem boardFlags_winPair_cols {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1)
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))) :
    (boardFlags (winPair hw e hwin)).2 = (winSel a w hw C).map Fin.valEmbedding := by
  classical
  unfold boardFlags winSel
  ext x
  simp [Finset.mem_image, Finset.mem_map]

/-- **The flags of the head board of a profile.** -/
theorem boardFlags_winPair_head {n : ℕ} (P : Profile n) {j p w : ℕ}
    (hw : j * p + (w + 1) ≤ Prof.span P + 1) (hlt : j * p + w < Prof.span P) (hpos : 0 < j * p)
    {e : (Finset.univ.image (Prof.properCol P)) ≃ (Finset.univ.image (Prof.properRow P))}
    (hwin : ∀ c : (Finset.univ.image (Prof.properCol P)),
      (j * p ≤ ((c : Fin (Prof.span P + 1)) : ℕ) ∧ ((c : Fin (Prof.span P + 1)) : ℕ) < j * p + (w + 1)) ↔
      (j * p ≤ ((e c : Fin (Prof.span P + 1)) : ℕ) ∧
        ((e c : Fin (Prof.span P + 1)) : ℕ) < j * p + (w + 1))) :
    boardFlags (winPair hw e hwin) =
      headLists (Words.wordX P.cells) (Words.wordY P.cells) p w j := by
  refine Prod.ext ?_ ?_
  · rw [boardFlags_winPair_rows, winSel_rows_map P hw hlt]
  · rw [boardFlags_winPair_cols, winSel_cols_map P hw hpos]

/-- **The flags of the initial head board of a profile:** the head lists with column `0` deleted. -/
theorem boardFlags_winPair_head_zero {n : ℕ} (P : Profile n) {p w : ℕ}
    (hw : 0 + (w + 1) ≤ Prof.span P + 1) (hlt : w < Prof.span P)
    {e : (Finset.univ.image (Prof.properCol P)) ≃ (Finset.univ.image (Prof.properRow P))}
    (hwin : ∀ c : (Finset.univ.image (Prof.properCol P)),
      (0 ≤ ((c : Fin (Prof.span P + 1)) : ℕ) ∧ ((c : Fin (Prof.span P + 1)) : ℕ) < 0 + (w + 1)) ↔
      (0 ≤ ((e c : Fin (Prof.span P + 1)) : ℕ) ∧
        ((e c : Fin (Prof.span P + 1)) : ℕ) < 0 + (w + 1))) :
    boardFlags (winPair hw e hwin) =
      ((headLists (Words.wordX P.cells) (Words.wordY P.cells) p w 0).1,
        ((headLists (Words.wordX P.cells) (Words.wordY P.cells) p w 0).2).erase 0) := by
  refine Prod.ext ?_ ?_
  · rw [boardFlags_winPair_rows]
    have := winSel_rows_map P (j := 0) (p := p) (w := w) (by simpa using hw) (by simpa using hlt)
    simpa using this
  · rw [boardFlags_winPair_cols]
    exact winSel_cols_map_zero P hw

/-- **The flags of the terminal head board of a profile:** the head lists with row `w` deleted. -/
theorem boardFlags_winPair_head_last {n : ℕ} (P : Profile n) {M p w : ℕ}
    (hspan : Prof.span P = M * p + w) (hw : M * p + (w + 1) ≤ Prof.span P + 1) (hpos : 0 < M * p)
    {e : (Finset.univ.image (Prof.properCol P)) ≃ (Finset.univ.image (Prof.properRow P))}
    (hwin : ∀ c : (Finset.univ.image (Prof.properCol P)),
      (M * p ≤ ((c : Fin (Prof.span P + 1)) : ℕ) ∧ ((c : Fin (Prof.span P + 1)) : ℕ) < M * p + (w + 1)) ↔
      (M * p ≤ ((e c : Fin (Prof.span P + 1)) : ℕ) ∧
        ((e c : Fin (Prof.span P + 1)) : ℕ) < M * p + (w + 1))) :
    boardFlags (winPair hw e hwin) =
      (((headLists (Words.wordX P.cells) (Words.wordY P.cells) p w M).1).erase w,
        (headLists (Words.wordX P.cells) (Words.wordY P.cells) p w M).2) := by
  refine Prod.ext ?_ ?_
  · rw [boardFlags_winPair_rows]
    ext r
    simp only [Finset.mem_map, Fin.valEmbedding_apply, headLists, Finset.mem_filter,
      Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_winSel_rows P hw x).mp hx
      exact ⟨by intro h; apply h2; omega, x.2, h1⟩
    · rintro ⟨hr0, hr, h1⟩
      refine ⟨⟨r, hr⟩, (mem_winSel_rows P hw _).mpr ⟨h1, by simp only; omega⟩, rfl⟩
  · rw [boardFlags_winPair_cols, winSel_cols_map P hw hpos]

end SkewRestorationClock.Ribbon
