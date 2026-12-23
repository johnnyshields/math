-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/BetaWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/BetaWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/BetaWindow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CoreClass.HeightProfile
import SkewRibbonPeriod.Geometry.Propagation
import SkewRibbonPeriod.Geometry.CompositeCoding

/-!
# Equal beta counts between two singleton diagonals

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `eq:height-beta`) and the appendix "Positive coincident
attachment phases" (`app:coincident`, the square diagonal blocks of `eq:marked-floor`).

For a connected skew diagram `S`, a translate of the cell diagram of a profile `P`, the diagonal
height at content `minContent S + k` is `#{y ∈ Y : y ≤ k} - #{x ∈ X : x ≤ k}` for the beta sets
`X`, `Y` of `P`.  Between two singleton diagonals (height one) the two beta sets therefore have
equally many elements: `window_counts_profile`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

variable {n : ℕ}

theorem minContent_profile_cells (P : Profile n) : minContent P.cells = 0 := by
  have hne := P.cells_nonempty
  have h1 : minContent P.cells ∈ contents P.cells := minContent_mem hne
  rw [Profile.contents_cells, Finset.mem_Icc] at h1
  have h0 : (0 : ℤ) ∈ contents P.cells := by
    rw [Profile.contents_cells, Finset.mem_Icc]; have := P.xi_pos 0; omega
  have := minContent_le h0
  omega

theorem height_translate_eq (D : Diagram) (v : ℤ × ℤ) {k : ℤ} (hk : k ∈ contents D) :
    SkewGluing.height (translate v D) (k + content v) = SkewGluing.height D k := by
  unfold SkewGluing.height
  rw [diagHi_translate v k hk, diagLo_translate v k hk]; ring

/-- The number of elements of a finite set of integers in a window `(a, b]`. -/
theorem card_window_split (T : Finset ℤ) {a b : ℤ} (hab : a ≤ b) :
    ((T.filter (· ≤ b)).card : ℤ) = (T.filter (· ≤ a)).card +
      (T.filter fun k => a < k ∧ k ≤ b).card := by
  have : T.filter (· ≤ b) = T.filter (· ≤ a) ∪ T.filter (fun k => a < k ∧ k ≤ b) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union]; constructor
    · rintro ⟨hk, h⟩; by_cases h' : k ≤ a
      · exact Or.inl ⟨hk, h'⟩
      · exact Or.inr ⟨hk, by omega, h⟩
    · rintro (⟨hk, h⟩ | ⟨hk, h1, h2⟩)
      · exact ⟨hk, by omega⟩
      · exact ⟨hk, h2⟩
  have hd : Disjoint (T.filter (· ≤ a)) (T.filter (fun k => a < k ∧ k ≤ b)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [this, Finset.card_union_of_disjoint hd]; push_cast; ring

/-- Between two singleton diagonals the beta sets have equally many elements. -/
theorem window_counts_profile (P : Profile n) (v : ℤ × ℤ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < P.xi 0) (h1 : IsSingletonAt (translate v P.cells) a)
    (h2 : IsSingletonAt (translate v P.cells) b) :
    ((Finset.univ.image P.xi).filter fun k => a < k ∧ k ≤ b).card =
      ((Finset.univ.image P.zeta).filter fun k => a < k ∧ k ≤ b).card := by
  have hmin : minContent (translate v P.cells) = content v := by
    rw [minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  have hc : ∀ k, 0 ≤ k → k < P.xi 0 → k ∈ contents P.cells := fun k h1 h2 => by
    rw [Profile.contents_cells, Finset.mem_Icc]; omega
  have key : ∀ k, 0 ≤ k → k < P.xi 0 → IsSingletonAt (translate v P.cells) k →
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) k = 1 := by
    intro k hk0 hk hs
    rw [isSingletonAt_iff_height, hmin, add_comm,
      height_translate_eq P.cells v (hc k hk0 hk)] at hs
    rw [← height_cells P hk0 hk]; exact hs
  have ea := key a ha (by omega) h1
  have eb := key b (by omega) hb h2
  unfold height at ea eb
  have sx := card_window_split (Finset.univ.image P.xi) hab
  have sy := card_window_split (Finset.univ.image P.zeta) hab
  omega

end SkewRibbonPeriod
