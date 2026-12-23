/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSpanWindow.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Windows.BordersWinSeamFlags
import SkewRestorationClock.Operators.HeadsSrcCorner
import SkewRestorationClock.Operators.WindowRegular
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Strip.WordsNoOcc

/-!
# A cut window with no cut inside has a nonzero corner

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`lem:span-head`): "A cut head spans if it has a positive component from `0` to `w`.  Its upper
corner is then `1/χ_C`."

`corner_ne_zero_of_posComp_window`: if `[a, a + w]` is a positive component of the proper flags of
a profile `P` (`w > 0`), the corner of the proper board at the window `a` is nonzero.  The window
block is the full padded inverse of the profile of the component (`compProfile`), whose corner is
`1 / χ ≠ 0`.

`corner_ne_zero_of_noInnerCut`: for a window with the heights `H(a - 1) = H(a + w) = 1` and no
height `1` in `[a, a + w)` the corner is nonzero.  With `corner_eq_zero_of_innerCut`, for such a
window the corner is nonzero exactly when `InnerCut` fails.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words Matrix PowerSeries

/-- **A positive component of the flags gives a nonzero corner of the window block.** -/
theorem corner_ne_zero_of_posComp_window {n : ℕ} (P : Profile n) {a w : ℕ} (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ Prof.span P + 1)
    (c1 : IsCut (Prof.properPaddedInverse P) a)
    (c2 : IsCut (Prof.properPaddedInverse P) (a + (w + 1)))
    (h : IsPosComp (profRows P, profCols P) a (a + w)) :
    blk (Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
  have hb : a + w - a = w := by omega
  set Q := compProfile h with hQ
  have hsp : Prof.span Q = w := (span_compProfile h).trans hb
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hB := isPaddedInverse_blk hL hw c1 c2
  have memC : ∀ k : Fin (Prof.span P + 1),
      k ∈ Finset.univ.image (Prof.properCol P) ↔ (k : ℕ) ∈ profCols P := fun k =>
    (mem_image_col P k).trans (mem_profCols_iff P k).symm
  have memR : ∀ k : Fin (Prof.span P + 1),
      k ∈ Finset.univ.image (Prof.properRow P) ↔ (k : ℕ) ∈ profRows P := fun k =>
    (mem_image_row P k).trans (mem_profRows_iff P k).symm
  have ha := posComp_a h
  have hbb := posComp_b h
  have hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ Finset.univ.image (Prof.properCol P)) =
      insert 0 (Prof.selC Q w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, memC, winEmb]
    rw [Prof.mem_selC]
    constructor
    · intro hx
      by_cases hx0 : (x : ℕ) = 0
      · left; exact Fin.ext hx0
      · right
        have hxs : (x : ℕ) < Prof.span Q + 1 := by rw [hsp]; exact x.2
        obtain ⟨j, hj⟩ := (properCol_iff h ⟨x, hxs⟩).2
          ⟨(Cell.mem_compSet_iff _ _ _ _).2
            ⟨hx, by show a + (x : ℕ) ≤ a + w; have := x.2; omega⟩, hx0⟩
        exact ⟨j, by simpa using congrArg Fin.val hj⟩
    · rintro (hx | ⟨j, hj⟩)
      · subst hx; simpa using ha.1
      · have hxs : (x : ℕ) < Prof.span Q + 1 := by rw [hsp]; exact x.2
        have := (properCol_iff h ⟨x, hxs⟩).1 ⟨j, Fin.ext (by simpa using hj)⟩
        exact ((Cell.mem_compSet_iff _ _ _ _).1 this.1).1
  have hI : (Finset.univ.filter fun j => winEmb a w hw j ∈ Finset.univ.image (Prof.properRow P)) =
      insert (Fin.last w) (Prof.selI Q w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, memR, winEmb]
    rw [Prof.mem_selI]
    constructor
    · intro hx
      by_cases hxw : (x : ℕ) = w
      · left; exact Fin.ext (by simpa using hxw)
      · right
        have hxs : (x : ℕ) < Prof.span Q + 1 := by rw [hsp]; exact x.2
        obtain ⟨j, hj⟩ := (properRow_iff h ⟨x, hxs⟩).2
          ⟨(Cell.mem_compSet_iff _ _ _ _).2
            ⟨hx, by show a + (x : ℕ) ≤ a + w; have := x.2; omega⟩, by rw [hb]; exact hxw⟩
        exact ⟨j, by simpa using congrArg Fin.val hj⟩
    · rintro (hx | ⟨j, hj⟩)
      · subst hx
        have := hbb.1
        simpa using this
      · have hxs : (x : ℕ) < Prof.span Q + 1 := by rw [hsp]; exact x.2
        have := (properRow_iff h ⟨x, hxs⟩).1 ⟨j, Fin.ext (by simpa using hj)⟩
        exact ((Cell.mem_compSet_iff _ _ _ _).1 this.1).1
  have hB' : IsPaddedInverse (mulMat w jtSeries) (blk (Prof.properPaddedInverse P) a a (w + 1))
      (insert 0 (Prof.selC Q w)) (insert (Fin.last w) (Prof.selI Q w)) := by
    rw [← hC, ← hI]; exact hB
  have hfull : blk (Prof.properPaddedInverse P) a a (w + 1) = hsp ▸ Prof.fullPaddedInverse Q :=
    padded_unique hB' (full_window_data Q hsp)
  rw [corner_of_spanning hfull]
  exact inv_ne_zero (chi_ne_zero Q hw0 hsp)

/-- **A window with `H(a - 1) = H(a + w) = 1` and no height `1` inside has a nonzero corner.** -/
theorem corner_ne_zero_of_noInnerCut {n : ℕ} (P : Profile (n + 1)) {a w : ℕ} (ha : 1 ≤ a)
    (hw0 : 0 < w) (haw : a + w < Prof.span P) (h1 : heightB P.cells (a - 1) = 1)
    (h2 : heightB P.cells (a + w) = 1) (hno : ¬ InnerCut P a w) :
    blk (Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
  have h0c : 0 ∉ profCols P := fun h => by have := cols_pos P h; omega
  have h0r : 0 ∉ profRows P := Strip.profRows_zero_notMem P
  have cw := closedWord_wordX_wordY P.isConnectedSkew_cells
  have hsP : span P.cells = Prof.span P := Prof.span_cells
  have c1 : IsCut (Prof.properPaddedInverse P) a :=
    isCut_properPadded P ha (by omega) h1
  have c2 : IsCut (Prof.properPaddedInverse P) (a + (w + 1)) :=
    isCut_properPadded P (by omega) (by omega) (by simpa [add_assoc] using h2)
  refine corner_ne_zero_of_posComp_window P hw0 (by omega) c1 c2 ⟨by omega, ?_, ?_, ?_⟩
  · have := Strip.hAt_eq_heightB P h0c h0r (k := a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega, h1] at this
    simpa using this
  · intro j hj hj'
    have := Strip.hAt_eq_heightB P h0c h0r (k := j) (by omega)
    rw [this]
    have hge : 0 < heightB P.cells j := cw.height_pos j (by rw [hsP]; omega)
    have hne : heightB P.cells j ≠ 1 := fun h =>
      hno ⟨j - a, by omega, by rw [show a + (j - a) = j by omega]; exact h⟩
    omega
  · have := Strip.hAt_eq_heightB P h0c h0r (k := a + w) (by omega)
    rw [h2] at this
    simpa using this

/-- **At a thin window the corner is nonzero exactly when no height inside is `1`.** -/
theorem corner_ne_zero_iff_noInnerCut {n : ℕ} (P : Profile (n + 1)) {a w : ℕ} (ha : 1 ≤ a)
    (hw0 : 0 < w) (haw : a + w < Prof.span P) (h1 : heightB P.cells (a - 1) = 1)
    (h2 : heightB P.cells (a + w) = 1) :
    blk (Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) ≠ 0 ↔ ¬ InnerCut P a w :=
  ⟨fun h hc => h (corner_eq_zero_of_innerCut P ha (by omega) hc),
    corner_ne_zero_of_noInnerCut P ha hw0 haw h1 h2⟩

end SkewRestorationClock.Windows
