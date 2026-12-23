/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.RibbonOneFalse
import SkewRestorationClock.Domino.SelInclAssembly

/-!
# `RibbonNonspanningInputs` is false

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`), the inputs of the nonspanning case split at the head `1`.

`RibbonNonspanningInputs` (`Domino/SelInclAssembly`) asserts the second conjunct
`1 * p ∉ startsColor eF 1 → UnitInputs eH w` for every chart, every mate and every pair of
equivalences `eF`, `eH`, with no hypothesis that the head `1` has no positive signature
(`hno`) and no sortedness of `eF`, `eH`.  The consumer `ribbonSelIncl_of_cases` uses it only in
the branch `hno`, with sorted equivalences.  At `twoChart` (pitch `6`, width `5`, source
`twoProfile` with columns `{1, 3, 6, 7, 9, 12, 13, 15}`, positive signature of span `2` at the head
`1`) the column `5` is not a column of the board, so `UnitInputs eH 5` fails for every `eH`, while
the antecedent holds for an equivalence `eF` that sends the column `1` to the row `7`.
Consequently `ribbonSelIncl_of_alternatives` has an unsatisfiable hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- No column of the proper board of `twoProfile` is `5`. -/
theorem two_col_ne_five (x : Fin (Prof.span twoProfile + 1))
    (hx : x ∈ Finset.univ.image (Prof.properCol twoProfile)) : (x : ℕ) ≠ 5 := by
  have h : (x : ℕ) ∈ natC twoProfile := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  rw [two_natC] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

set_option maxRecDepth 100000 in
/-- **`RibbonNonspanningInputs` fails at `twoChart`.** -/
theorem not_ribbonNonspanningInputs : ¬ RibbonNonspanningInputs := by
  intro h
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoChart_numbers
  have hF0 := Prof.isPaddedInverse_properPaddedInverse twoProfile
  have hcard := padded_card_eq hF0
  let e0 := Fintype.equivOfCardEq (α := ↥(Finset.univ.image (Prof.properCol twoProfile)))
    (β := ↥(Finset.univ.image (Prof.properRow twoProfile)))
    (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  let a : ↥(Finset.univ.image (Prof.properCol twoProfile)) :=
    ⟨⟨1, by rw [twoProfile_span]; omega⟩, by decide +kernel⟩
  let b : ↥(Finset.univ.image (Prof.properRow twoProfile)) :=
    ⟨⟨7, by rw [twoProfile_span]; omega⟩, by decide +kernel⟩
  let eF : ↥(Finset.univ.image (Prof.properCol twoProfile)) ≃
      ↥(Finset.univ.image (Prof.properRow twoProfile)) :=
    e0.trans (Equiv.swap (e0 a) b)
  have hFa : eF a = b := by
    show Equiv.swap (e0 a) b (e0 a) = b
    exact Equiv.swap_apply_left _ _
  have hns : NoSpanMate twoProfile twoProfile rfl 6 twoChart.ω.width (span twoChart.D) := by
    intro t h1 h2
    have : t = 1 := by rw [hnum1] at h2; omega
    subst this
    rw [hw5]
    exact ⟨blk_corner_zero_of_cut _ two_cuts9 (by omega) (by omega),
      blk_corner_zero_of_cut _ two_cuts9T (by omega) (by omega)⟩
  obtain ⟨-, hU⟩ := h twoChart.parent twoChart 6 twoChart_isProperLegalOfPitch twoChart_chartOf
    twoChart_isRibbon twoProfile (0, 0) twoChart_parent0 twoProfile rfl (by rw [hw5]; omega) rfl
    hns hF0 hF0 eF e0
  have h6 : 1 * 6 ∉ startsColor eF 1 := by
    intro hmem
    obtain ⟨c, ⟨hst, -⟩, hc⟩ := (mem_startsColor eF 1 _).1 hmem
    have h1 := hst a (by
      show ((a : Fin (Prof.span twoProfile + 1)) : ℕ) < ((c : Fin (Prof.span twoProfile + 1)) : ℕ)
      rw [hc]; show 1 < 1 * 6; omega)
    rw [hFa] at h1
    change 7 < ((c : Fin (Prof.span twoProfile + 1)) : ℕ) at h1
    rw [hc] at h1
    omega
  have h5 := hU.1 h6
  unfold UnitInputs at h5
  rw [hw5] at h5
  obtain ⟨c, -, hc⟩ := (mem_startsColor e0 1 5).1 h5
  exact two_col_ne_five c.1 c.2 hc

end SkewRestorationClock.Domino
