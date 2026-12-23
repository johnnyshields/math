/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionN20Child
import SkewRestorationClock.Grid.FreeActionStripEndReg
import SkewRestorationClock.Grid.FreeActionPrefix

/-!
# Layout facts of `lem:free-action` at the `N = 20` pair, head `a = t = 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`) at the pair `pairSrc`, `pairMate` (`p = 3`, `w = 2`, `M = 6`,
`S = 5`).

The cuts of the mate board at the head and at the ends (`n20_layout_cuts`), the regularity of the
board of the mate through the head (`n20_loc_board`: the first opening is `6 > a p + w = 5`), and
the regularity of the signal of a terminal outer through its span (`locSeries_diagU_terminal`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Probes
  SkewRestorationClock.Cell PowerSeries Matrix

/-- **The cuts of the mate board of the pair**: at `w + 1`, `M p`, `a p` and `a p + (w + 1)` for
`a = 1`, `w = 2`, `M = 6`, `p = 3`. -/
theorem n20_layout_cuts :
    IsCut (Prof.properPaddedInverse pairMate) (pairMark'.width + 1) ∧
    IsCut (Prof.properPaddedInverse pairMate) (6 * 3) ∧
    IsCut (Prof.properPaddedInverse pairMate) (1 * 3) ∧
    IsCut (Prof.properPaddedInverse pairMate) (1 * 3 + (pairMark'.width + 1)) := by
  rw [pairMark'_width]
  exact ⟨n20_cut_3, n20_cut_18, n20_cut_3, n20_cut_6⟩

/-- **The input of the board of the mate is regular through the head `a p + w = 5`.** -/
theorem n20_loc_board :
    ∃ (f : Lambda) (hf : Prime f), f = pairF ∧
      LocSeries f (1 * 3 + pairMark'.width)
        (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) := by
  obtain ⟨S, hocc⟩ := pair_setting_largeAreOccurrences
  obtain ⟨hr, h1, -⟩ := pr_occ S hocc
  refine ⟨pairF, S.hf, rfl, ?_⟩
  have := locSeries_prefix_le S.hf S.O₂ S.hs (d := 1 * 3 + pairMark'.width) (by
    rw [h1, pairMark'_width]; norm_num)
  exact this

/-- **The signal of a terminal outer is regular through its span** when the prime has the pole letter
of that span. -/
theorem locSeries_diagU_terminal {fpr : Lambda} (hf : Prime fpr) {ω : MarkedInner} {A : Diagram}
    (Sp : ℕ+) (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars) :
    LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose A)) := by
  obtain ⟨hLc, h0c, hlastc⟩ := bdL_facts (ω.compose A)
  have hentc : ∀ x y, FLoc fpr (bdL (ω.compose A) x y) := fun x y =>
    floc_of_letterFree hSf (letterFree_padded_lt (S := Sp) hLc (fun i hi c hc => by
      have hi' : i ≠ Fin.last _ := fun h => hlastc (h ▸ hi)
      have := Fin.val_lt_last hi'
      omega) x y)
  exact fun d hd => locSeries_unitU_of_entries hf hentc d hd

end SkewRestorationClock.Grid
