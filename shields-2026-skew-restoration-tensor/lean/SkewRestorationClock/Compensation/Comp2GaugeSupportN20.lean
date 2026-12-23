/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2GaugeSupportN20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2GaugeSupport
import SkewRestorationClock.Compensation.Comp2HeadDevSingleN20

/-!
# The column inclusion at the first head of the `N = 20` mate, from the evaluated gauge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof) at the mate `pairMate`, window `[3, 5]`: `incl_cols_of_coframe` with the
creation column `e_0` of the single cell, whose two hypotheses hold (`exists_gauge_pole_zero`
supplies `hN`, the head has no column seat after `0` for `hnz`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell PowerSeries

theorem pairMate_head_no_col :
    ∀ k : Fin (2 + 1), k ≠ 0 →
      winEmb 3 2 (by decide +kernel : 3 + (2 + 1) ≤ Prof.span pairMate + 1) k ∉
        Finset.univ.image (Prof.properCol pairMate) := by
  decide +kernel

/-- **`C_b ⊆ C_0 ∪ {0}` at the first head of the mate, from the evaluated gauge.** -/
theorem pair_incl_cols :
    winSel 3 2 (by decide +kernel : 3 + (2 + 1) ≤ Prof.span pairMate + 1)
        (Finset.univ.image (Prof.properCol pairMate)) ⊆
      insert 0 (winSel 0 2 (by decide +kernel : 0 + (2 + 1) ≤ Prof.span pairMate + 1)
        (Finset.univ.image (Prof.properCol pairMate))) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hI : ∀ x y : Fin (Prof.span pairMate + 1), (x : ℕ) ≤ 2 → (y : ℕ) < 2 →
      Prof.properPaddedInverse pairMate x y = 0 := fun x y _ hy =>
    hL.col_eq_zero x y (pairMate_no_low_input y hy)
  obtain ⟨g, hg, hr⟩ := exists_gauge_pole_zero hL (Prof.properPadded_zero_notMem pairMate)
    (by rw [hsp]; norm_num) pairG_boardCuts.1 hI
  refine incl_cols_of_coframe (by norm_num) hL _ _ 0 (fun k => if k = 0 then 1 else 0)
    ⟨g, hg, hr⟩ ?_
  intro k hk hmem
  exact absurd hmem (pairMate_head_no_col k hk)

end SkewRestorationClock.Compensation
