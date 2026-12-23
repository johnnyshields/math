/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CalibrationNoFree
import SkewRestorationClock.Grid.ChartSourceWitness20
import SkewRestorationClock.Grid.ChartSourceWitnessT2

/-!
# `lem:calibration` for a chart source with no hypothesis on the free heads: two held pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) at the `N = 20` pair (`t = 1`) and at the pair with `t = 2`.  The theorem
`lem_calibration_extension_chart_source_nofree` applies with `hIH`, `hlarge` and the legal mark
`pairMark'` (respectively `pairMark`); the cuts of the free heads are not assumed, and the grid
alignment of the large components is derived inside the theorem.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

theorem n20_calibration_nofree :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp pairMate 3 2 a t) ∧
      (∀ a l, LargeComp pairMate 3 2 a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' 6 a Dk ∧
        GriddedBelow 3 (t * 3 + 1)
          (ratioP pairMate (pairMark'.compose (trialOuter r' 6 a Dk))) ∧
        GriddedBelow 3 (t * 3 + 1)
          (ratioM pairMate (pairMark'.compose (trialOuter r' 6 a Dk))) ∧
        ExtendsThrough 3 2 (LargeComp pairMate 3 2)
          (ratioP pairMate (pairMark'.compose (trialOuter r' 6 a Dk))) ∧
        ExtendsThrough 3 2 (LargeComp pairMate.rotate 3 2)
          (ratioM pairMate (pairMark'.compose (trialOuter r' 6 a Dk))) :=
  lem_calibration_extension_chart_source_nofree (r := 8) (p := 3) (w := 2) (M := 6)
    (P₁ := pairSrc) (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf
    pairChart_facts.1 pairChart_facts.2.1 pairChart_facts.2.2 ⟨6, 11, pairMate_comp1, by norm_num⟩
    pair_hIH pairMark'_legal pairMark'_period pairMark'_span_E pair_hKwin

theorem t2_calibration_nofree :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp t2Mate 3 2 a t) ∧
      (∀ a l, LargeComp t2Mate 3 2 a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' 5 a Dk ∧
        GriddedBelow 3 (t * 3 + 1) (ratioP t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) ∧
        GriddedBelow 3 (t * 3 + 1) (ratioM t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) ∧
        ExtendsThrough 3 2 (LargeComp t2Mate 3 2)
          (ratioP t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) ∧
        ExtendsThrough 3 2 (LargeComp t2Mate.rotate 3 2)
          (ratioM t2Mate (pairMark.compose (trialOuter r' 5 a Dk))) :=
  lem_calibration_extension_chart_source_nofree (r := 7) (p := 3) (w := 2) (M := 5)
    (P₁ := t2Src) (P₂ := t2Mate) t2Schur.symm t2Chart_proper t2Chart_chartOf t2Chart_facts.1
    t2Chart_facts.2.1 t2Chart_facts.2.2 ⟨3, 11, t2Mate_comp, by norm_num⟩ t2_hIH pairMark_legal
    pairMark_period pairMark_span_E t2_hKwin

end SkewRestorationClock.Grid
