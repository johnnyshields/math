/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Witness5.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.W4Coframe
import SkewRestorationClock.Probes.RatioStrips

/-!
# A mate that differs from its trial: combinatorics

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: the trial `T_K` has
the mate's large blocks and "arbitrary neutral choices" elsewhere.

The mate is `rowInnerFour ∘ Ap5`, `Ap5 = fromBits 6 Y X` with a neutral `(1,1)` site at the coarse position
`3` (`Y = (1,1,0,1,1,0,0)`, `X = (0,0,1,1,0,1,1)`, heights `1,2,1,1,2,1,0`), the children being the one-cell
components at `1` and `4`.  The trial has `(0,0)` at `3`.  The mate has span `19 = 6 · 3 + 1`, the fine
heights `1,1,1,2,2,2,2,1,1,2,1,1,2,2,2,2,1,1,1,0`, the positive components `[3,7]`, `[9,10]`, `[12,16]` (the
middle one inside the head `3`, between the cuts `9` and `11`) and the trial the components `[3,7]`, `[12,16]`.
This is a consistency test of the hypothesis list at a mate that is a composite of a source equal to
itself and a trial that is not the mate; it is not the paper's pair (a mate whose Schur function equals that
of a source of different structure).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- The coarse outer of the mate: a neutral `(1,1)` site at `3`. -/
def Ap5 : Diagram :=
  fromBits 6 (fun k => [1, 1, 0, 1, 1, 0, 0].getD k 0) (fun k => [0, 0, 1, 1, 0, 1, 1].getD k 0)

/-- The coarse positions of the two children. -/
def witnessCoarseA5 (i : ℕ) : ℕ := if i = 0 then 1 else 4

/-- The mate. -/
abbrev witnessB5 : Diagram := rowInnerFour.compose Ap5

/-- The outer of the trial. -/
noncomputable abbrev w5Outer : Diagram := trialOuter 2 6 witnessCoarseA5 (fun _ => cellD)

theorem Ap5_connected : IsConnectedSkew Ap5 := by decide +kernel

theorem Ap5_span : span Ap5 = 6 := by decide +kernel

theorem witnessLayout5 : TrialLayout 2 6 witnessCoarseA5 (fun _ => cellD) where
  pos := by omega
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [witnessCoarseA5]
  fin := fun i hi => by interval_cases i <;> simp [witnessCoarseA5, cellD_span]
  disj := fun i j hij hj => by
    interval_cases j <;> interval_cases i <;> simp [witnessCoarseA5, cellD_span] at hij ⊢

theorem w5_connected : IsConnectedSkew witnessB5 := w4_legal.isConnectedSkew_compose Ap5_connected

theorem w5_cells : ∃ v, witnessB5 = translate v (cellProfile witnessB5).2.cells :=
  w5_connected.exists_translate_cells

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w5_facts :
    span witnessB5 = 19 ∧
    (∀ a < 15, 1 ≤ a → heightB witnessB5 (a - 1) = 1 → heightB witnessB5 (a + 4) = 1 →
      (∃ j < a + 4, a ≤ j ∧ heightB witnessB5 j < 2) ∨ a = 3 ∨ a = 12) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem w5_span : Prof.span (cellProfile witnessB5).2 = 19 := by
  rw [Domino.span_cellProfile w5_connected]; exact w5_facts.1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w5_comps :
    heightB witnessB5 2 = 1 ∧ (∀ j, 3 ≤ j → j < 7 → 2 ≤ heightB witnessB5 j) ∧
      heightB witnessB5 7 = 1 ∧ (∀ j, 12 ≤ j → j < 16 → 2 ≤ heightB witnessB5 j) ∧
      heightB witnessB5 11 = 1 ∧ heightB witnessB5 16 = 1 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w5_words_agree :
    ∀ i < 2, ∀ j ≤ 4,
      wordX witnessB5 (witnessCoarseA5 i * 3 + j) = wordX (rowInnerFour.compose cellD) j ∧
        wordY witnessB5 (witnessCoarseA5 i * 3 + j) = wordY (rowInnerFour.compose cellD) j := by
  decide +kernel

/-- **`hmate` on the mate with the neutral `(1,1)` site.** -/
theorem w5_hmate :
    ∀ i, i < 2 → ∀ j, j ≤ span cellD * 3 + rowInnerFour.width →
      wordX (cellProfile witnessB5).2.cells (witnessCoarseA5 i * 3 + j) =
          wordX (rowInnerFour.compose cellD) j ∧
        wordY (cellProfile witnessB5).2.cells (witnessCoarseA5 i * 3 + j) =
          wordY (rowInnerFour.compose cellD) j := by
  intro i hi j hj
  rw [cellD_span, w4_width] at hj
  rw [← Domino.wordX_cellProfile w5_connected, ← Domino.wordY_cellProfile w5_connected]
  exact w5_words_agree i hi j (by omega)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w5_cut_heights : ∀ d < 20, (d = 2 ∨ d = 3 ∨ d = 8 ∨ d = 11 ∨ d = 12 ∨ d = 17 ∨ d = 18) →
    heightB witnessB5 (d - 1) = 1 := by
  decide +kernel

theorem w5_isCut (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 8 ∨ d = 11 ∨ d = 12 ∨ d = 17 ∨ d = 18) :
    IsCut (Prof.properPaddedInverse (cellProfile witnessB5).2) d := by
  have hs := w5_span
  refine isCut_properPadded_generic _ (by omega) (by omega) ?_
  rw [Domino.heightB_cellProfile w5_connected (by rw [w5_facts.1]; omega)]
  exact w5_cut_heights d (by omega) hd

end SkewRestorationClock.Probes
