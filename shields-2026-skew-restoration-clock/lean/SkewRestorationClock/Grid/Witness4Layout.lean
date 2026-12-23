/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.TrialCalib4
import SkewRestorationClock.Probes.TrialRefl
import SkewRestorationClock.Grid.StripSourceWire
import SkewRestorationClock.Grid.RotateSetting

/-!
# The layout inputs of `lem:private-return` at the second witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) at the witness `rowInnerFour ∘ (3,3,2)/(1)` (`p = 3`, `w = 1`,
`M = 5`, two large components `[3, 7]` and `[9, 13]`).

* `w4_largeAreOccurrences`: every positive component of the mate flags of span at least `3` is an
  occurrence (`Grid.LargeAreOccurrences`); the windows of closed heights `1, ≥ 2, …, ≥ 2, 1` of
  span at least `3` are `[3, 7]` and `[9, 13]` (`w4_windows`).
* `w4_hsrcS`: the source crossing entries at the starts `i p` of the heads, from the strip
  identities of the trial against the row strip (`Grid.sourceCrossZero_headStart`).
* `w4_hsrcE`: the source crossing entries at the ends `i p + (w + 1)` of the heads outside both
  layouts (`Grid.sourceCrossZero_heads_of_strip`): the free heads are `0` and `5`, and the outer has
  height `1` at `0` and at `4`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Probes PowerSeries

-- The `Decidable` instance of the nested bounded quantifiers needs a larger synthesis budget.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The windows of closed heights `1, ≥ 2, …, ≥ 2, 1` of the mate of span at least `3`. -/
theorem w4_windows : ∀ a < 16, ∀ b < 16, 1 ≤ a → a < b → heightB witnessB4 (a - 1) = 1 →
    (∀ j, a ≤ j → j < b → 2 ≤ heightB witnessB4 j) → heightB witnessB4 b = 1 → 3 ≤ b - a →
    (a = 3 ∧ b = 7) ∨ (a = 9 ∧ b = 13) := by
  decide +kernel

theorem w4_height_zero : heightB witnessB4 0 = 1 := by
  rw [heightB_eq w4_connected (by rw [w4_facts.1]; norm_num)]
  decide +kernel

/-- **`LargeAreOccurrences` at the second witness.** -/
theorem w4_largeAreOccurrences
    (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
      (cellProfile witnessB4).2)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9) : LargeAreOccurrences S := by
  intro A B hAB hspan
  have hv := w4_cells
  have hBs : B < Prof.span (cellProfile witnessB4).2 := rows_lt_span _ (posComp_b hAB).1
  rw [w4_span] at hBs
  have hA1 : 1 ≤ A := by
    by_contra hA0
    have hA0 : A = 0 := by omega
    obtain ⟨hlt, -, hpos, -⟩ := hAB
    have e := hpos 0 (by omega) (by omega)
    have h0c : 0 ∉ profCols (cellProfile witnessB4).2 := fun h => by
      have := Windows.cols_pos (cellProfile witnessB4).2 h; omega
    rw [zero_add, hAt_eq_heightB (cellProfile witnessB4).2 h0c
      (profRows_zero_notMem _) (by rw [w4_span]; norm_num),
      heightB_cells_of_translate hv (Nat.zero_le _), w4_height_zero] at e
    omega
  obtain ⟨hlo, hmid, hhi⟩ := heights_of_isPosComp (cellProfile witnessB4).2 hv hA1
    (by rw [w4_span]; exact hBs) hAB
  rcases w4_windows A (by omega) B hBs hA1 hAB.1 hlo hmid hhi hspan with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by omega, h1.symm, by rw [S.O₂.e_eq 0 (by omega), h1]⟩
  · exact ⟨1, by omega, h2.symm, by rw [S.O₂.e_eq 1 (by omega), h2]⟩

/-- The heights of the trial outer are those of the outer `(3, 3, 2)/(1)` up to its span. -/
theorem heightB_trialOuter4 {k : ℕ} (hk : k ≤ 5) :
    heightB (trialOuter 2 5 witnessCoarseA (fun _ => cellD)) k = heightB witnessOuter k := by
  unfold heightB wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 5 := by have := Finset.mem_range.1 hi; omega
  obtain ⟨u, v⟩ := witness_trialOuter_words hi'
  rw [u, v]

theorem witnessOuter_height_zero : heightB witnessOuter 0 = 1 := by
  rw [heightB_eq witness_connected (by rw [witness_facts.1]; norm_num)]
  decide +kernel

theorem witnessOuter_height_four : heightB witnessOuter 4 = 1 := by
  rw [heightB_eq witness_connected (by rw [witness_facts.1]; norm_num)]
  decide +kernel

/-- **The source crossing entries at the starts of the heads, at the second witness.** -/
theorem w4_hsrcS {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < 5 * 3 →
      coeff k (diagU w4Trial) = coeff k (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l))
    (hstrip' : ∀ k, k < 5 * 3 →
      coeff k (unitU (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (rowInnerFour.compose (skewOf [5] []))).2)
          (antiT (bdL (rowInnerFour.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l')) :
    ∀ i ≤ 5, SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3) 3 := by
  intro i hi
  have hR : IsConnectedSkew (skewOf [5] []) := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have := sourceCrossZero_headStart w4_legal w4_period (by norm_num : 2 ≤ 3)
    (trialOuter_connected witnessLayout) hR (trialOuter_span witnessLayout) hspR le_rfl hRrow hl0
    hl0' hstrip hstrip' hi
  rw [← w4_cellProfile_eq]
  exact this

/-- **The source crossing entries at the ends of the free heads, at the second witness.** -/
theorem w4_hsrcE {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < 5 * 3 →
      coeff k (diagU w4Trial) = coeff k (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l))
    (hstrip' : ∀ k, k < 5 * 3 →
      coeff k (unitU (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (rowInnerFour.compose (skewOf [5] []))).2)
          (antiT (bdL (rowInnerFour.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l')) :
    ∀ i ≤ 5, ¬ ((∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 2 5 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries)
        (i * 3 + (1 + 1)) 3 := by
  have hR : IsConnectedSkew (skewOf [5] []) := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  have key := sourceCrossZero_heads_of_strip w4_legal w4_period (by norm_num : 2 ≤ 3)
    (trialOuter_connected witnessLayout) hR (trialOuter_span witnessLayout) hspR le_rfl hRrow hl0
    hl0' hstrip hstrip'
    (Q := fun i => ¬ ((∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l') ∨
      (∃ a' l', trialLargeRefl 2 5 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l')))
    (fun i hi hQ => by
      have hi0 : i = 0 := by
        by_contra hne
        apply hQ
        left
        by_cases hc : i ≤ 2
        · exact ⟨1, 1, ⟨0, by norm_num, by simp [witnessCoarseA], by simp [cellD_span]⟩, by omega,
            by omega⟩
        · exact ⟨3, 1, ⟨1, by norm_num, by simp [witnessCoarseA], by simp [cellD_span]⟩, by omega,
            by omega⟩
      subst hi0
      refine ⟨?_, ?_⟩
      · rw [heightB_trialOuter4 (by norm_num)]; exact witnessOuter_height_zero
      · rw [show 5 - 1 - 0 = 4 by norm_num, heightB_trialOuter4 (by norm_num)]
        exact witnessOuter_height_four)
  intro i hi hQ
  have := (key i hi hQ).2
  rw [w4_width] at this
  rw [← w4_cellProfile_eq]
  exact this

end SkewRestorationClock.Grid
