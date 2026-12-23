/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialWitness.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Probes.TrialFinal

/-!
# The trial on the two-cell witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "Use its actual
coarse children on their disjoint closed intervals ... The trial through `K` therefore has precisely the
same whole large blocks as `H`."

The witness of `Strip/WordsGridWitness` (`p = 3`, `w = 2`, the chart-figure mark composed with
`A = (3,3,2)/(1)` of span `5`) has the two large components `[3, 8]` and `[9, 14]`: the children are
single cells (`cellD`, span `1`) at the coarse positions `1`, `3`.  `witnessLayout` is the layout of the
trial; `witness_hmate` is the hypothesis `hmate` of `trialBoardStrip_of_mate` (the words of the mate on
each large block are those of `ω.compose cellD`), checked by kernel evaluation; `witness_trialBoard` is
the board of the trial on the index set of the mate, with the strip identities of its outer supplied.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  PowerSeries

/-- The child of each large component of the witness: one cell. -/
def cellD : Diagram := skewOf [1] []

/-- The coarse positions of the two children. -/
def witnessCoarseA (i : ℕ) : ℕ := if i = 0 then 1 else 3

theorem cellD_connected : IsConnectedSkew cellD := by decide +kernel

theorem cellD_span : span cellD = 1 := by decide +kernel

/-- **The layout of the trial on the witness**: two one-cell children at `1` and `3`, `M = 5`. -/
theorem witnessLayout : TrialLayout 2 5 witnessCoarseA (fun _ => cellD) where
  pos := by omega
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [witnessCoarseA]
  fin := fun i hi => by interval_cases i <;> simp [witnessCoarseA, cellD_span]
  disj := fun i j hij hj => by
    interval_cases j <;> interval_cases i <;> simp [witnessCoarseA, cellD_span] at hij ⊢

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem witness_words_agree :
    ∀ i < 2, ∀ j ≤ 5,
      wordX witnessB (witnessCoarseA i * 3 + j) = wordX (chartFigureInner.compose cellD) j ∧
        wordY witnessB (witnessCoarseA i * 3 + j) = wordY (chartFigureInner.compose cellD) j := by
  decide +kernel

/-- **`hmate` on the witness**: the words of the mate at `a i p + j`, `0 ≤ j ≤ l p + w`, are those of
`ω.compose cellD`. -/
theorem witness_hmate :
    ∀ i, i < 2 → ∀ j, j ≤ span cellD * 3 + chartFigureInner.width →
      wordX (cellProfile witnessB).2.cells (witnessCoarseA i * 3 + j) =
          wordX (chartFigureInner.compose cellD) j ∧
        wordY (cellProfile witnessB).2.cells (witnessCoarseA i * 3 + j) =
          wordY (chartFigureInner.compose cellD) j := by
  intro i hi j hj
  have hB : IsConnectedSkew witnessB := witness_legal.isConnectedSkew_compose witness_connected
  rw [cellD_span, witness_width] at hj
  rw [← Domino.wordX_cellProfile hB, ← Domino.wordY_cellProfile hB]
  exact witness_words_agree i hi j (by omega)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The coarse word of the trial is the word of the outer of the witness.** -/
theorem witness_trial_words :
    ∀ k ≤ 5, trialX 2 5 witnessCoarseA (fun _ => cellD) k = wordX witnessOuter k ∧
      trialY 2 witnessCoarseA (fun _ => cellD) k = wordY witnessOuter k := by
  decide +kernel

/-- The outer of the trial has the words of the outer `(3,3,2)/(1)` of the witness. -/
theorem witness_trialOuter_words {k : ℕ} (hk : k ≤ 5) :
    wordX (trialOuter 2 5 witnessCoarseA (fun _ => cellD)) k = wordX witnessOuter k ∧
      wordY (trialOuter 2 5 witnessCoarseA (fun _ => cellD)) k = wordY witnessOuter k := by
  obtain ⟨u, v⟩ := trialOuter_words witnessLayout hk
  obtain ⟨u', v'⟩ := witness_trial_words k hk
  exact ⟨u.trans u', v.trans v'⟩

/-- **The board of the trial on the witness.**  The row outer is `skewOf [5] []`; the strip identities
of the outer of the trial (`lem:strip`) are supplied. -/
theorem witness_trialBoard {l l' : LambdaField⟦X⟧}
    (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < 5 * 3 →
      coeff k (diagU (chartFigureInner.compose (trialOuter 2 5 witnessCoarseA (fun _ => cellD)))) =
        coeff k (diagU (chartFigureInner.compose (skewOf [5] [])) * gridExpand 3 l))
    (hstrip' : ∀ k, k < 5 * 3 →
      coeff k (unitU (Prof.span (cellProfile (chartFigureInner.compose
          (trialOuter 2 5 witnessCoarseA (fun _ => cellD)))).2)
          (antiT (bdL (chartFigureInner.compose
            (trialOuter 2 5 witnessCoarseA (fun _ => cellD))))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (chartFigureInner.compose (skewOf [5] []))).2)
          (antiT (bdL (chartFigureInner.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l')) :
    ∃ (LT : Matrix (Fin (Prof.span (cellProfile witnessB).2 + 1))
        (Fin (Prof.span (cellProfile witnessB).2 + 1)) LambdaField)
      (CT IT : Finset (Fin (Prof.span (cellProfile witnessB).2 + 1))),
      IsPaddedInverse (mulMat (Prof.span (cellProfile witnessB).2) jtSeries) LT CT IT ∧
      (∀ i, i < 2 → IsCut LT (witnessCoarseA i * 3) ∧
        IsCut LT (witnessCoarseA i * 3 + (span cellD * 3 + chartFigureInner.width + 1))) := by
  have hm : Prof.span (cellProfile witnessB).2 = 5 * 3 + chartFigureInner.width := by
    rw [witness_span, witness_width]
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases witness_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts witness_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hR : IsConnectedSkew (skewOf [5] []) := by decide +kernel
  have hspR : span (skewOf [5] []) = 5 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by decide +kernel
  obtain ⟨LT, CT, IT, hT, -, -, -, -, -, -, hcut, -, -⟩ :=
    trialBoardStrip_of_mate (ω := chartFigureInner) (p := 3) (s0 := s') (t0 := t')
      (cellProfile witnessB).2 witness_legal witness_period (by norm_num) hph
      witnessLayout hm witness_hmate hR hspR le_rfl hRrow hl0 hl0' hstrip hstrip'
  exact ⟨LT, CT, IT, hT, hcut⟩

end SkewRestorationClock.Probes
