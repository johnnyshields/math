/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialCoarse4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialDelta4
import SkewRestorationClock.Probes.MateStrip
import SkewRestorationClock.Grid.StripSource

/-!
# The coframe input of the second witness and what follows from it

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
`c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

`W4Coframe` is the single input of the witness: the phases of `rowInnerFour` and of its half-turn, the
nonvanishing `σ₀ ≠ 0` of the second sequence of the row strip `rowInnerFour ∘ (5)` in both reads, the coarse
letters `H_c = ∑ (σ_i / σ₀) z^i`, and padded inverses `L_c`, `L_c'` of the coarse squares of the outer of
the trial and of its rotation (which exist exactly when the coarse squares are invertible at `c`, the
independence of the `c_j`).  From it:

* `w4_strips`: the strip identities `hstrip`, `hstrip'` of the trial for the coarse inputs
  `l = unitU _ L_c H_c`, `l' = unitU _ L_c' H_c'`;
* the strip restrictions (`StripRows`, `StripPeriodic`) of both readings of the mate (`w4_mateStrip`),
  hence `StripHyp` of both readings (`w4_stripHyp`), `stp`, `stm` (`w4_stp`, `w4_stm`) and `hsrc` (`w4_hsrc_source`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- The outer of the trial of the second witness. -/
noncomputable abbrev w4Outer : Diagram := trialOuter 2 5 witnessCoarseA (fun _ => cellD)

/-- **The coframe input of the second witness.** -/
def W4Coframe : Prop :=
  ∃ (s0 t0 s1 t1 : ℕ) (Hc Hc' : LambdaField⟦X⟧),
    rowInnerFour.HasPhases s0 t0 ∧ rowInnerFour.rotate.HasPhases s1 t1 ∧
    coeff s0 (diagSignal (rowInnerFour.compose (skewOf [5] [])) (xPortLabel rowInnerFour.case)) ≠ 0 ∧
    coeff s1 (diagSignal (rowInnerFour.rotate.compose (rotate (skewOf [5] [])))
      (xPortLabel rowInnerFour.rotate.case)) ≠ 0 ∧
    (∀ i, coeff i Hc = coeff (i * 3 + s0)
        (diagSignal (rowInnerFour.compose (skewOf [5] [])) (xPortLabel rowInnerFour.case)) /
      coeff s0 (diagSignal (rowInnerFour.compose (skewOf [5] [])) (xPortLabel rowInnerFour.case))) ∧
    (∀ i, coeff i Hc' = coeff (i * 3 + s1)
        (diagSignal (rowInnerFour.rotate.compose (rotate (skewOf [5] [])))
          (xPortLabel rowInnerFour.rotate.case)) /
      coeff s1 (diagSignal (rowInnerFour.rotate.compose (rotate (skewOf [5] [])))
        (xPortLabel rowInnerFour.rotate.case))) ∧
    (∃ Lc : Matrix (Fin (Prof.span (cellProfile w4Outer).2 + 1))
        (Fin (Prof.span (cellProfile w4Outer).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile w4Outer).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile w4Outer).2))
        (Finset.univ.image (Prof.properRow (cellProfile w4Outer).2))) ∧
    (∃ Lc' : Matrix (Fin (Prof.span (cellProfile (rotate w4Outer)).2 + 1))
        (Fin (Prof.span (cellProfile (rotate w4Outer)).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate w4Outer)).2) Hc') Lc'
        (Finset.univ.image (Prof.properCol (cellProfile (rotate w4Outer)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (rotate w4Outer)).2)))

theorem w4_rowOuter : IsConnectedSkew (skewOf [5] []) ∧ span (skewOf [5] []) = 5 ∧
    ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The strip identities of the trial from the coframe input.** -/
theorem w4_strips (h : W4Coframe) : ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
    (∀ k, k < 5 * 3 →
      coeff k (diagU w4Trial) = coeff k (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l)) ∧
    (∀ k, k < 5 * 3 →
      coeff k (unitU (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (rowInnerFour.compose (skewOf [5] []))).2)
          (antiT (bdL (rowInnerFour.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l')) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', ⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := h
  obtain ⟨hR, hspR, hRrow⟩ := w4_rowOuter
  exact ⟨_, _, (unitU_flags _ hLc).1, (unitU_flags _ hLc').1,
    trial_strip_of_coarse w4_legal w4_period (by norm_num) hph witnessLayout hR hspR le_rfl hRrow
      hσ hHc hLc,
    trial_strip_turned_of_coarse w4_legal w4_period (by norm_num) hph' witnessLayout hR hspR le_rfl
      hRrow hσ' hHc' hLc'⟩


theorem w4_cast {Q : (Σ n, Profile n) → Prop} (h : Q (cellProfile w4Trial)) :
    Q (cellProfile witnessB4) := w4_cellProfile_eq ▸ h

theorem diagU_rotate_compose' {A : Diagram} (hA : IsConnectedSkew A) :
    diagU (rowInnerFour.rotate.compose (rotate A)) =
      unitU (Prof.span (cellProfile (rowInnerFour.compose A)).2)
        (antiT (bdL (rowInnerFour.compose A))) jtSeries := by
  rw [MarkedInner.rotate_compose hA.2.1 rowInnerFour,
    diagU_rotate (w4_legal.isConnectedSkew_compose hA)]

/-- **The strip restrictions of both readings of the trial** from the coframe input. -/
theorem w4_readings (h : W4Coframe) :
    (StripRows (projOp (Prof.span (cellProfile w4Trial).2) (bdL w4Trial) jtSeries) 3 5 ∧
      StripPeriodic (projOp (Prof.span (cellProfile w4Trial).2) (bdL w4Trial) jtSeries) 3 5) ∧
    (StripRows (projOp (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) 3 5 ∧
      StripPeriodic (projOp (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries)
        3 5) := by
  obtain ⟨l, l', hl0, hl0', hs, hs'⟩ := w4_strips h
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', -⟩ := h
  obtain ⟨hR, hspR, hRrow⟩ := w4_rowOuter
  have hs'' : ∀ k, k < 5 * 3 →
      coeff k (diagU (rowInnerFour.rotate.compose (rotate w4Outer))) =
        coeff k (diagU (rowInnerFour.rotate.compose (rotate (skewOf [5] [])))
          * gridExpand 3 l') := by
    intro k hk
    rw [diagU_rotate_compose' (trialOuter_connected witnessLayout), diagU_rotate_compose' hR]
    exact hs' k hk
  exact trial_compositeStrip_full (ω := rowInnerFour) (p := 3) w4_legal w4_period (by norm_num)
    hph hph' witnessLayout hR hspR le_rfl hRrow hl0 hl0' hs hs''

/-- **The strip restrictions of both readings of the mate** (`MateStrip`) and the full band
periodicity, from the coframe input. -/
theorem w4_mateStrip (h : W4Coframe) :
    (StripRows (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) 3 5 ∧
      StripPeriodic (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) 3 5) ∧
    (StripRows (projOp (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) 3 5 ∧
      StripPeriodic (projOp (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) 3 5) :=
  w4_cast (Q := fun c => (StripRows (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries) 3 5 ∧
      StripPeriodic (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries) 3 5) ∧
    (StripRows (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) 3 5 ∧
      StripPeriodic (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) 3 5))
    (w4_readings h)

/-- **`StripHyp` of both readings of the mate** from the coframe input. -/
theorem w4_stripHyp (h : W4Coframe) :
    StripHyp (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
      (compN (Prof.properPaddedInverse (cellProfile witnessB4).2)) 3 1 5 ∧
    StripHyp (projOp (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2))) 3 1 5 := by
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := w4_mateStrip h
  exact stripHyp_of_mateStrip (Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile witnessB4).2))
    (Prof.properPadded_zero_notMem (P := (cellProfile witnessB4).2))
    (Prof.properPadded_last_notMem (P := (cellProfile witnessB4).2)) (by norm_num) (by norm_num)
    (by rw [w4_span]) ⟨r1, r2, p1.mono (by norm_num), p2.mono (by norm_num)⟩

theorem w4_stp (h : W4Coframe) : ∀ i ≤ 5 - 1, blk (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) ((1 + 1) + i * 3)
      ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1) :=
  stp_of_periodic _ (by norm_num) (by norm_num) (by norm_num) (w4_mateStrip h).1.2

theorem w4_stm (h : W4Coframe) : ∀ i ≤ 5 - 1, blk (projOp (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) ((1 + 1) + i * 3)
      ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1) :=
  stp_of_periodic _ (by norm_num) (by norm_num) (by norm_num) (w4_mateStrip h).2.2


theorem w4_outer_heights {k : ℕ} (hk : k < 5)
    (hfree : ∀ i, i < 2 → ¬ (witnessCoarseA i ≤ k ∧ k < witnessCoarseA i + span cellD)) :
    heightB w4Outer k = 1 :=
  heightB_trialOuter_free witnessLayout hk hfree

/-- **`SourceCrossZero` of the trial at the free boundaries** (heads `0` and `5`), from the strip
identities. -/
theorem w4_sourceCrossZero_trial (h : W4Coframe) {i : ℕ} (hi : i ≤ 5)
    (hnc : ¬ ∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') :
    SourceCrossZero (projOp (Prof.span (cellProfile w4Trial).2) (bdL w4Trial) jtSeries)
        (projOp (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) (i * 3) 3 ∧
      SourceCrossZero (projOp (Prof.span (cellProfile w4Trial).2) (bdL w4Trial) jtSeries)
        (projOp (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries)
        (i * 3 + (1 + 1)) 3 := by
  obtain ⟨l, l', hl0, hl0', hs, hs'⟩ := w4_strips h
  obtain ⟨hR, hspR, hRrow⟩ := w4_rowOuter
  have hA := trialOuter_connected witnessLayout
  have hspA := trialOuter_span witnessLayout
  refine ⟨sourceCrossZero_headStart w4_legal w4_period (by norm_num) hA hR hspA hspR le_rfl hRrow
    hl0 hl0' hs hs' hi, ?_⟩
  have e : i * 3 + (1 + 1) = i * 3 + rowInnerFour.width + 1 := by rw [w4_width]
  rw [e]
  rcases Nat.lt_or_ge i 5 with hlt | hge
  · have hi0 : i = 0 := by
      by_contra hne
      apply hnc
      interval_cases i
      · exact absurd rfl hne
      · exact ⟨1, span cellD, ⟨0, by omega, by simp [witnessCoarseA], rfl⟩, by simp [witnessCoarseA],
          by simp [witnessCoarseA, cellD_span]⟩
      · exact ⟨1, span cellD, ⟨0, by omega, by simp [witnessCoarseA], rfl⟩, by simp [witnessCoarseA],
          by simp [witnessCoarseA, cellD_span]⟩
      · exact ⟨3, span cellD, ⟨1, by omega, by simp [witnessCoarseA], rfl⟩, by simp [witnessCoarseA],
          by simp [witnessCoarseA, cellD_span]⟩
      · exact ⟨3, span cellD, ⟨1, by omega, by simp [witnessCoarseA], rfl⟩, by simp [witnessCoarseA],
          by simp [witnessCoarseA, cellD_span]⟩
    subst hi0
    exact sourceCrossZero_headEnd_of_heights w4_legal w4_period (by norm_num) hA hspA (by omega)
      (w4_outer_heights (by omega) (fun i hi => by
        interval_cases i <;> simp [witnessCoarseA]))
      (w4_outer_heights (by omega) (fun i hi => by
        interval_cases i <;> simp [witnessCoarseA, cellD_span]))
  · have hi5 : i = 5 := by omega
    subst hi5
    intro a b ha hb hd
    have hbm := b.2
    have hspan : Prof.span (cellProfile w4Trial).2 = 16 := by
      rw [Domino.span_cellProfile w4_trial_connected, w4_trial_span]
    have hw1 := w4_width
    omega

/-- **`SourceCrossZero` at `i p` for every head `i ≤ 5`** of the mate's own board, from the coframe input. -/
theorem w4_hsrc_source' (h : W4Coframe) {i : ℕ} (hi : i ≤ 5) :
    SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3) 3 := by
  obtain ⟨l, l', hl0, hl0', hs, hs'⟩ := w4_strips h
  obtain ⟨hR, hspR, hRrow⟩ := w4_rowOuter
  exact w4_cast (Q := fun c => SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2)
        jtSeries) (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * 3) 3)
    (sourceCrossZero_headStart w4_legal w4_period (by norm_num) (trialOuter_connected witnessLayout) hR
      (trialOuter_span witnessLayout) hspR le_rfl hRrow hl0 hl0' hs hs' hi)

/-- **`hsrc` for the mate's own board** from the coframe input. -/
theorem w4_hsrc_source (h : W4Coframe) :
    ∀ i ≤ 5, (¬ ∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l') →
      SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3) 3 ∧
        SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries)
        (i * 3 + (1 + 1)) 3 := fun i hi hnc =>
  w4_cast (Q := fun c => SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * 3) 3 ∧
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
        (i * 3 + (1 + 1)) 3) (w4_sourceCrossZero_trial h hi hnc)


/-- **`lem:private-return` at the second witness from the coframe input**: the strip identities, `StripHyp`
of both source readings, `stp`, `stm`, `hsrc`, the calibration and `hΔ` are produced; the layouts `Lp`,
`Lm`, `large'` and the run starts `hstart` remain. -/
theorem w4_final3 (h : W4Coframe)
    (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
      (cellProfile witnessB4).2)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9)
    {nHp nHm : LambdaField⟦X⟧} (large' : ℕ → ℕ → Prop)
    (hlayM : LargeExtremes (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) large' 3 1)
    (hrefl : ∀ a' l', large' a' l' ↔ (a' + l' ≤ 5 ∧
      trialLarge 2 witnessCoarseA (fun _ => cellD) (5 - a' - l') l'))
    (Lp : ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) nHp 3 1 5
      (trialLarge 2 witnessCoarseA (fun _ => cellD)))
    (Lm : ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) nHm 3 1 5 large')
    (hstart : ∀ i < 5, ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords (cellProfile witnessB4).2.cells rowInnerFour.E 3 1 i) :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  obtain ⟨l, l', hl0, hl0', hs, hs'⟩ := w4_strips h
  obtain ⟨hSp, hSm⟩ := w4_stripHyp h
  exact w4_final2 S hr h1 h2 hSp hSm large' Lp Lm (w4_stp h) (w4_stm h) hlayM
    (fun i hi => w4_hsrc_source' h hi)
    (fun i hi hnc => (w4_hsrc_source h i hi (fun hh => hnc (Or.inl hh))).2) hrefl hstart
    hl0 hl0' hs hs'

end SkewRestorationClock.Probes
