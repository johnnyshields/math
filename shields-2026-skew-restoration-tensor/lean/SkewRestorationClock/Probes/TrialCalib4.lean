/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialCalib4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialInstance4

/-!
# The trial of the second witness is the mate: the calibration inputs are produced

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "Set
`R_σ = U_{H^σ}/U_{T_K^σ}`.  Both ratios equal 1 below `p`."

On the second witness the layout has the two whole large components and nothing else, so the trial
`T_K = ω.compose (trialOuter ..)` has the closed words of the mate `rowInnerFour ∘ (3,3,2)/(1)` at every
position (`w4_trial_words`), hence is a translate of it (`w4_trial_translate`) and has the same proper
profile.  The ratios `trialRatio`, `trialRatio'` are then `1`, and `hRg`, `hRg'`, `hR1`, `hR1'` of
`w4_final` are produced (`w4_final'`).  This is a property of the witness (its trial is the mate), not of
the calibration lemma.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

theorem w4_trial_connected : IsConnectedSkew w4Trial :=
  w4_legal.isConnectedSkew_compose (trialOuter_connected witnessLayout)

theorem w4_trial_span : span w4Trial = 16 := by
  rw [trial_span w4_legal w4_period witnessLayout, w4_width]

/-- **The closed words of the trial of the second witness are those of the mate.** -/
theorem w4_trial_words {k : ℕ} (hk : k ≤ 16) :
    wordX w4Trial k = wordX witnessB4 k ∧ wordY w4Trial k = wordY witnessB4 k := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w4_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w4_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hA := trialOuter_connected witnessLayout
  have hspA := trialOuter_span witnessLayout
  have hw : witnessOuter = skewOf [3, 3, 2] [1] := rfl
  have hWc := witness_connected
  have hWs : span witnessOuter = 5 := witness_facts.1
  obtain ⟨q, ρ, hk', hρ⟩ : ∃ q ρ, k = q * 3 + ρ ∧ ρ < 3 :=
    ⟨k / 3, k % 3, by have := Nat.div_add_mod k 3; rw [Nat.mul_comm] at this; omega,
      Nat.mod_lt _ (by norm_num)⟩
  subst hk'
  have hq : q ≤ 5 := by omega
  obtain ⟨u, v⟩ := witness_trialOuter_words (k := q) hq
  have hρw : ρ ≤ 1 ∨ (q < 5 ∧ ρ = 2) := by omega
  rcases hρw with h | ⟨hq5, rfl⟩
  · exact compose_head_words_agree w4_legal w4_period (by norm_num) hph hA hWc (j := q) (k := q)
      (by omega) (by omega) u v (by rw [w4_width]; omega)
  · exact compose_private_agree w4_legal w4_period (by norm_num) hph hA hWc (j := q) (k := q)
      (by omega) (by omega) (by rw [w4_width]; norm_num) (by norm_num)

/-- The trial of the second witness is a translate of the mate. -/
theorem w4_trial_translate : ∃ v, witnessB4 = translate v w4Trial := by
  have hs1 : span w4Trial = 16 := w4_trial_span
  have hs2 : span witnessB4 = 16 := w4_facts.1
  refine eq_translate_of_bits w4_trial_connected w4_connected (by rw [hs1, hs2])
    (fun k hk1 hk => ?_) (fun k hk1 hk => ?_)
  · rw [← wordY_internal hk1 hk, ← wordY_internal hk1 (by omega)]
    exact (w4_trial_words (by omega)).2
  · rw [← wordX_internal hk1 hk, ← wordX_internal hk1 (by omega)]
    exact (w4_trial_words (by omega)).1

theorem w4_cellProfile_eq : cellProfile w4Trial = cellProfile witnessB4 := by
  obtain ⟨v, hv⟩ := w4_trial_translate
  rw [hv, cellProfile_translate w4_trial_connected]

theorem w4_ratio_eq_one : trialRatio (cellProfile witnessB4).2 w4Trial = 1 ∧
    trialRatio' (cellProfile witnessB4).2 w4Trial = 1 := by
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile witnessB4).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile witnessB4).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile witnessB4).2)
  obtain ⟨hL', h0', -⟩ := board_antiT hH h0H hlastH
  have c1 : constantCoeff (unitU (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have c2 : constantCoeff (unitU (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have eF : diagU w4Trial = unitU (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) w4_cellProfile_eq
  have eG : unitU (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries =
      unitU (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries :=
    congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) w4_cellProfile_eq
  unfold trialRatio trialRatio'
  rw [eF, eG]
  exact ⟨PowerSeries.mul_inv_cancel _ c1, PowerSeries.mul_inv_cancel _ c2⟩

/-- **`lem:private-return` at the second witness with the calibration produced.** -/
theorem w4_final'
    (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
      (cellProfile witnessB4).2)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) nFp 3 1 5)
    (SFm : StripHyp (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) nFm 3 1 5)
    (large' : ℕ → ℕ → Prop)
    (Lp : ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) nHp 3 1 5
      (trialLarge 2 witnessCoarseA (fun _ => cellD)))
    (Lm : ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) nHm 3 1 5 large')
    (stp : ∀ i ≤ 5 - 1, blk (projOp (Prof.span (cellProfile witnessB4).2)
        (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) ((1 + 1) + i * 3)
      ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1))
    (stm : ∀ i ≤ 5 - 1, blk (projOp (Prof.span (cellProfile witnessB4).2)
        (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) ((1 + 1) + i * 3)
      ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
        blk (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1))
    (hΔ : ∀ v, v < 3 - 1 - 2 + 1 →
      Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
          blk (projOp (Prof.span (cellProfile witnessB4).2)
            (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
            ((1 + 1) + (5 - 1) * 3) ((1 + 1) + (5 - 1) * 3) (3 - 1 - 2 + 1)) =
        Matrix.trace (shiftMat (3 - 1 - 2 + 1) v *
          blk (projOp (Prof.span (cellProfile witnessB4).2)
            (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
            ((1 + 1) + 0 * 3) ((1 + 1) + 0 * 3) (3 - 1 - 2 + 1)))
    (hlayM : LargeExtremes (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) large' 3 1)
    (hsrcS : ∀ i ≤ 5, SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3) 3)
    (hsrcE : ∀ i ≤ 5, ¬ ((∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i ≤ a' + l') ∨ (∃ a' l', large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span (cellProfile witnessB4).2)
          (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
        (projOp (Prof.span (cellProfile witnessB4).2)
          (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries) (i * 3 + (1 + 1)) 3)
    (hrefl : ∀ a' l', large' a' l' ↔ (a' + l' ≤ 5 ∧
      trialLarge 2 witnessCoarseA (fun _ => cellD) (5 - a' - l') l'))
    (hstart : ∀ i < 5, ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i ∧
        i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords (cellProfile witnessB4).2.cells rowInnerFour.E 3 1 i)
    {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < 5 * 3 →
      coeff k (diagU w4Trial) = coeff k (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l))
    (hstrip' : ∀ k, k < 5 * 3 →
      coeff k (unitU (Prof.span (cellProfile w4Trial).2) (antiT (bdL w4Trial)) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (rowInnerFour.compose (skewOf [5] []))).2)
          (antiT (bdL (rowInnerFour.compose (skewOf [5] [])))) jtSeries * gridExpand 3 l')) :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  obtain ⟨e1, e2⟩ := w4_ratio_eq_one
  have g1 : GriddedBelow 3 (1 * 3) (1 : LambdaField⟦X⟧) := fun k hk hnd => by
    rw [coeff_one, if_neg (by rintro rfl; exact hnd (dvd_zero _))]
  refine w4_final S hr h1 h2 SFp SFm large' Lp Lm stp stm hΔ hlayM hsrcS hsrcE hrefl hstart hl0 hl0' hstrip hstrip'
    ?_ ?_ ?_ ?_
  · rw [e1]; exact g1
  · rw [e2]; exact g1
  · rw [e1]; exact fun k _ => rfl
  · rw [e2]; exact fun k _ => rfl

end SkewRestorationClock.Probes
