/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Actual.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPrivP3SrcSide
import SkewRestorationClock.Strip.WordsPrivP3Eng
import SkewRestorationClock.Strip.WordsPrivP3Reading
import SkewRestorationClock.Grid.TrialMixed

/-!
# `lem:private-return` at the `p = 3`, `w = 1`, `N = 22` pair, with the actual source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

`p3_privateReturn_actual` is `lemPrivateReturn_final_of_trial_mixed` for the mate `p3Mate` with
the board of the actual source `p3Src` (the composite `markP3W1 ∘ srcP3`) in the source binders
`LF`, `hF`, `h0F`, `hlastF`, `hχ`, `SFp`, `SFm`, `stp`, `stm`, `hsrcS`, `hsrcE`.  The two profiles
have the same span `22` but `rfl` does not see it, so the source facts are proved on
`Prof.span p3Src` and carried to the index set of the mate by a generic `m` and
`h : Prof.span p3Src = m` (`p3_srcFacts`).  `hχ` is `p3_chi` (equal Schur functions and proper
determinants).  The mate and the trial data come from `p3e_stripHyp`, `p3e_strips` and `p3e_ratios`
(`WordsPrivP3Eng`).  No hypothesis remains.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

/-- **The source board on an index set `m` equal to `Prof.span p3Src`.** -/
theorem p3_srcFacts (m : ℕ) (h : Prof.span p3Src = m) :
    ∃ (LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CF IF : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LF CF IF ∧ (0 : Fin (m + 1)) ∉ CF ∧
      Fin.last m ∉ IF ∧
      coeff m (valueV m LF jtSeries) = coeff (Prof.span p3Mate) (valueV (Prof.span p3Mate)
        (Prof.properPaddedInverse p3Mate) jtSeries) ∧
      StripHyp (projOp m LF jtSeries) (compN LF) 3 1 7 ∧
      StripHyp (projOp m (antiT LF) jtSeries) (compN (antiT LF)) 3 1 7 ∧
      (∀ i ≤ 7 - 1, blk (projOp m LF jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
          (3 - 1 - 2 + 1) = blk (projOp m LF jtSeries) (1 + 1) (1 + 1) (3 - 1 - 2 + 1)) ∧
      (∀ i ≤ 7 - 1, blk (projOp m (antiT LF) jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
          (3 - 1 - 2 + 1) = blk (projOp m (antiT LF) jtSeries) (1 + 1) (1 + 1)
          (3 - 1 - 2 + 1)) ∧
      (∀ i ≤ 7, SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (i * 3) 3) ∧
      (∀ i ≤ 7, ¬ ((∃ a' l', trialLarge 1 p3A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
          (∃ a' l', p3Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
        SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries)
          (i * 3 + (1 + 1)) 3) := by
  subst h
  exact ⟨Prof.properPaddedInverse p3Src, _, _,
    Prof.isPaddedInverse_properPaddedInverse (P := p3Src),
    Prof.properPadded_zero_notMem (P := p3Src), Prof.properPadded_last_notMem (P := p3Src),
    p3_chi, p3Src_stripHyp.1, p3Src_stripHyp.2, p3Src_stp, p3Src_stm, p3Src_hsrcS, p3Src_hsrcE⟩

theorem p3_privateReturn_actual :
    ∃ LT : Matrix (Fin (Prof.span p3Mate + 1)) (Fin (Prof.span p3Mate + 1)) LambdaField,
      PrivateReturnFinal p3Mate markP3W1.E LT (trialRatio p3Mate (markP3W1.compose p3TrialOuter))
        (trialRatio' p3Mate (markP3W1.compose p3TrialOuter)) 3 1 7
        (trialLarge 1 p3A (fun _ => cellD)) := by
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ, SFp, SFm, stp, stm, hsrcS, hsrcE⟩ :=
    p3_srcFacts (Prof.span p3Mate) (by rw [p3Src_span, p3Mate_span])
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP3W1_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP3W1_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨l, l', hl0, hl0', hs, hs'⟩ := p3e_strips
  obtain ⟨hR, hspR, hRrow⟩ := row8_facts
  obtain ⟨gR, gR', aR, aR'⟩ := p3e_ratios
  exact lemPrivateReturn_final_of_trial_mixed (ω := markP3W1) (s0 := s') (t0 := t') (p := 3)
    (r := 1) (M := 7) (a := p3A) (D := fun _ => cellD) (P₂ := p3Mate) (w := 1) (t := 1)
    markP3W1_legal markP3W1_period (by norm_num) hph markP3W1_width p3Layout
    (fun i hi => p3_childSetting)
    (by
      rw [markP3W1_width]
      intro A B hc hsp
      obtain ⟨i, hi, e1, e2⟩ := p3_kids A B hc hsp
      exact ⟨i, hi, e1, by simpa [cellD_span] using e2⟩)
    (by norm_num) (by norm_num) (by rw [p3Mate_span]) hF h0F hlastF hχ SFp SFm p3Large' p3_Lp
    p3_Lm stp stm p3e_hDelta p3_hlayM hsrcS hsrcE p3_hrefl p3e_hstart
    (fun i hi => by simp [cellD_span]) hR hspR (by norm_num) hRrow hl0 hl0' hs hs' gR gR'
    aR aR'

end SkewRestorationClock.Strip
