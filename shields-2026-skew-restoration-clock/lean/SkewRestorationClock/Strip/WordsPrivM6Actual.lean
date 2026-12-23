/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPrivM6SrcSide

/-!
# `lem:private-return` at the `p = 4`, `w = 1`, `N = 25` pair, with the actual source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

`m6_privateReturn_actual` is `lemPrivateReturn_final_of_trial_mixed` for the mate `m6Mate` with the
board of the actual source `m6Src` (the composite `markP4W1 ∘ m6SrcOuter`) in the source binders
`LF`, `hF`, `h0F`, `hlastF`, `hχ`, `SFp`, `SFm`, `stp`, `stm`, `hsrcS`, `hsrcE`.  As for `p3`, the
source facts are proved on `Prof.span m6Src` and carried to the index set of the mate by a generic
`m` and `h : Prof.span m6Src = m` (`m6_srcFacts`).  The mate and the two-child trial data come from
`m6e_stripHyp`, `m6e_strips` and `m6e_ratios` (`WordsPrivM6Eng`).  No hypothesis remains.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- **The source board on an index set `m` equal to `Prof.span m6Src`.** -/
theorem m6_srcFacts (m : ℕ) (h : Prof.span m6Src = m) :
    ∃ (LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CF IF : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LF CF IF ∧ (0 : Fin (m + 1)) ∉ CF ∧
      Fin.last m ∉ IF ∧
      coeff m (valueV m LF jtSeries) = coeff (Prof.span m6Mate) (valueV (Prof.span m6Mate)
        (Prof.properPaddedInverse m6Mate) jtSeries) ∧
      StripHyp (projOp m LF jtSeries) (compN LF) 4 1 6 ∧
      StripHyp (projOp m (antiT LF) jtSeries) (compN (antiT LF)) 4 1 6 ∧
      (∀ i ≤ 6 - 1, blk (projOp m LF jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
          (4 - 1 - 2 + 1) = blk (projOp m LF jtSeries) (1 + 1) (1 + 1) (4 - 1 - 2 + 1)) ∧
      (∀ i ≤ 6 - 1, blk (projOp m (antiT LF) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
          (4 - 1 - 2 + 1) = blk (projOp m (antiT LF) jtSeries) (1 + 1) (1 + 1)
          (4 - 1 - 2 + 1)) ∧
      (∀ i ≤ 6, SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (i * 4) 4) ∧
      (∀ i ≤ 6, ¬ ((∃ a' l', trialLarge 2 m6A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
          (∃ a' l', m6Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
        SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries)
          (i * 4 + (1 + 1)) 4) := by
  subst h
  exact ⟨Prof.properPaddedInverse m6Src, _, _,
    Prof.isPaddedInverse_properPaddedInverse (P := m6Src),
    Prof.properPadded_zero_notMem (P := m6Src), Prof.properPadded_last_notMem (P := m6Src),
    m6_chi, m6Src_stripHyp.1, m6Src_stripHyp.2, m6Src_stp, m6Src_stm, m6Src_hsrcS, m6Src_hsrcE⟩

theorem m6_privateReturn_actual :
    ∃ LT : Matrix (Fin (Prof.span m6Mate + 1)) (Fin (Prof.span m6Mate + 1)) LambdaField,
      PrivateReturnFinal m6Mate markP4W1.E LT (trialRatio m6Mate (markP4W1.compose m6TrialOuter))
        (trialRatio' m6Mate (markP4W1.compose m6TrialOuter)) 4 1 6
        (trialLarge 2 m6A (fun _ => cellD)) := by
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ, SFp, SFm, stp, stm, hsrcS, hsrcE⟩ :=
    m6_srcFacts (Prof.span m6Mate) (by rw [m6Src_span, m6Mate_span])
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W1_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W1_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨l, l', hl0, hl0', hs, hs'⟩ := m6e_strips
  obtain ⟨hR, hspR, hRrow⟩ := row7_facts
  obtain ⟨gR, gR', aR, aR'⟩ := m6e_ratios
  exact lemPrivateReturn_final_of_trial_mixed (ω := markP4W1) (s0 := s') (t0 := t') (p := 4)
    (r := 2) (M := 6) (a := m6A) (D := fun _ => cellD) (P₂ := m6Mate) (w := 1) (t := 1)
    markP4W1_legal markP4W1_period (by norm_num) hph markP4W1_width m6Layout
    (fun i hi => by
      interval_cases i
      · simpa [m6A] using m6_childSettings.1
      · simpa [m6A] using m6_childSettings.2)
    (by
      rw [markP4W1_width]
      intro A B hc hsp
      obtain ⟨i, hi, e1, e2⟩ := m6_kids A B hc hsp
      exact ⟨i, hi, e1, by simpa [cellD_span] using e2⟩)
    (by norm_num) (by norm_num) (by rw [m6Mate_span]) hF h0F hlastF hχ SFp SFm m6Large' m6_Lp
    m6_Lm stp stm m6e_hDelta m6_hlayM hsrcS hsrcE m6_hrefl m6e_hstart
    (fun i hi => by simp [cellD_span]) hR hspR (by norm_num) hRrow hl0 hl0' hs hs' gR gR'
    aR aR'

end SkewRestorationClock.Strip
