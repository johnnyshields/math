/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateReading.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.CalibrationRows
import SkewRestorationClock.Probes.PackOfTrial

/-!
# The forward reading of a composite mate against a trial of the same strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), forward
reading.

For a composite mate `B = ω ∘ A` and the trial `ω ∘ T` of a layout (`T = trialOuter r M a D`), both over
one row strip `Rrow` with the coframe input, `readingLayout_of_trial_mate` is the `ReadingLayout` of the
forward reading of the mate for the large intervals of the layout.  The ratios of the units of the mate and
of the trial come from `calibration_of_rowStrips`; the mate's strips and `StripHyp` from
`compositeStrip_full`; the trial board from `trialBoardFull_of_mate`.  The remaining inputs are the words of
the mate at the children (`hmate`), the cuts of the mate at both ends of each large interval, and the cuts
at the start `j p + w + 1` of every window outside the large intervals.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- **The forward reading of a composite mate**, for the large intervals of a layout. -/
theorem readingLayout_of_trial_mate {ω : MarkedInner} {p r M N : ℕ} {a : ℕ → ℕ}
    {D : ℕ → Diagram} {A Rrow : Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    (hw : ω.width + 2 ≤ p) (hlay : TrialLayout r M a D) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hRconn : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (hcA : CoframeOf ω Rrow A p) (hcB : CoframeOf ω Rrow (trialOuter r M a D) p)
    (hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX (cellProfile (ω.compose A)).2.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY (cellProfile (ω.compose A)).2.cells (a i * p + j) = wordY (ω.compose (D i)) j)
    (hcutH : ∀ i, i < r → IsCut (bdL (ω.compose A)) (a i * p) ∧
      IsCut (bdL (ω.compose A)) (a i * p + (span (D i) * p + ω.width + 1)))
    (hfree : ∀ j, j + 1 ≤ M → (∀ a' l', trialLarge r a D a' l' → ¬ (a' ≤ j ∧ j < a' + l')) →
      IsCut (bdL (ω.compose A)) (j * p + (ω.width + 1))) :
    ReadingLayout (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
      (compN (bdL (ω.compose A))) p ω.width M (trialLarge r a D) := by
  have hp0 : 0 < p := by omega
  have hM : 1 ≤ M := hlay.pos
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  obtain ⟨l1, l1', h10, h10', h1, h1'⟩ := outer_strips_of_coframe (p := p) (M := M) (N := N)
    hω hper hf hA hspA hRconn hspR hMN hRrow hcA
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := p) (M := M) (N := N)
    hω hper hf hTc hTs hRconn hspR hMN hRrow hcB
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, -, -⟩ :=
    calibration_of_rowStrips (p := p) (M := M) (N := N) hω hper hf hA hTc hspA hTs hRconn hspR hMN
      hRrow hM hcA hcB
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', -⟩ := hcA
  have hB := hω.isConnectedSkew_compose hA
  have h1r : ∀ k, k < M * p →
      coeff k (diagU (ω.rotate.compose (rotate A))) =
        coeff k (diagU (ω.rotate.compose (rotate Rrow)) * gridExpand p l1') := by
    intro k hk
    rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hRconn]
    exact h1' k hk
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := compositeStrip_full (ω := ω) (p := p) hω hper hf hph hph' hA hRconn
    hspA hspR hMN hRrow h10 h10' h1 h1r
  have hspB : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_cellProfile hB, Strip.span_compose_nat hω hper hA, hspA]
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile (ω.compose A)).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile (ω.compose A)).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile (ω.compose A)).2)
  have SH := (stripHyp_of_mateStrip hH h0H hlastH (p := p) (w := ω.width) (M := M) hp0
    (by omega) hspB ⟨r1, r2, p1.mono (by omega), p2.mono (by omega)⟩).1
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hU, hU', hUe, hUe', hcutT, hselT, hS, hRw, hPer, hKc⟩ :=
    trialBoardFull_of_mate (p := p) (r := r) (M := M) (a := a) (D := D) (Rrow := Rrow) (l := l2)
      (l' := l2') (hph := hph) (hph' := hph') ((cellProfile (ω.compose A)).2) hω hper hf hlay hspB
      hmate hRconn hspR hMN hRrow h20 h20' h2 h2'
  have hpackL : ∀ a' l', trialLarge r a D a' l' →
      CoveredPackLate (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (compN (bdL (ω.compose A))) p a' l' ω.width := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩
    have hfin : a i + span (D i) + 1 ≤ M := hlay.fin i hi
    exact coveredPackLate_of_trial (m := Prof.span (cellProfile (ω.compose A)).2) (p := p)
      (w := ω.width) (Mt := M) (a := a i) (l := span (D i)) (LH := bdL (ω.compose A)) (LT := LT)
      (CH := Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))
      (IH := Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) (CT := CT) (IT := IT)
      hH hT h0H h0T hlastH hlastT (R := R) (R' := R') hp0 (by omega) hspB hfin (hcutH i hi).1
      (hcutH i hi).2 (hcutT i hi).1 (hcutT i hi).2 (hselT i hi)
      (by rw [hUe]; exact hR) (by rw [hUe']; exact hR') hR0 hR0'
      (gR.mono (by nlinarith)) (gRi.mono (by nlinarith)) (gR'i.mono (by nlinarith)) hRw hPer hKc
  have hcut : ∀ j, j + 1 ≤ M → (∀ a' l', trialLarge r a D a' l' → ¬ (a' ≤ j ∧ j < a' + l')) →
      WinCut (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) p
        ω.width j := by
    intro j hj hnl k l hk hl
    exact ext_cut_proj _ jtSeries (hfree j hj hnl) k l hk hl
  exact readingLayout_of_packLate _ hp0 hw hM hspB SH hcut hpackL

end SkewRestorationClock.Probes
