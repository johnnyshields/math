/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CompositeData.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.ReadingTurn
import SkewRestorationClock.Grid.StripSource

/-!
# The strip data of a composite board from the coframe input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`) and
«Private return» (`lem:private-return`).

For a composite `B = ω ∘ A` over the row strip `Rrow` with the coframe input, `composite_data_of_coframe`
collects what the source board of the private-return theorem needs: `StripHyp` of both readings of the proper
board, the stationarity of the principal blocks of both readings on the private windows, and
`SourceCrossZero` at every head start `i p`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- **The strip data of a composite from the coframe input.** -/
theorem composite_data_of_coframe {ω : MarkedInner} {p M N w : ℕ} {A Rrow : Diagram}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hww : ω.width = w) (hw : w + 2 ≤ p)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hM : 1 ≤ M) (hRconn : IsConnectedSkew Rrow)
    (hspR : span Rrow = N) (hMN : M ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (hcA : CoframeOf ω Rrow A p) :
    StripHyp (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (compN (bdL (ω.compose A))) p w M ∧
    StripHyp (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
        (compN (antiT (bdL (ω.compose A)))) p w M ∧
    (∀ i ≤ M - 1, blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (w + 1) (w + 1) (p - w - 2 + 1)) ∧
    (∀ i ≤ M - 1, blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
          (antiT (bdL (ω.compose A))) jtSeries)
        ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
        (w + 1) (w + 1) (p - w - 2 + 1)) ∧
    (∀ i ≤ M, SourceCrossZero
      (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
      (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
      (i * p) p) := by
  subst hww
  have hp0 : 0 < p := by omega
  obtain ⟨l1, l1', h10, h10', h1, h1'⟩ := outer_strips_of_coframe (p := p) (M := M) (N := N)
    hω hper hf hA hspA hRconn hspR hMN hRrow hcA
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
  obtain ⟨S1, S2⟩ := stripHyp_of_mateStrip hH h0H hlastH (p := p) (w := ω.width) (M := M) hp0
    (by omega) hspB ⟨r1, r2, p1.mono (by omega), p2.mono (by omega)⟩
  exact ⟨S1, S2, stp_of_periodic _ hp0 hw hM p1, stp_of_periodic _ hp0 hw hM p2,
    fun i hi => sourceCrossZero_headStart hω hper hf hA hRconn hspA hspR hMN hRrow h10 h10' h1 h1' hi⟩

end SkewRestorationClock.Probes
