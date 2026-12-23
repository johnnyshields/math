/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CompositeData
import SkewRestorationClock.Grid.CoframeFinal
import SkewRestorationClock.Strip.RowOuter

/-!
# The source-side inputs of `lem:private-return` for every chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`) and «Private return» (`lem:private-return`).

For a legal mark `ω` of period `p` and any connected outer `A` of span `M ≥ 1`, the coframe input
`CoframeOf ω R A p` holds for the row `R` of `M + 1` cells (`Grid.coframeOf_of_long_row`: `A` is
shorter than the row), so `composite_data_of_coframe` gives the strip hypotheses of both reads, the
stationary blocks of both reads and the source cross-zero entries of the composite `ω ∘ A` with no
coframe hypothesis: `composite_data_of_chart`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **`CoframeOf` for every connected outer** (against the row of `M + 1` cells). -/
theorem coframeOf_chart {ω : MarkedInner} {p M : ℕ} {A : Diagram} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A) (hspA : span A = M) (hM : 1 ≤ M) :
    CoframeOf ω (rowOuter (M + 1) (by omega)) A p := by
  have hωr := MarkedInner.isLegal_rotate hω
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  have hRr := isConnectedSkew_rotate hR
  have hspRr : span (rotate (rowOuter (M + 1) (by omega))) = M + 1 := by
    rw [span_rotate]; exact hspR
  have hAs : Prof.span (cellProfile A).2 = M := by rw [Domino.span_cellProfile hA]; exact hspA
  have hArs : Prof.span (cellProfile (rotate A)).2 = M := by
    rw [Domino.span_cellProfile (isConnectedSkew_rotate hA), span_rotate]; exact hspA
  exact Grid.coframeOf_of_long_row hω hp hf hph hR hspR hRrow (by omega) hph' hspRr
    (wordY_rotate_row hR hspR hRrow) (by omega)

/-- **The source-side inputs of a composite from the legal mark alone.** -/
theorem composite_data_of_chart {ω : MarkedInner} {p M w : ℕ} {A : Diagram}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hww : ω.width = w) (hw : w + 2 ≤ p)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hM : 1 ≤ M) :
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
      (i * p) p) :=
  composite_data_of_coframe hω hper hf hww hw hA hspA hM (rowOuter_connected (M + 1) (by omega))
    (span_rowOuter (M + 1) (by omega)) (by omega)
    (fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi) (coframeOf_chart hω hper hf hA hspA hM)

end SkewRestorationClock.Probes
