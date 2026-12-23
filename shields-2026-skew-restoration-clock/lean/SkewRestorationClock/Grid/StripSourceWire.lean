/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.StripSource

/-!
# The source crossing entries at both ends of the heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A cross-band upper entry of reach below `p` cannot run from a grid
opening to a phase-`w` close.  Thus the paired source `𝒦` vanishes there by at least one of the two
restrictions."

`sourceCrossZero_heads_of_strip` packages the two ends of a head `J_i` in the form consumed by the
free-head cuts: for every `i ≤ M` satisfying a predicate `Q` (the heads outside the large
intervals), `SourceCrossZero` at `i p` (`sourceCrossZero_headStart`, from the strip identities of
the source composite `ω ∘ A` and of its turn against a row strip `ω ∘ R`) and at
`i p + (w + 1)`.  At the end the entries vanish because the source is cut there
(`sourceCrossZero_headEnd_of_heights`), which needs `heightB A i = 1` and
`heightB A (M - 1 - i) = 1` for `i < M`; for `i = M` the end lies beyond the span and the statement is vacuous.  The heights are
the hypothesis `hQ`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- **`SourceCrossZero` at both ends of the heads selected by `Q`.** -/
theorem sourceCrossZero_heads_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    {Q : ℕ → Prop} (hQ : ∀ i, i < M → Q i → heightB A i = 1 ∧ heightB A (M - 1 - i) = 1) :
    ∀ i, i ≤ M → Q i →
      SourceCrossZero (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
          jtSeries)
        (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
        (i * p) p ∧
      SourceCrossZero (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
          jtSeries)
        (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
        (i * p + (ω.width + 1)) p := by
  intro i hi hQi
  refine ⟨sourceCrossZero_headStart hω hp hf hA hR hspA hspR hMN hRrow hl0 hl0' hstrip hstrip' hi,
    ?_⟩
  rcases Nat.lt_or_ge i M with hlt | hge
  · obtain ⟨h1, h2⟩ := hQ i hlt hQi
    have := sourceCrossZero_headEnd_of_heights hω hp hf hA hspA hlt h1 h2
    rwa [← Nat.add_assoc]
  · have hiM : i = M := le_antisymm hi hge
    have hC := hω.isConnectedSkew_compose hA
    have hsA := span_compose_nat hω hp hA
    rw [hspA] at hsA
    have hspan : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
      rw [span_cellProfile hC, hsA]
    intro a b _ hb _
    have hb2 : (b : ℕ) < Prof.span (cellProfile (ω.compose A)).2 + 1 := b.2
    subst hiM
    omega

end SkewRestorationClock.Grid
