/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsStripBelow.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsStripLemma
import SkewRestorationClock.Grid.CoframeBelow
import SkewRestorationClock.Grid.CoframeFinal

/-!
# `lem:strip` for a legal mark over a row strip: only `σ_s ≠ 0` is assumed

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`,
`eq:strip`).

`lem_strip_of_below` is `lem_strip_of_coframe` with the coframe input produced by
`Grid.coframeOf_of_below` (the coarse letters of the row strip, `c_1, …, c_{N-1}`, are independent):
for a legal mark `ω` of period `p ≥ 2` with phases `(s, t)` and, for the half-turn, `(s', t')`,
a row outer `R` of span `N`, a connected outer `A` of span `M < N`, and the nonvanishing of the
second sequences `σ_s`, `σ'_{s'}` of the two reads (the paper's `a_0 b_0 ≠ 0`), the strip formula
in both reads below `M p`, `χ_{A ∘ L} = α χ_A(c)`, the final-head correction and the bounds
`StripBounds` hold.  `lem_strip_p3_below` is the instance at `markP3W1`, with every hypothesis
taken from `p3w1_coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Probes SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

theorem lem_strip_of_below {ω : MarkedInner} {R A : Diagram} {p M N s t s' t' : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    (hph' : ω.rotate.HasPhases s' t') (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0) :
    StripConclusion ω R A p M := by
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hper
  have hRr := isConnectedSkew_rotate hR
  have hspRr : span (rotate R) = N := by rw [span_rotate]; exact hspR
  have hAs : Prof.span (cellProfile A).2 = M := by rw [Domino.span_cellProfile hA]; exact hspA
  have hArs : Prof.span (cellProfile (rotate A)).2 = M := by
    rw [Domino.span_cellProfile (isConnectedSkew_rotate hA), span_rotate]; exact hspA
  refine lem_strip_of_coframe hω hper hf hA hR hspA hspR hMN hRrow ?_
  exact Grid.coframeOf_of_below
    (c := PowerSeries.mk fun i => coeff (i * p + s) (diagSignal (ω.compose R)
      (xPortLabel ω.case)) / coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (c' := PowerSeries.mk fun i => coeff (i * p + s') (diagSignal (ω.rotate.compose (rotate R))
      (xPortLabel ω.rotate.case)) / coeff s' (diagSignal (ω.rotate.compose (rotate R))
      (xPortLabel ω.rotate.case)))
    hω hper hf hph hR hspR hRrow hσ (fun i => coeff_mk _ _) (by omega) hωr hpr hph' hRr hspRr
    (wordY_rotate_row hR hspR hRrow) hσ' (fun i => coeff_mk _ _) (by omega)

/-- **Instance at `markP3W1`**: every hypothesis of `lem_strip_of_below`, with the phases and the
nonvanishing of the second sequences from the coframe `p3w1_coframe`. -/
theorem lem_strip_p3_below :
    ∃ l l' c : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ n, n < 7 * 3 → coeff n (diagU (markP3W1.compose matP3A)) =
        coeff n (diagU (markP3W1.compose (skewOf [8] [])) * gridExpand 3 l)) ∧
      StripBounds (projOp _ (bdL (markP3W1.compose matP3A)) jtSeries)
        (kPlus (markP3W1.compose matP3A)) 3 markP3W1.width 7 := by
  obtain ⟨s0, t0, s1, t1, -, -, hph, hph', hσ, hσ', -⟩ :=
    p3w1_coframe outers_connected.2.2.2.1 (by rw [outers_span.2.2.2.1])
  obtain ⟨l, l', c, h0, h0', h1, -, -, -, ⟨hb, -, -⟩⟩ :=
    lem_strip_of_below (ω := markP3W1)
    (R := skewOf [8] []) (A := matP3A) (p := 3) (M := 7) (N := 8) markP3W1_legal
    markP3W1_period (by norm_num) hph hph' outers_connected.2.2.2.1 p3w1_row_words.1
    outers_span.2.2.2.1 (by decide +kernel) (by norm_num) (by decide +kernel) hσ hσ'
  exact ⟨l, l', c, h0, h0', h1, hb⟩

/-- **`lem:strip` for every legal mark and every connected outer shorter than the row strip.**  The
only hypotheses are those of the paper: a legal mark of period `p ≥ 2`, a row outer `R` of span `N`
(a connected outer whose column word vanishes on `1..N`), and a connected outer `A` of span `M < N`.
The phases, `σ_s ≠ 0` (`Grid.sigma_port_ne_zero`) and the independence of the coarse letters
(`Grid.coframeOf_of_long_row`) are derived. -/
theorem lem_strip {ω : MarkedInner} {R A : Diagram} {p M N : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    StripConclusion ω R A p M := by
  have hωr := MarkedInner.isLegal_rotate hω
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have hRr := isConnectedSkew_rotate hR
  have hspRr : span (rotate R) = N := by rw [span_rotate]; exact hspR
  have hAs : Prof.span (cellProfile A).2 = M := by rw [Domino.span_cellProfile hA]; exact hspA
  have hArs : Prof.span (cellProfile (rotate A)).2 = M := by
    rw [Domino.span_cellProfile (isConnectedSkew_rotate hA), span_rotate]; exact hspA
  exact lem_strip_of_coframe hω hper hf hA hR hspA hspR hMN hRrow
    (Grid.coframeOf_of_long_row hω hper hf hph hR hspR hRrow (by omega) hph' hspRr
      (wordY_rotate_row hR hspR hRrow) (by omega))

/-- **Instance of `lem_strip`** with the paper's hypotheses only: `markP3W1`, the row `(8)` and the
outer `matP3A`. -/
theorem lem_strip_p3_final :
    ∃ l l' c : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ n, n < 7 * 3 → coeff n (diagU (markP3W1.compose matP3A)) =
        coeff n (diagU (markP3W1.compose (skewOf [8] [])) * gridExpand 3 l)) ∧
      StripBounds (projOp _ (bdL (markP3W1.compose matP3A)) jtSeries)
        (kPlus (markP3W1.compose matP3A)) 3 markP3W1.width 7 := by
  obtain ⟨l, l', c, h0, h0', h1, -, -, -, ⟨hb, -, -⟩⟩ :=
    lem_strip (ω := markP3W1) (R := skewOf [8] [])
    (A := matP3A) (p := 3) (M := 7) (N := 8) markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3w1_row_words.1 outers_span.2.2.2.1 (by decide +kernel)
    (by norm_num) (by decide +kernel)
  exact ⟨l, l', c, h0, h0', h1, hb⟩

/-- **The whole conclusion of `lem:strip` at a concrete instance** (`markP3W1`, row `(8)`, outer
`matP3A`): every hypothesis of `lem_strip` holds there. -/
theorem lem_strip_p3_conclusion : StripConclusion markP3W1 (skewOf [8] []) matP3A 3 7 :=
  lem_strip (N := 8) markP3W1_legal markP3W1_period (by norm_num) outers_connected.2.2.2.1
    p3w1_row_words.1 outers_span.2.2.2.1 (by decide +kernel) (by norm_num) (by decide +kernel)

end SkewRestorationClock.Strip
