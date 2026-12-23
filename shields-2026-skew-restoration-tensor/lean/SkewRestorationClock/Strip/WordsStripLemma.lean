/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsStripLemma.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsStripIndep
import SkewRestorationClock.Strip.Low
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Strip.ChiFormula
import SkewRestorationClock.Strip.WordsPairCoframe
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# `lem:strip` from the independence of the coarse letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`,
`eq:strip`).

`lem_strip_of_coframe`: for a legal mark `ω` of period `p ≥ 2`, a connected outer `A` of span
`M` and a row outer `R` of span `N > M`, if the row strip has the coframe input for `A`
(`CoframeOf`: the phases, `a_0 b_0 ≠ 0`, the coarse letters `c_j = σ_{j p + s} / σ_s` and the padded
inverses of the coarse squares of `A` and of its half-turn, which is the independence of the
`c_j`), then with
`l = U_A(c)`, `l' = U_{A^*}(c')` the unit of the coarse square, `c` the coarse letters:

* `U_{A ∘ L} = γ_L l(z^p) (mod z^{M p})` and the same for the turned unit with `l'`;
* `χ_{A ∘ L} = α χ_A(c)` with `α ≠ 0` and `α` killed by every derivation that kills `h_0, …, h_w`;
* the last head of `U_{A ∘ L}` differs from the strip formula by `χ_A(c) / c_1` times a low vector;
* the row and column bounds `StripBounds` of the proper board and of `kPlus`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Probes SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **The conclusion of `lem:strip`.**  The coarse letters are `c_j = σ_{j p + s} / σ_s` with `σ`
the second sequence of the row strip `ω ∘ R` at the phase `s` (`σ_s ≠ 0`); `l = U_A(c)` is the unit
of the padded inverse of the coarse square of `A`; then the strip formula, `χ_{A ∘ L} = α χ_A(c)`
with `α` low, the correction on the final head, and the row and column bounds. -/
def StripConclusion (ω : MarkedInner) (R A : Diagram) (p M : ℕ) : Prop :=
    ∃ l l' c : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ n, n < M * p →
        coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l)) ∧
      (∀ n, n < M * p →
        coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
          jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
          (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l')) ∧
      (∃ α : LambdaField, α ≠ 0 ∧
        (∀ D : DerOn LambdaField, (∀ i ≤ ω.width, D (coeff i jtSeries) = 0) → D α = 0) ∧
        coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A)) = α * coeff M (c * l)) ∧
      (∀ k, k ≤ span (ω.compose A) →
        coeff k (diagU (ω.compose A)) = coeff k (diagU (ω.compose R) * gridExpand p l +
          PowerSeries.C (coeff M (c * l) / coeff 1 c) * (X ^ ((M - 1) * p) *
            (diagU (ω.compose cell1) - diagU (ω.compose R))))) ∧
      StripBounds (projOp _ (bdL (ω.compose A)) jtSeries) (kPlus (ω.compose A)) p ω.width M ∧
      (∃ Lc, IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
          (Finset.univ.image (Prof.properCol (cellProfile A).2))
          (Finset.univ.image (Prof.properRow (cellProfile A).2)) ∧
        l = unitU (Prof.span (cellProfile A).2) Lc c) ∧
      (∃ s t : ℕ, ω.HasPhases s t ∧
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 ∧
        ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
          coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))

theorem lem_strip_of_coframe {ω : MarkedInner} {R A : Diagram} {p M N : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (h : CoframeOf ω R A p) :
    StripConclusion ω R A p M := by
  unfold StripConclusion
  obtain ⟨s0, t0, s1, t1, c, c', hph, hph', hσ, hσ', hHc, hHc', ⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := h
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hRr : IsConnectedSkew (rotate R) := isConnectedSkew_rotate hR
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hper
  have hsp : Prof.span (cellProfile A).2 = M := by
    rw [Domino.span_cellProfile hA, hspA]
  have hl := unitU_flags (cellProfile A).2 hLc
  have hl0 := hl.1
  have hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 →
      coeff j (unitU (Prof.span (cellProfile A).2) Lc (c)) = 0 := fun j h1 h2 hy =>
    hl.2.1 j h1 (by rw [hsp]; omega) (by rw [← Domino.wordY_cellProfile hA]; exact hy)
  have hlX : ∀ j, j < M → wordX A j = 1 →
      coeff j (c * unitU (Prof.span (cellProfile A).2) Lc (c)) = 0 :=
    fun j hj hx => by
      have := hl.2.2 j (by rw [hsp]; exact hj) (by rw [← Domino.wordX_cellProfile hA]; exact hx)
      simpa using this
  have hlM : coeff M (unitU (Prof.span (cellProfile A).2) Lc (c)) = 0 := by
    have hpos := Words.span_pos hA
    exact hl.2.1 M (by rw [← hspA]; exact hpos) (by rw [hsp])
      (by rw [← Domino.wordY_cellProfile hA, ← hspA]; exact wordY_span hA)
  have hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) *
        gridExpand p (unitU (Prof.span (cellProfile A).2) Lc (c))) :=
    strip_formula_unitU hω hper hf hph hA hR hspA hspR hMN.le hRrow hσ hHc hLc
  have hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p
          (unitU (Prof.span (cellProfile (rotate A)).2) Lc' (c'))) := by
    have key := strip_formula_unitU hωr hpr hf hph' hAr hRr
      (by rw [span_rotate]; exact hspA) (by rw [span_rotate]; exact hspR) hMN.le
      (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
    have hCA := hω.isConnectedSkew_compose hA
    have hCR := hω.isConnectedSkew_compose hR
    rw [MarkedInner.rotate_compose hA.2.1 ω, MarkedInner.rotate_compose hR.2.1 ω,
      diagU_rotate hCA, diagU_rotate hCR] at key
    exact key
  have hl0' := (unitU_flags (cellProfile (rotate A)).2 hLc').1
  have hM1 : 1 ≤ M := hspA ▸ Words.span_pos hA
  obtain ⟨hc1, hα0, hαeq⟩ := chi_formula hω hper hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY
    hlX hlM
  refine ⟨_, _, c, hl0, hl0', hstrip, hstrip', ⟨_, div_ne_zero hα0 hc1, ?_, hαeq⟩,
    strip_last_head hω hper hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM,
    stripBounds_of_strip hω hper hf hA hR hspA hspR hMN.le hRrow hl0 hl0' hstrip hstrip',
    ⟨Lc, hLc, rfl⟩, ⟨s0, t0, hph, hσ, hHc⟩⟩
  intro D hD
  exact alpha_low hω hper hf hph hR hspR (by omega) hRrow hσ hHc D hD

/-- **`lem:strip` from the independence of the coarse letters on the row strip.** -/
theorem lem_strip_of_independent {ω : MarkedInner} {R A : Diagram} {p M N : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (h : CoarseIndependent ω R p) (h' : CoarseIndependent ω.rotate (rotate R) p) :
    StripConclusion ω R A p M :=
  lem_strip_of_coframe hω hper hf hA hR hspA hspR hMN hRrow (coframeOf_of_independent h h' A)

/-- A connected outer of span `3` with a nonvanishing row and column word. -/
theorem w4_outerA_facts : IsConnectedSkew (skewOf [2, 1] []) ∧ span (skewOf [2, 1] []) = 3 := by
  decide +kernel

/-- **Instance of `lem_strip_of_independent`**: the mark `rowInnerFour` (period `3`, width `2`)
over the row `(5)` and the outer `(2, 1)`; every hypothesis is discharged. -/
theorem lem_strip_w4 :
    ∃ l l' c : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ n, n < 3 * 3 → coeff n (diagU (rowInnerFour.compose (skewOf [2, 1] []))) =
        coeff n (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 l)) ∧
      StripBounds (projOp _ (bdL (rowInnerFour.compose (skewOf [2, 1] []))) jtSeries)
        (kPlus (rowInnerFour.compose (skewOf [2, 1] []))) 3 rowInnerFour.width 3 := by
  obtain ⟨l, l', c, h0, h0', h1, -, -, -, ⟨hb, -, -⟩⟩ :=
    lem_strip_of_independent (ω := rowInnerFour)
    (R := skewOf [5] []) (A := skewOf [2, 1] []) (p := 3) (M := 3) (N := 5) w4_legal
    (by decide) (by norm_num) w4_outerA_facts.1 w4_rowOuter.1 w4_outerA_facts.2 w4_rowOuter.2.1
    (by norm_num) w4_rowOuter.2.2 w4_coarseIndependent.1 w4_coarseIndependent.2
  exact ⟨l, l', c, h0, h0', h1, hb⟩

/-- **Instances at the held pairs**: `lem:strip` for the pair marks `markP3W1` (period `3`, outer
`matP3A` of span `7`, row `(8)`) and `markP4W1` (period `4`, outer `matP4` of span `4`, row `(7)`),
from the coframe `p3w1_coframe`, `p4w1_coframe` (gapped inverse). -/
theorem lem_strip_p3 :
    ∃ l l' c : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ n, n < 7 * 3 → coeff n (diagU (markP3W1.compose matP3A)) =
        coeff n (diagU (markP3W1.compose (skewOf [8] [])) * gridExpand 3 l)) ∧
      StripBounds (projOp _ (bdL (markP3W1.compose matP3A)) jtSeries)
        (kPlus (markP3W1.compose matP3A)) 3 markP3W1.width 7 := by
  obtain ⟨l, l', c, h0, h0', h1, -, -, -, ⟨hb, -, -⟩⟩ :=
    lem_strip_of_coframe (ω := markP3W1)
    (R := skewOf [8] []) (A := matP3A) (p := 3) (M := 7) (N := 8) markP3W1_legal
    markP3W1_period (by norm_num) outers_connected.2.2.2.1 p3w1_row_words.1
    outers_span.2.2.2.1 (by decide +kernel) (by norm_num) (by decide +kernel)
    (p3w1_coframe outers_connected.2.2.2.1 (by rw [outers_span.2.2.2.1]))
  exact ⟨l, l', c, h0, h0', h1, hb⟩

theorem lem_strip_p4 :
    ∃ l l' c : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ n, n < 4 * 4 → coeff n (diagU (markP4W1.compose matP4)) =
        coeff n (diagU (markP4W1.compose (skewOf [7] [])) * gridExpand 4 l)) ∧
      StripBounds (projOp _ (bdL (markP4W1.compose matP4)) jtSeries)
        (kPlus (markP4W1.compose matP4)) 4 markP4W1.width 4 := by
  obtain ⟨l, l', c, h0, h0', h1, -, -, -, ⟨hb, -, -⟩⟩ :=
    lem_strip_of_coframe (ω := markP4W1)
    (R := skewOf [7] []) (A := matP4) (p := 4) (M := 4) (N := 7) markP4W1_legal
    markP4W1_period (by norm_num) outers_connected.2.1 p4w1_row_words.1
    outers_span.2.1 (by decide +kernel) (by norm_num) (by decide +kernel)
    (p4w1_coframe outers_connected.2.1 (by rw [outers_span.2.1]; norm_num))
  exact ⟨l, l', c, h0, h0', h1, hb⟩

end SkewRestorationClock.Strip
