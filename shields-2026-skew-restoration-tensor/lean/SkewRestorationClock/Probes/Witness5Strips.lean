/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Witness5Strips.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.Witness5
import SkewRestorationClock.Probes.TrialBoardFull
import SkewRestorationClock.Probes.CoframeRow

/-!
# The strip restrictions and the ratios at a mate that differs from its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`) and
«Calibration on the pitch grid».

Over the single-row strip `rowInnerFour ∘ (6)` the coframe input holds for every outer
(`coframeOf_rowStrip`).  `outer_strips_of_coframe` turns it into the strip identities
`U = γ · l(z^p)` of `ω ∘ A`, forward and turned, below `M p`, for any connected outer `A` of span `M`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **The strip identities of any connected outer over a row strip, from the coframe input.** -/
theorem outer_strips_of_coframe {ω : MarkedInner} {p M N : ℕ} {A Rrow : Diagram} (hω : ω.IsLegal)
    (hper : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A) (hspA : span A = M)
    (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0) (h : CoframeOf ω Rrow A p) :
    ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ k, k < M * p → coeff k (diagU (ω.compose A)) =
        coeff k (diagU (ω.compose Rrow) * gridExpand p l)) ∧
      (∀ k, k < M * p →
        coeff k (unitU (Prof.span (cellProfile (ω.compose A)).2)
            (antiT (bdL (ω.compose A))) jtSeries) =
          coeff k (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
            (antiT (bdL (ω.compose Rrow))) jtSeries * gridExpand p l')) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', ⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := h
  refine ⟨_, _, (unitU_flags _ hLc).1, (unitU_flags _ hLc').1,
    strip_formula_unitU hω hper hf hph hA hRrow' hspA hspR hMN hRrow hσ hHc hLc, ?_⟩
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hper
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hRr : IsConnectedSkew (rotate Rrow) := isConnectedSkew_rotate hRrow'
  have key := strip_formula_unitU hωr hpr hf hph' hAr hRr
    (by rw [span_rotate]; exact hspA) (by rw [span_rotate]; exact hspR) hMN
    (wordY_rotate_row hRrow' hspR hRrow) hσ' hHc' hLc'
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hRrow'
  rw [MarkedInner.rotate_compose hA.2.1 ω, MarkedInner.rotate_compose hRrow'.2.1 ω,
    diagU_rotate hCA, diagU_rotate hCR] at key
  exact key

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w5_rowB_words :
    span (rowInnerFour.compose (skewOf [6] [])) = 19 ∧
      (∀ k, 1 ≤ k → k ≤ 19 → wordY (rowInnerFour.compose (skewOf [6] [])) k = 0) ∧
    span (rowInnerFour.rotate.compose (rotate (skewOf [6] []))) = 19 ∧
      (∀ k, 1 ≤ k → k ≤ 19 →
        wordY (rowInnerFour.rotate.compose (rotate (skewOf [6] []))) k = 0) ∧
    IsConnectedSkew (skewOf [6] []) ∧ span (skewOf [6] []) = 6 ∧
      (∀ i, 1 ≤ i → i ≤ 6 → wordY (skewOf [6] []) i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem w5_coframe (A : Diagram) : CoframeOf rowInnerFour (skewOf [6] []) A 3 :=
  coframeOf_rowStrip (ω := rowInnerFour) (R := skewOf [6] []) (A := A) (p := 3) w4_legal
    (by norm_num) w5_rowB_words.2.2.2.2.1 rfl rfl
    (fun k hk1 hk => w5_rowB_words.2.1 k hk1 (by rw [w5_rowB_words.1] at hk; exact hk))
    (fun k hk1 hk => w5_rowB_words.2.2.2.1 k hk1 (by rw [w5_rowB_words.2.2.1] at hk; exact hk))
    (by decide)

end SkewRestorationClock.Probes
