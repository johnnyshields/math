/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsStripIndep.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.CoframeRow

/-!
# Independence of the coarse letters of a row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
first sequence on a row strip is `a_0, 0, …` and the second is `b_0 c_j`, with `a_0 b_0 ≠ 0`,
`c_0 = 1`.  The `c_j`, `j > 0`, are independent."

`CoarseIndependent ω R p` states, for the row strip `ω ∘ R` and the second sequence `σ_i` of its
signal at the label `xPortLabel`: at phases `(s, t)` of `ω`, `σ_s ≠ 0` and the coarse letters
`c_i = σ_{i p + s} / σ_s` are the images of the letters `h_i` under an injective homomorphism
`Λ → Λ`-field (the independence of the `c_j`).  `coframeOf_of_independent` shows that this gives the
coframe input `CoframeOf` for every outer `A`: the padded inverse of the coarse square of `A` exists
(`exists_coarse_paddedInverse`).  `coarseIndependent_of_rowStrip` proves `CoarseIndependent` when
the row strip is a single row and the port label is `X`; `w4_coarseIndependent` is the instance.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Probes PowerSeries

/-- **The paper's two claims on a row strip: `b_0 ≠ 0` and the `c_j` are independent.** -/
def CoarseIndependent (ω : MarkedInner) (R : Diagram) (p : ℕ) : Prop :=
  ∃ (s t : ℕ) (φ : Lambda →+* LambdaField), ω.HasPhases s t ∧
    coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 ∧ Function.Injective φ ∧
    ∀ i, coeff i (coarseSeries φ) =
      coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))

/-- **The coframe input for every outer `A` from the independence on both reads.** -/
theorem coframeOf_of_independent {ω : MarkedInner} {R : Diagram} {p : ℕ}
    (h : CoarseIndependent ω R p) (h' : CoarseIndependent ω.rotate (rotate R) p)
    (A : Diagram) : CoframeOf ω R A p := by
  obtain ⟨s0, t0, φ, hph, hσ, hφ, hHc⟩ := h
  obtain ⟨s1, t1, φ', hph', hσ', hφ', hHc'⟩ := h'
  exact ⟨s0, t0, s1, t1, coarseSeries φ, coarseSeries φ', hph, hph', hσ, hσ', hHc, hHc',
    exists_coarse_paddedInverse (cellProfile A).2 hφ,
    exists_coarse_paddedInverse (cellProfile (rotate A)).2 hφ'⟩

/-- **`CoarseIndependent` when the row strip is a single row with port label `X`.** -/
theorem coarseIndependent_of_rowStrip {ω : MarkedInner} {R : Diagram} {p : ℕ} (hω : ω.IsLegal)
    (hp : 0 < p) (hR : IsConnectedSkew R) (hXa : xPortLabel ω.case = Label.X)
    (hRw : ∀ k, 1 ≤ k → k ≤ span (ω.compose R) → wordY (ω.compose R) k = 0)
    (hW : ω.W.Nonempty) : CoarseIndependent ω R p := by
  have hB := hω.isConnectedSkew_compose hR
  have e1 : diagSignal (ω.compose R) (xPortLabel ω.case) = jtSeries := by
    rw [hXa]
    show jtSeries * diagU (ω.compose R) = jtSeries
    rw [diagU_eq_one_of_words hB hRw, mul_one]
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hs : 0 < s' := by
    rcases hph with ⟨hWe, -, -⟩ | ⟨-, hP⟩
    · exact absurd hW (by rw [hWe]; exact Finset.not_nonempty_empty)
    · have := hP.1; omega
  refine ⟨s', t', coarsePhi p s' hp hs, hph, ?_, coarsePhi_injective p s' hp hs, fun i => ?_⟩
  · rw [e1]; exact coeff_jtSeries_ne_zero _
  · rw [e1, ← ratio_series_eq p s' hp hs (PowerSeries.mk fun i => coeff (i * p + s') jtSeries /
      coeff s' jtSeries) (fun i => coeff_mk _ _), coeff_mk]

/-- **Instance**: the mark `rowInnerFour` over the row `(5)`, both reads, period `3`. -/
theorem w4_coarseIndependent :
    CoarseIndependent rowInnerFour (skewOf [5] []) 3 ∧
      CoarseIndependent rowInnerFour.rotate (rotate (skewOf [5] [])) 3 := by
  have hWr : rowInnerFour.rotate.W.Nonempty := by
    have hup : rowInnerFour.upper.Nonempty := by
      unfold MarkedInner.upper SkewGluing.translate
      exact (by decide : rowInnerFour.W.Nonempty).image _
    show (SkewGluing.rotate rowInnerFour.upper).Nonempty
    unfold SkewGluing.rotate; exact hup.image _
  exact ⟨coarseIndependent_of_rowStrip (ω := rowInnerFour) (R := skewOf [5] []) w4_legal
      (by norm_num) w4_rowOuter.1 rfl
      (fun k hk1 hk => w4_rowB_words.2.1 k hk1 (by rw [w4_rowB_words.1] at hk; exact hk))
      (by decide),
    coarseIndependent_of_rowStrip (ω := rowInnerFour.rotate) (R := rotate (skewOf [5] []))
      (MarkedInner.isLegal_rotate w4_legal) (by norm_num) (isConnectedSkew_rotate w4_rowOuter.1)
      rfl
      (fun k hk1 hk => w4_rowB_words.2.2.2 k hk1 (by rw [w4_rowB_words.2.2.1] at hk; exact hk))
      hWr⟩

end SkewRestorationClock.Strip
