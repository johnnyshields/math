/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoframeRow.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.W4Coframe
import SkewRestorationClock.Strip.WordsCoarseGeneral

/-!
# The coframe input for every outer when the row strip is a single row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The `c_j`,
`j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

`CoframeOf ω R A p` is the coframe input for the outer `A` over the row strip `ω ∘ R`: the phases, the
nonvanishing of the second sequences `σ₀`, `σ₀'`, the coarse letters `H_c`, `H_c'`, and padded inverses
`L_c`, `L_c'` of the coarse squares of `A` and `rotate A`.

When the row strip is a single row (the closed word of `ω ∘ R` vanishes at the interior positions, so its
proper board is empty and `U = 1`, `V = H`) and both the mark and its half-turn are of case `a` or `c` (the
port label is `X`), the second sequence is `σ_i = h_{p i + s}` and `c_i = h_{p i + s} / h_s`.  Strip2's
`exists_paddedInverse_ratio` (`φ : h_k ↦ h_{p k + s} / h_s` is injective, `det_properSquare_coarse_ne_zero`)
gives `L_c` for the coarse square of EVERY profile at these letters, so `coframeOf_rowStrip` holds for every outer
`A` (for a mark with nonempty `W`: then `1 ≤ s` for the phases).  `trial_strips_of_coframe` then gives the strip identities `hstrip`,
`hstrip'` of the trial for every layout.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **The coframe input for the outer `A` over the row strip `ω ∘ R`.** -/
def CoframeOf (ω : MarkedInner) (R A : Diagram) (p : ℕ) : Prop :=
  ∃ (s0 t0 s1 t1 : ℕ) (Hc Hc' : LambdaField⟦X⟧),
    ω.HasPhases s0 t0 ∧ ω.rotate.HasPhases s1 t1 ∧
    coeff s0 (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0 ∧
    coeff s1 (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0 ∧
    (∀ i, coeff i Hc = coeff (i * p + s0) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s0 (diagSignal (ω.compose R) (xPortLabel ω.case))) ∧
    (∀ i, coeff i Hc' = coeff (i * p + s1)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s1 (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case))) ∧
    (∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField, IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2))) ∧
    (∃ Lc' : Matrix (Fin (Prof.span (cellProfile (rotate A)).2 + 1))
        (Fin (Prof.span (cellProfile (rotate A)).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate A)).2) Hc') Lc'
        (Finset.univ.image (Prof.properCol (cellProfile (rotate A)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (rotate A)).2)))

/-- **The coframe input holds for every outer when the row strip is a single row.** -/
theorem coframeOf_rowStrip {ω : MarkedInner} {R A : Diagram} {p : ℕ} (hω : ω.IsLegal) (hp : 0 < p)
    (hR : IsConnectedSkew R) (hXa : xPortLabel ω.case = Label.X)
    (hXb : xPortLabel ω.rotate.case = Label.X)
    (hRw : ∀ k, 1 ≤ k → k ≤ span (ω.compose R) → wordY (ω.compose R) k = 0)
    (hRw' : ∀ k, 1 ≤ k → k ≤ span (ω.rotate.compose (rotate R)) →
      wordY (ω.rotate.compose (rotate R)) k = 0)
    (hW : ω.W.Nonempty) : CoframeOf ω R A p := by
  have hs : ∀ s t : ℕ, ω.HasPhases s t → 0 < s := fun s t hph => by
    rcases hph with ⟨hWe, -, -⟩ | ⟨-, hP⟩
    · exact absurd hW (by rw [hWe]; exact Finset.not_nonempty_empty)
    · have := hP.1; omega
  have hWr : ω.rotate.W.Nonempty := by
    have hup : ω.upper.Nonempty := by
      unfold MarkedInner.upper SkewGluing.translate; exact hW.image _
    show (SkewGluing.rotate ω.upper).Nonempty
    unfold SkewGluing.rotate; exact hup.image _
  have hs' : ∀ s t : ℕ, ω.rotate.HasPhases s t → 0 < s := fun s t hph => by
    rcases hph with ⟨hWe, -, -⟩ | ⟨-, hP⟩
    · exact absurd hWr (by rw [hWe]; exact Finset.not_nonempty_empty)
    · have := hP.1; omega
  have hB := hω.isConnectedSkew_compose hR
  have hωr := MarkedInner.isLegal_rotate hω
  have hB' := hωr.isConnectedSkew_compose (isConnectedSkew_rotate hR)
  have e1 : diagSignal (ω.compose R) (xPortLabel ω.case) = jtSeries := by
    rw [hXa]
    show jtSeries * diagU (ω.compose R) = jtSeries
    rw [diagU_eq_one_of_words hB hRw, mul_one]
  have e2 : diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case) = jtSeries := by
    rw [hXb]
    show jtSeries * diagU (ω.rotate.compose (rotate R)) = jtSeries
    rw [diagU_eq_one_of_words hB' hRw', mul_one]
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s'', rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t'', rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have hH1 : ∀ i, coeff i (PowerSeries.mk fun i => coeff (i * p + s') jtSeries / coeff s' jtSeries :
      LambdaField⟦X⟧) = coeff (i * p + s') jtSeries / coeff s' jtSeries := fun i => coeff_mk _ _
  have hH2 : ∀ i, coeff i (PowerSeries.mk fun i => coeff (i * p + s'') jtSeries / coeff s'' jtSeries :
      LambdaField⟦X⟧) = coeff (i * p + s'') jtSeries / coeff s'' jtSeries := fun i => coeff_mk _ _
  refine ⟨s', t', s'', t'', PowerSeries.mk fun i => coeff (i * p + s') jtSeries / coeff s' jtSeries,
    PowerSeries.mk fun i => coeff (i * p + s'') jtSeries / coeff s'' jtSeries, hph, hph', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact coeff_jtSeries_ne_zero _
  · rw [e2]; exact coeff_jtSeries_ne_zero _
  · intro i; rw [hH1, e1]
  · intro i; rw [hH2, e2]
  · exact exists_paddedInverse_ratio p s' hp (hs _ _ hph) _ _ hH1
  · exact exists_paddedInverse_ratio p s'' hp (hs' _ _ hph') _ _ hH2

variable {ω : MarkedInner} {p r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

/-- **The strip identities of the trial of any layout over a row strip, from the coframe input.** -/
theorem trial_strips_of_coframe {N : ℕ} {Rrow : Diagram} (hω : ω.IsLegal) (hper : ω.period = p)
    (hf : 2 ≤ p) (hlay : TrialLayout r M a D) (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N)
    (hMN : M ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (h : CoframeOf ω Rrow (trialOuter r M a D) p) :
    ∃ l l' : LambdaField⟦X⟧, coeff 0 l = 1 ∧ coeff 0 l' = 1 ∧
      (∀ k, k < M * p →
        coeff k (diagU (ω.compose (trialOuter r M a D))) =
          coeff k (diagU (ω.compose Rrow) * gridExpand p l)) ∧
      (∀ k, k < M * p →
        coeff k (unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
            (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) =
          coeff k (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
            (antiT (bdL (ω.compose Rrow))) jtSeries * gridExpand p l')) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', ⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := h
  exact ⟨_, _, (unitU_flags _ hLc).1, (unitU_flags _ hLc').1,
    trial_strip_of_coarse hω hper hf hph hlay hRrow' hspR hMN hRrow hσ hHc hLc,
    trial_strip_turned_of_coarse hω hper hf hph' hlay hRrow' hspR hMN hRrow hσ' hHc' hLc'⟩

/-- **The general theorem reproduces `W4Coframe`** at the second witness (`rowInnerFour` has `W` nonempty,
so its phases are positive). -/
theorem w4_coframe_general : W4Coframe :=
  coframeOf_rowStrip (ω := rowInnerFour) (R := skewOf [5] []) (A := w4Outer) (p := 3) w4_legal
    (by norm_num) w4_rowOuter.1 rfl rfl
    (fun k hk1 hk => w4_rowB_words.2.1 k hk1 (by rw [w4_rowB_words.1] at hk; exact hk))
    (fun k hk1 hk => w4_rowB_words.2.2.2 k hk1 (by rw [w4_rowB_words.2.2.1] at hk; exact hk))
    (by decide)

end SkewRestorationClock.Probes
