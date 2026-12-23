/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinIsChartOf.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinChartCells

/-!
# `StripEnds` from the charts of the source and of its occurrences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "At span `lp + w` with `l ≥ 2` the source has a proper chart on that component",
and for `l = 1` the component is a cell, `ω ∘ cell1` (`Strip.cell1`, of span `1`).

`Setting.stripEnds_of_isChartOf`: let `χ₀` be a chart of the source `F`
(`Chart.IsChartOf χ₀ F`, `cellProfile F = ⟨n₁, P₁⟩`) and, for every occurrence `k`, a chart `χ_k` of
the diagram of its component (`Chart.IsChartOf χ_k (compProfile ..).cells`); all with the mark `ω`.
The outers have spans `1 ≤ m ≤ N`.  With the named inputs of the strip formulas (the phases, `σ ≠ 0`,
the coarse `Lc` and `l'`), `StripEnds (ω.compose R)` follows.  A cell component is the chart whose
outer is `Strip.cell1`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip SkewRestorationClock.Words
  PowerSeries

/-- The coarse data of the strip formulas for an outer `A` of span `m`. -/
def CoarseData (Hc Hc' : LambdaField⟦X⟧) (A : Diagram) (m : ℕ) : Prop :=
  (∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField,
    IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) ∧
  ∃ l' : LambdaField⟦X⟧, coeff 0 l' = 1 ∧
    (∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0) ∧
    (∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`StripEnds` from `Chart.IsChartOf` for the source and for its occurrence components.** -/
theorem stripEnds_of_isChartOf {ω : MarkedInner} {R F : Diagram} {N s₀ t₀ s₁ t₁ : ℕ}
    {Hc Hc' : LambdaField⟦X⟧} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hph : ω.HasPhases s₀ t₀) (hph' : ω.rotate.HasPhases s₁ t₁)
    (hσ : coeff s₀ (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s₀) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s₀ (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hσ' : coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s₁)
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s₁ (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    (hF : IsConnectedSkew F) (hFP : cellProfile F = ⟨n₁, P₁⟩)
    (χ₀ : Chart) (hχ₀ : χ₀.ω = ω) (hch₀ : χ₀.IsChartOf F) (hD₀ : IsConnectedSkew χ₀.D)
    (hm₀ : 1 ≤ span χ₀.D ∧ span χ₀.D ≤ N) (hc₀ : CoarseData Hc Hc' χ₀.D (span χ₀.D))
    (χ : ∀ k, k < S.O₁.r → Chart) (hχ : ∀ k hk, (χ k hk).ω = ω)
    (hch : ∀ k hk, (χ k hk).IsChartOf (compProfile (S.O₁.flags.comp k hk)).cells)
    (hD : ∀ k hk, IsConnectedSkew (χ k hk).D)
    (hm : ∀ k hk, 1 ≤ span (χ k hk).D ∧ span (χ k hk).D ≤ N)
    (hc : ∀ k hk, CoarseData Hc Hc' (χ k hk).D (span (χ k hk).D)) :
    S.StripEnds (ω.compose R) := by
  refine S.stripEnds_of_chart_idents hω hp hf hR hspR hRrow hph hph' hσ hHc hσ' hHc' ?_ ?_
  · obtain ⟨t, ht⟩ := hch₀
    have ht' : ∃ t, F = translate t (ω.compose χ₀.D) := ⟨t, by rw [← hχ₀]; exact ht⟩
    exact ChartOf.of_chart hω hD₀ hF hFP rfl hm₀.1 hm₀.2 ht' hc₀.1 hc₀.2
  · intro k hk
    obtain ⟨t, ht⟩ := hch k hk
    have ht' : (compProfile (S.O₁.flags.comp k hk)).cells = translate t
        (ω.compose (χ k hk).D) := by rw [← hχ k hk]; exact ht
    exact ChartOf.of_cells hω (hD k hk) rfl (hm k hk).1 (hm k hk).2 ht' (hc k hk).1 (hc k hk).2

end Setting

end SkewRestorationClock.Windows
