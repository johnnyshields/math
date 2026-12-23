/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ChartLargeHeights.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.LargeHeightsHead
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Windows.BordersWinSettingLH
import SkewRestorationClock.Strip.WordsLargeSource
import SkewRestorationClock.Windows.Statement

/-!
# `LargeHeights` of the source of a proper legal chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, tex l. 235-236): the large factors of the source start on the grid and have span
`l p + w`.

`largeHeights_of_legal`: for a legal mark `ω` of period `p ≥ 2` and a connected outer `A`, the
composite `ω ∘ A` has `LargeHeights` (`largeHeights_compose`, with the phases of a legal mark from
`MarkedInner.IsLegal.exists_hasPhases`).  `chart_largeHeights`: the same for a profile whose cells
are a translate of the parent of a proper legal chart of pitch `p`, with the span of the profile.

The builders that took `LargeHeights` as an input now take only the chart:

* `hsw_of_chart`: every positive component of span at least `p` of a mate with the proper
  determinant of the source has span `≡ w (mod p)` (`hsw_of_largeHeights`);
* `setting_of_component_of_chart`: a `Windows.Setting` for a mate component of span at least `p`
  (`setting_of_component_of_largeHeights`);
* `largeOnGrid_of_chart`: `LargeOnGrid` of the mate (`largeOnGrid_of_largeHeights_source`);
* `windows_of_chart`: `WindowsAgree` for the occurrences of a `Setting` whose source is the chart
  (`windows_of_chart_source`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Probes
  SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **`LargeHeights` of every composite of a legal mark over a connected outer.** -/
theorem largeHeights_of_legal {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A) :
    LargeHeights (ω.compose A) p ω.width (span (ω.compose A)) := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact largeHeights_compose hω hp hf hph hA

/-- **`LargeHeights` of a profile whose cells are a translate of the parent of a proper legal
chart.** -/
theorem chart_largeHeights {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) {n : ℕ}
    {P : Profile n} {v : ℤ × ℤ} (hF : P.cells = translate v χ.parent) :
    LargeHeights (χ.ω.compose χ.D) p χ.ω.width (Prof.span P) := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨-, -, -, hf, -⟩ := hχ.span_data hch
  obtain ⟨hχ', hper⟩ := hχ
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have h := largeHeights_of_legal hχ'.2.2.2 hωp hf hχ'.1
  have hsp : span (χ.ω.compose χ.D) = Prof.span P := by
    have e : span χ.parent = span P.cells := by rw [hF, SkewGluing.span_translate]
    have e2 : span P.cells = Prof.span P := by
      unfold Prof.span; exact (Prof.span_cells (P := P))
    exact e.trans e2
  rwa [hsp] at h

/-- The parent of the chart is the translate by `-v` of the cells of a profile of a translate. -/
theorem chart_cells_symm {χ : Chart} {n : ℕ} {P : Profile n} {v : ℤ × ℤ}
    (hF : P.cells = translate v χ.parent) : ∃ u, χ.ω.compose χ.D = translate u P.cells :=
  ⟨-v, Windows.eq_translate_symm hF⟩

/-- **`hsw` for a mate of a chart source.** -/
theorem hsw_of_chart {χ : Chart} {p w : ℕ} (hχ : IsProperLegalOfPitch χ p) {n₁ n₂ : ℕ}
    {P₁ : Profile n₁} {P₂ : Profile n₂} {v : ℤ × ℤ} (hF : P₁.cells = translate v χ.parent)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hb : p ≤ B - A)
    (hwid : χ.ω.width = w) :
    (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w := by
  subst hwid
  exact hsw_of_largeHeights (chart_cells_symm hF) (chart_largeHeights hχ hF) hP h0 hb

/-- **A `Setting` for a large positive component of a mate of a chart source.** -/
theorem setting_of_component_of_chart {χ : Chart} {p w : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) :
    ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧
      ∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B - A)) →
        bd toep (window (profRows P₂) A' (A' + (B - A) + 1))
          (window (profCols P₂) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨-, -, -, hf, -⟩ := hχ.span_data hch
  obtain ⟨hχ', hper⟩ := hχ
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  subst hwid
  exact setting_of_component_of_largeHeights hχ'.2.2.2 hωp rfl hf hχ'.1 rfl
    (chart_cells_symm hF) (chart_largeHeights ⟨hχ', hper⟩ hF) hM hP h0 hlarge

/-- **`LargeOnGrid` of a mate of a chart source.** -/
theorem largeOnGrid_of_chart {χ : Chart} {p w : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) :
    LargeOnGrid P₂ p w := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨-, -, -, hf, -⟩ := hχ.span_data hch
  obtain ⟨hχ', hper⟩ := hχ
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  subst hwid
  exact largeOnGrid_of_largeHeights_source hχ'.2.2.2 hωp rfl hf hχ'.1 rfl
    (chart_cells_symm hF) (chart_largeHeights ⟨hχ', hper⟩ hF) hM hP

/-- **`WindowsAgree` for the occurrences of a `Setting` whose source is the chart.** -/
theorem windows_of_chart {r p w s M t : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (S : Windows.Setting p w s f P₁ P₂) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hps : p ≤ s) (hN : SkewGluing.span P₁.cells = M * p + w)
    (ht : 1 ≤ t) (hs : s = t * p + χ.ω.width) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells := by
  obtain ⟨u, hu⟩ := hch
  have hLH : LargeHeights (χ.ω.compose χ.D) p χ.ω.width (Prof.span P₁) :=
    chart_largeHeights (χ := χ) ⟨hχ, hper⟩ hu
  exact windows_of_chart_source S hχ ⟨u, hu⟩ hper hwid hp hM hw hps hN hLH ht hs

end SkewRestorationClock.Domino
