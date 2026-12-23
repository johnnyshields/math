/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/ParentCutsRows.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Probes.LargeHeightsHead

/-!
# `lem:windows` for a proper legal chart source with no height hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`).

* `profile_index_eq`: two profiles with the same skew Schur function have the same index, since
  `numRows P.cells = n + 1` and the Schur function fixes the number of rows.  A `Setting` over
  `Profile n₁` and `Profile n₂` therefore has `n₁ = n₂`, and `1 ≤ n₁` (`setting_one_le_index`): no
  row-count hypothesis is needed.
* `parentCuts_of_chart_rows`, `windows_of_chart_source_rows`: `parentCuts_of_chart` and
  `windows_of_chart_source` for profiles of arbitrary indices, and without the hypothesis
  `LargeHeights`, which holds for every composite (`largeHeights_compose`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon

/-- **Equal skew Schur functions force equal profile indices.** -/
theorem profile_index_eq {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂)
    (h : P₁.schur = P₂.schur) : n₁ = n₂ := by
  have := numRows_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  have e1 := numRows_translate_cells P₁ 0
  have e2 := numRows_translate_cells P₂ 0
  rw [translate_zero] at e1 e2
  omega

/-- **A `Setting` has a source profile with at least two rows**: the first occurrence has a
column in `profCols P₁`, which has `n₁` elements. -/
theorem setting_one_le_index {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (S : Setting p w s f P₁ P₂) : 1 ≤ n₁ := by
  by_contra h
  have h0 : n₁ = 0 := by omega
  have hm := (S.O₁.flags.a_mem (i := 0) S.O₁.r_pos).1
  have hc : (profCols P₁).card = n₁ := profCols_card P₁
  have hz : profCols P₁ = ∅ := Finset.card_eq_zero.1 (by omega)
  rw [hz] at hm
  exact absurd hm (Finset.notMem_empty _)

theorem parentCuts_of_chart_rows {n₁ n₂ p w s M : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hps : p ≤ s)
    (hN : SkewGluing.span P₁.cells = M * p + w) : S.ParentCuts := by
  obtain rfl := profile_index_eq P₁ P₂ S.hM
  obtain ⟨r, rfl⟩ : ∃ r, n₁ = r + 1 := ⟨n₁ - 1, by have := setting_one_le_index S; omega⟩
  exact parentCuts_of_chart S hχ hch hper hwid hp hM hw hps hN

/-- **The windows of every mate of a proper legal chart source**, with no hypothesis on the heights
of the composite: `LargeHeights` is `largeHeights_compose`. -/
theorem windows_of_chart_source_rows {n₁ n₂ p w s M t : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hps : p ≤ s)
    (hN : SkewGluing.span P₁.cells = M * p + w) (ht : 1 ≤ t) (hs : s = t * p + χ.ω.width) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells := by
  obtain rfl := profile_index_eq P₁ P₂ S.hM
  obtain ⟨r, rfl⟩ : ∃ r, n₁ = r + 1 := ⟨n₁ - 1, by have := setting_one_le_index S; omega⟩
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hDM, -, -, -, -⟩ := chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp hM hw hN
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hχ.2.2.2
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hχ.2.2.2 hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hLH := largeHeights_compose hχ.2.2.2 hωp hp hph hχ.1
  have hsp := span_compose_nat hχ.2.2.2 hωp hχ.1
  have hspan : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have hsp' : span (χ.ω.compose χ.D) = M * p + χ.ω.width := by rw [hsp, hDM]
  rw [hsp'] at hLH
  exact windows_of_chart_source S hχ hch hper hwid hp hM hw hps hN
    (by rw [hspan, ← hwid]; exact hLH) ht hs

end SkewRestorationClock.Probes
