-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/Defs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/Defs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.AreaLaw
import SkewRibbonPeriod.Empty.SeamArithmetic
import SkewGluing.MainTheorems
import SkewGluing.MarkLocality
import SkewGluing.RowInner
import SkewGluing.NecessityReduction.Statements

/-!
# The original comparison at empty marks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`) and section "Empty overlaps and zero span remainder" (`app:empty`,
`lem:empty-seams`).

An original comparison is a pair of connected diagrams `F, H` with the same skew Schur function and
source-minimal charts `χ` of `F` (outer `D`, the source ribbon, period `p`) and `χ'` of `H` (outer
`C`, period `q`).  `lem:empty-seams` itself is `empty_seams` (`Empty/SeamsLemma`), stated over a
`Comparison`, which carries the joint classification package that the ribbon conclusion uses.
`empty_seams_integer_clause` proves the integer parameters once both outers are ribbons.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The original comparison: equal skew Schur functions, source-minimal charts, and the source
outer a ribbon. -/
structure OriginalComparison where
  F : Diagram
  H : Diagram
  χ : Chart
  χ' : Chart
  schur_eq : cellSchur F = cellSchur H
  src : χ.IsSourceMinimal F
  src' : χ'.IsSourceMinimal H
  source_ribbon : GaugeExample.IsRibbon χ.D

/-- A ribbon has as many cells as diagonals. -/
theorem IsRibbon.card_eq_span {R : Diagram} (hR : GaugeExample.IsRibbon R) :
    R.card = span R := by
  unfold span contents
  exact (Finset.card_image_of_injOn (fun a ha b hb h => IsRibbon.content_injOn hR ha hb h)).symm

theorem translate_card' (t : ℤ × ℤ) (D : Diagram) : (SkewGluing.translate t D).card = D.card := by
  unfold SkewGluing.translate
  exact Finset.card_image_of_injective _ (add_left_injective _)

/-- The cell count and span of the parent of a proper legal empty-mark chart over a ribbon. -/
theorem chart_parent_facts {χ : Chart} (hpl : χ.IsProperLegal) (hemp : χ.ω.IsEmptyMark)
    (hR : GaugeExample.IsRibbon χ.D) :
    (χ.parent.card = χ.D.card * χ.ω.E.card) ∧
      (span χ.parent : ℤ) = (span χ.D : ℤ) * χ.period := by
  obtain ⟨hD, -, -, hleg⟩ := hpl
  refine ⟨card_compose_empty_ribbon hleg.1.1 hemp hR, ?_⟩
  have := span_compose hD hleg
  have hw : χ.ω.width = 0 := by simp [MarkedInner.width, hemp.1, span, contents]
  simpa [Chart.parent, Chart.period, hw] using this

/-- **`lem:empty-seams`, integer clause**, once both outers are ribbons. -/
theorem empty_seams_integer_clause (K : OriginalComparison) {A B g : ℕ}
    (h1 : K.χ.ω.IsEmptyMark) (h2 : K.χ'.ω.IsEmptyMark)
    (hp : K.χ.period = ((A * g : ℕ) : ℤ)) (hq : K.χ'.period = ((B * g : ℕ) : ℤ))
    (hAB : Nat.Coprime A B) (hg : 0 < g) (hC : GaugeExample.IsRibbon K.χ'.D) :
    ∃ μ ℓ : ℕ, 1 ≤ μ ∧ 1 ≤ ℓ ∧ K.χ.D.card = μ * B ∧ K.χ'.D.card = μ * A ∧
      K.χ.ω.E.card = A * ℓ ∧ K.χ'.ω.E.card = B * ℓ ∧ K.F.card = μ * A * B * ℓ := by
  obtain ⟨hpl, ⟨t, ht⟩, -⟩ := K.src
  obtain ⟨hpl', ⟨t', ht'⟩, -⟩ := K.src'
  obtain ⟨hcardF, hspanF⟩ := chart_parent_facts hpl h1 K.source_ribbon
  obtain ⟨hcardH, hspanH⟩ := chart_parent_facts hpl' h2 hC
  have hFc : IsConnectedSkew K.F := by
    rw [ht]; exact isConnectedSkew_translate _ (hpl.2.2.2.isConnectedSkew_compose hpl.1)
  have hHc : IsConnectedSkew K.H := by
    rw [ht']; exact isConnectedSkew_translate _ (hpl'.2.2.2.isConnectedSkew_compose hpl'.1)
  have hspanEq : span K.F = span K.H := span_eq_of_cellSchur_eq hFc hHc K.schur_eq
  have hcardEq : K.F.card = K.H.card := card_eq_of_cellSchur_eq hHc hFc.1 K.schur_eq
  have hFcard : K.F.card = K.χ.D.card * K.χ.ω.E.card := by
    rw [ht, translate_card', hcardF]
  have hHcard : K.H.card = K.χ'.D.card * K.χ'.ω.E.card := by
    rw [ht', translate_card', hcardH]
  rw [ht, span_translate] at hspanEq
  rw [ht', span_translate] at hspanEq
  have hMD : K.χ.D.card = span K.χ.D := IsRibbon.card_eq_span K.source_ribbon
  have hJC : K.χ'.D.card = span K.χ'.D := IsRibbon.card_eq_span hC
  have e1 : (span K.χ.parent : ℤ) = (span K.χ.D : ℤ) * ((A * g : ℕ) : ℤ) := by rw [hspanF, hp]
  have e2 : (span K.χ'.parent : ℤ) = (span K.χ'.D : ℤ) * ((B * g : ℕ) : ℤ) := by
    rw [hspanH, hq]
  have e3 : (span K.χ.parent : ℤ) = span K.χ'.parent := by exact_mod_cast hspanEq
  have hN : A * g * K.χ.D.card = B * g * K.χ'.D.card := by
    rw [hMD, hJC]
    have : ((span K.χ.D * (A * g) : ℕ) : ℤ) = ((span K.χ'.D * (B * g) : ℕ) : ℤ) := by
      push_cast at e1 e2 ⊢
      rw [← e1, ← e2, e3]
    have := Nat.cast_injective this
    linarith
  have hMpos : 0 < K.χ.D.card := by have := hpl.2.1; omega
  have hnpos : 0 < K.F.card := by
    rw [hFcard]
    exact Nat.mul_pos hMpos (by have := hpl.2.2.1; omega)
  obtain ⟨μ, ℓ, h1', h2', h3, h4, -, h6, h7, h8⟩ :=
    empty_seams_integers hAB hg hMpos hnpos hN hFcard (by rw [hcardEq, hHcard])
  exact ⟨μ, ℓ, h1', h2', h3, h4, h6, h7, h8⟩

end SkewRibbonPeriod
