/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Products

/-!
# Minimal and irreducible factorizations

A diagram admits only trivial factorizations exactly when it has no proper chart
(`sec:intro`); a diagram with a proper chart has a minimal factorization; and every connected
diagram has an irreducible factorization.
-/

namespace SkewExistenceAyb.Classification

open SkewGluing

theorem span_le_card (D : Diagram) : span D ≤ D.card := Finset.card_image_le

/-- A legal mark on a single cell has empty overlap. -/
theorem W_eq_empty_of_card_eq_one {ω : MarkedInner} (hω : ω.IsLegal) (h : ω.E.card = 1) :
    ω.W = ∅ := by
  rcases hω.1.2 with h' | h'
  · exact h'.1
  · have hspan := hω.1.span_eq
    have hn : 0 ≤ (ω.width : ℤ) ∧ (ω.width : ℤ) < ω.period := hω.2.2.1
    have hw : 1 ≤ ω.width := by
      have hW : (contents ω.W).Nonempty := h'.1.image _
      exact Finset.card_pos.mpr hW
    have := span_le_card ω.E
    omega

/-- A chart with a legal mark and a connected or empty outer is nontrivial exactly when it is
proper. -/
theorem isProperLegal_iff_not_trivial {χ : Chart} (hD : χ.D = ∅ ∨ IsConnectedSkew χ.D)
    (hω : χ.ω.IsLegal) : χ.IsProperLegal ↔ ¬ IsTrivialFactorization χ := by
  unfold IsTrivialFactorization Chart.IsProperLegal
  constructor
  · rintro ⟨-, hc, hcE, -⟩ (h | ⟨h, -⟩ | h)
    · omega
    · omega
    · rw [h] at hc; simp at hc
  · intro h
    push Not at h
    obtain ⟨h1, h2, h3⟩ := h
    have hDc : IsConnectedSkew χ.D := hD.resolve_left h3.ne_empty
    have hD0 : 0 < χ.D.card := Finset.card_pos.mpr hDc.2.1
    have hE0 : 0 < χ.ω.E.card := Finset.card_pos.mpr hω.1.1.2.1
    refine ⟨hDc, by omega, ?_, hω⟩
    by_contra hE
    have hE1 : χ.ω.E.card = 1 := by omega
    exact (h2 hE1).ne_empty (W_eq_empty_of_card_eq_one hω hE1)

/-- Admitting only trivial factorizations is having no proper chart. -/
theorem admitsOnlyTrivial_iff (F : Diagram) : AdmitsOnlyTrivial F ↔ ¬ HasProperChart F := by
  constructor
  · rintro h ⟨χ, hχ, hch⟩
    exact (isProperLegal_iff_not_trivial (Or.inr hχ.1) hχ.2.2.2).mp hχ
      (h χ (Or.inr hχ.1) hχ.2.2.2 hch)
  · intro h χ hD hω hch
    by_contra hn
    exact h ⟨χ, (isProperLegal_iff_not_trivial hD hω).mpr hn, hch⟩

/-- A diagram with a proper chart has a minimal factorization. -/
theorem exists_isSourceMinimal {F : Diagram} (h : HasProperChart F) :
    ∃ χ : Chart, IsSourceMinimal χ F := by
  let S : Set (ℕ ×ₗ ℕ) := {s | ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ chartScore χ = s}
  have hS : S.Nonempty := by
    obtain ⟨χ, hχ, hch⟩ := h
    exact ⟨_, χ, hχ, hch, rfl⟩
  obtain ⟨χ, hχ, hch, hs⟩ := wellFounded_lt.min_mem S hS
  refine ⟨χ, hχ, hch, fun χ' hχ' hch' => ?_⟩
  rw [hs]
  exact le_of_not_gt (wellFounded_lt.not_lt_min S ⟨χ', hχ', hch', rfl⟩)

/-- The outer of a proper chart has smaller span than the parent. -/
theorem span_outer_lt {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) :
    span χ.D < span F := by
  obtain ⟨hD, hc, hcE, hω⟩ := hχ
  obtain ⟨t, rfl⟩ := hch
  have hspan : (span χ.parent : ℤ) = span χ.D * χ.ω.period + χ.ω.width :=
    MarkedInner.span_compose hD hω
  have hE := hω.1.span_eq
  have hn : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hc
  have hN : 2 ≤ span χ.ω.E := two_le_span_of_two_le_card hω.1.1 hcE
  have hq : 2 ≤ χ.ω.period := by omega
  have : (span χ.D : ℤ) * 2 ≤ span χ.D * χ.ω.period :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  rw [span_translate]
  omega

theorem isChartOf_congr {χ : Chart} {F G : Diagram} (h : IsTranslate F G) :
    χ.IsChartOf F ↔ χ.IsChartOf G := by
  constructor
  · intro hF
    exact IsTranslate.trans (F := χ.parent) hF h
  · intro hG
    exact IsTranslate.trans (F := χ.parent) hG h.symm

/-- A minimal factorization stays minimal after translating the outer and the diagram. -/
theorem isSourceMinimal_outer {χ : Chart} {F D : Diagram} (h : IsSourceMinimal χ F)
    (hD : IsTranslate χ.D D) :
    IsSourceMinimal ⟨D, χ.ω⟩ (χ.ω.compose D) := by
  obtain ⟨⟨hDc, hc, hcE, hω⟩, hch, hmin⟩ := h
  have hcomp : IsTranslate (χ.ω.compose χ.D) (χ.ω.compose D) := hD.compose hDc.2.1 χ.ω
  have hF : IsTranslate F (χ.ω.compose D) :=
    (IsTranslate.symm (F := χ.parent) hch).trans hcomp
  have hcard : D.card = χ.D.card := by
    obtain ⟨t, rfl⟩ := hD
    exact Finset.card_image_of_injective _ (add_left_injective t)
  refine ⟨⟨hD.isConnectedSkew hDc, show 2 ≤ D.card by omega, hcE, hω⟩,
    IsTranslate.refl _, fun χ' hχ' hch' => ?_⟩
  exact hmin χ' hχ' ((isChartOf_congr hF).mpr hch')

theorem IsIrreducibleFactorization.isLegal {E₁ : Diagram} {l : List MarkedInner}
    (h : IsIrreducibleFactorization E₁ l) : (⟨E₁, l⟩ : Presentation).IsLegal := by
  induction h with
  | first hc _ => exact ⟨hc, by simp⟩
  | step l ω _ hm ih =>
    refine ⟨ih.1, fun ω' hω' => ?_⟩
    rcases List.mem_append.mp hω' with h' | h'
    · exact ih.2 ω' h'
    · rw [List.mem_singleton.mp h']
      exact hm.1.2.2.2

/-- **Existence of irreducible factorizations**: every connected diagram has one. -/
theorem exists_irreducibleFactorization {F : Diagram} (hF : IsConnectedSkew F) :
    ∃ P : Presentation, IsIrreducibleFactorization P.first P.marks ∧ P.Presents F := by
  induction hN : span F using Nat.strong_induction_on generalizing F with
  | _ N ih =>
    by_cases hr : HasProperChart F
    · obtain ⟨χ, hχ⟩ := exists_isSourceMinimal hr
      obtain ⟨P, hP, hPD⟩ := ih (span χ.D) (hN ▸ span_outer_lt hχ.1 hχ.2.1) hχ.1.1 rfl
      have hstep := isSourceMinimal_outer hχ (D := P.diagram) (IsTranslate.symm hPD)
      refine ⟨⟨P.first, P.marks ++ [χ.ω]⟩, .step _ _ hP hstep, ?_⟩
      have hcomp : IsTranslate (χ.ω.compose P.diagram) (χ.ω.compose χ.D) :=
        IsTranslate.compose hPD
          (isConnectedSkew_product hP.isLegal.1 hP.isLegal.2).2.1 χ.ω
      change IsTranslate (product P.first (P.marks ++ [χ.ω])) F
      rw [product_append_singleton]
      exact IsTranslate.trans (H := F) hcomp hχ.2.1
    · exact ⟨⟨F, []⟩, .first hF hr, IsTranslate.refl F⟩

end SkewExistenceAyb.Classification
