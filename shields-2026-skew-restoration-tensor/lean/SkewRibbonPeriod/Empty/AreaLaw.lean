-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/AreaLaw.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/AreaLaw.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/AreaLaw.lean (dependency closure of the cell admission)
import SkewGluing.GaugeExampleFacts
import Mathlib.Data.Finset.Card

/-!
# Area of an empty composition over a ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, the flag and area laws opening "The whole seam comparison at empty overlap"): for an
empty mark on a connected inner `E` of span `d` and a ribbon outer `T` of `m` cells, the copies
`E + L(c)`, `c ∈ T`, are pairwise disjoint, so `|T ∘_∅ E| = m |E|`.

A ribbon has exactly one cell on each diagonal, and the copies of `E` at cells of different
diagonals occupy disjoint windows of `d` consecutive contents.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- A ribbon has at most one cell on each diagonal. -/
theorem IsRibbon.content_injOn {R : Diagram} (hR : GaugeExample.IsRibbon R) {a b : ℤ × ℤ}
    (ha : a ∈ R) (hb : b ∈ R) (h : content a = content b) : a = b := by
  obtain ⟨⟨hskew, -⟩, hno⟩ := hR
  have key : ∀ a b : ℤ × ℤ, a ∈ R → b ∈ R → content a = content b → a.1 ≤ b.1 → a = b := by
    intro a b ha hb h hle
    by_contra hne
    have hlt1 : a.1 < b.1 := by
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact h1
      · exfalso; apply hne; ext
        · exact h1
        · simp only [content] at h; omega
    have hlt2 : a.2 < b.2 := by simp only [content] at h; omega
    have hmem : ∀ i ∈ Finset.Icc a.1 b.1, ∀ j ∈ Finset.Icc a.2 b.2, (i, j) ∈ R :=
      hskew a ha b hb hle hlt2.le
    apply hno a ha
    refine ⟨?_, ?_, ?_⟩
    · have := hmem a.1 (by simp [hle]) (a.2 + 1) (by simp; omega)
      have e : a + (0, 1) = (a.1, a.2 + 1) := by ext <;> simp
      rw [e]; exact this
    · have := hmem (a.1 + 1) (by simp; omega) a.2 (by simp [hlt2.le])
      have e : a + (1, 0) = (a.1 + 1, a.2) := by ext <;> simp
      rw [e]; exact this
    · have := hmem (a.1 + 1) (by simp; omega) (a.2 + 1) (by simp; omega)
      have e : a + (1, 1) = (a.1 + 1, a.2 + 1) := by ext <;> simp
      rw [e]; exact this
  rcases le_total a.1 b.1 with h1 | h1
  · exact key a b ha hb h h1
  · exact (key b a hb ha h.symm h1).symm

/-- The copies of an empty-mark inner over a ribbon outer are pairwise disjoint, so the composite
has `|T| |E|` cells. -/
theorem card_compose_empty_ribbon {ω : MarkedInner} (hE : IsConnectedSkew ω.E)
    (hω : ω.IsEmptyMark) {T : Diagram} (hT : GaugeExample.IsRibbon T) :
    (ω.compose T).card = T.card * ω.E.card := by
  have hTne : T.Nonempty := hT.1.2.1
  have hcase : ω.case = .a := hω.2.2
  have hwf : ω.IsWellFormed := ⟨hE, Or.inl hω⟩
  have hcont := hwf.contents_eq
  have hspan := hwf.span_eq
  have hw : ω.width = 0 := by simp [width, hω.1, span, contents]
  have hEne : ω.E.Nonempty := hE.2.1
  have hspan_pos : 0 < span ω.E := by
    unfold span
    exact Finset.card_pos.mpr (hEne.image _)
  have hp : 0 < ω.period := by omega
  have hcomp : ω.compose T = T.biUnion (fun d => translate (ω.origin T d) ω.E) := by
    unfold MarkedInner.compose
    rw [if_neg hTne.ne_empty]
    have : T.filter (ω.SameRibbon T) = ∅ := by
      apply Finset.filter_false_of_mem
      intro d _ h
      have := h.2
      simp only [hcase] at this
    rw [this]; simp
  have hdisj : (T : Set (ℤ × ℤ)).PairwiseDisjoint (fun d => translate (ω.origin T d) ω.E) := by
    intro d hd d' hd' hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hmem : ∀ c ∈ T, ∀ y ∈ translate (ω.origin T c) ω.E,
        minContent ω.E + content c * ω.period ≤ content y ∧
          content y ≤ minContent ω.E + ω.period - 1 + content c * ω.period := by
      intro c _ y hy
      rw [mem_translate] at hy
      have h1 : content (y - ω.origin T c) ∈ contents ω.E := content_mem_contents hy
      rw [hcont, Finset.mem_Icc, content_sub, content_origin] at h1
      omega
    obtain ⟨a1, a2⟩ := hmem d hd x hx
    obtain ⟨b1, b2⟩ := hmem d' hd' x hx'
    have hc : content d = content d' := by
      by_contra hcne
      rcases lt_or_gt_of_ne hcne with hlt | hgt
      · have : (content d + 1) * (ω.period : ℤ) ≤ content d' * ω.period :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
      · have : (content d' + 1) * (ω.period : ℤ) ≤ content d * ω.period :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
    exact hne (IsRibbon.content_injOn hT hd hd' hc)
  rw [hcomp, Finset.card_biUnion hdisj]
  have hc : ∀ d ∈ T, (translate (ω.origin T d) ω.E).card = ω.E.card := by
    intro d _
    rw [translate, Finset.card_image_of_injective _ (add_left_injective _)]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]

end SkewRibbonPeriod
