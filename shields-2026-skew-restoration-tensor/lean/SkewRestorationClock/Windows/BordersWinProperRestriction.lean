/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinProperRestriction.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinCompComposite
import SkewRestorationClock.Statements.Setting

/-!
# Properness of the restriction of a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the cell components of a composite are composites of the same marked inner over a
restriction of the outer.

A chart `⟨D, ω⟩` is proper legal when `D` is connected skew, `2 ≤ |D|`, `2 ≤ |ω.E|` and `ω` is
legal.  For the restriction `D` of the outer `A` of a proper legal chart `⟨A, ω⟩` to a stretch of
span `l`, the first, third and fourth hold from the excursion data, and `2 ≤ |D|` holds exactly
when `2 ≤ l`: a connected skew diagram of span one is a single cell
(`not_properLegal_of_span_one`), the cell component `ω ∘ D = ω.E` itself.

* `properLegal_restriction`: `⟨D, ω⟩` is proper legal when `2 ≤ l`.
* `exists_proper_composite_comp`, `Setting.exists_proper_composite_source`: a component of span
  `l p + width`, `2 ≤ l`, is a translate of the parent of a proper legal chart of pitch `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ} {ω : MarkedInner} {p : ℕ}

/-- A connected skew diagram has at least as many cells as diagonals. -/
theorem span_le_card' (D : Diagram) : span D ≤ D.card := Finset.card_image_le

/-- **The restriction of the outer of a proper legal chart is proper legal at span at least two.** -/
theorem properLegal_restriction {A D : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hD : IsConnectedSkew D) {l : ℕ} (hsD : span D = l) (hl : 2 ≤ l) :
    (Chart.mk D ω).IsProperLegal :=
  ⟨hD, by show 2 ≤ D.card; have := span_le_card' D; omega, hχ.2.2.1, hχ.2.2.2⟩

/-- **The restriction to a stretch of span one is a single cell, hence not a proper chart.** -/
theorem not_properLegal_of_span_one {D : Diagram} (hD : IsConnectedSkew D) (hsD : span D = 1)
    (ω : MarkedInner) : ¬ (Chart.mk D ω).IsProperLegal := by
  intro h
  have := card_le_one_of_span_le_one hD hsD.le
  have h2 := h.2.1
  simp only at h2
  omega

/-- **A positive component of span `l p + width`, `2 ≤ l`, of a composite profile is the parent of
a proper legal chart of the same pitch, up to translation.** -/
theorem exists_proper_composite_comp (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {a l d b : ℕ} (hA : IsConnectedSkew A)
    (hχ : (Chart.mk A ω).IsProperLegal) (hcells : P.cells = translate v (ω.compose A))
    (ha1 : 1 ≤ a) (hl : 2 ≤ l) (hal : a + l < span A)
    (h : IsPosComp (profRows P, profCols P) d b) (hd : d = a * p)
    (hb : b = (a + l) * p + ω.width) :
    ∃ D : Diagram, ∃ u, IsProperLegalOfPitch (Chart.mk D ω) p ∧
      (compProfile h).cells = translate u (Chart.mk D ω).parent := by
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_comp P hω hp hf hA hcells ha1 (by omega) hal h hd hb
  refine ⟨D, u, ⟨properLegal_restriction hχ hD hsD hl, ?_⟩, hu⟩
  simpa [Chart.period] using hp

namespace Setting

variable {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The source occurrences of span `l p + width`, `2 ≤ l`, of a composite source.** -/
theorem exists_proper_composite_source (S : Setting p w s f P₁ P₂) {k : ℕ} (hk : k < S.O₁.r)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {a l : ℕ}
    (hA : IsConnectedSkew A) (hχ : (Chart.mk A ω).IsProperLegal)
    (hcells : P₁.cells = translate v (ω.compose A)) (ha1 : 1 ≤ a) (hl : 2 ≤ l)
    (hal : a + l < span A) (hs : s = l * p + ω.width) (ha : S.O₁.a (k + 1) = a * p) :
    ∃ D : Diagram, ∃ u, IsProperLegalOfPitch (Chart.mk D ω) p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (Chart.mk D ω).parent := by
  have he := S.O₁.e_eq k hk
  have he' : S.O₁.e k = (a + l) * p + ω.width := by
    have h2 : (a + l) * p = a * p + l * p := by ring
    omega
  exact exists_proper_composite_comp P₁ hω hp hf hA hχ hcells ha1 hl hal (S.O₁.flags.comp k hk) ha
    he'

/-- **The mate occurrences of span `l p + width`, `2 ≤ l`, of a composite mate.** -/
theorem exists_proper_composite_mate (S : Setting p w s f P₁ P₂) {k : ℕ} (hk : k < S.O₂.r)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {a l : ℕ}
    (hA : IsConnectedSkew A) (hχ : (Chart.mk A ω).IsProperLegal)
    (hcells : P₂.cells = translate v (ω.compose A)) (ha1 : 1 ≤ a) (hl : 2 ≤ l)
    (hal : a + l < span A) (hs : s = l * p + ω.width) (ha : S.O₂.a (k + 1) = a * p) :
    ∃ D : Diagram, ∃ u, IsProperLegalOfPitch (Chart.mk D ω) p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (Chart.mk D ω).parent := by
  have he := S.O₂.e_eq k hk
  have he' : S.O₂.e k = (a + l) * p + ω.width := by
    have h2 : (a + l) * p = a * p + l * p := by ring
    omega
  exact exists_proper_composite_comp P₂ hω hp hf hA hχ hcells ha1 hl hal (S.O₂.flags.comp k hk) ha
    he'

end Setting

end SkewRestorationClock.Windows
