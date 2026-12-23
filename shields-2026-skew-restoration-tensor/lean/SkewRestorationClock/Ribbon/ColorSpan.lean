/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ColorSpan.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardColors
import SkewRestorationClock.Ribbon.BoardColor

/-!
# Colors with their span: the hypothesis of the suffix statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «The actual end counts»): "Call a connected whole function of span
`b > 0` a color".  The suffix statement `Components.suffix_lists` takes a color function of the local
flags that determines the span (`SpanDetermined`).  The function `spanColor s₀` pairs the span of
the local flags with the indicator of the color `s₀` (`FlagColor`), so it determines the span by
construction (`spanDetermined_spanColor`).

The starts of the color `s₀` of a board are the starts of the color `(σ, true)` of `spanColor s₀`
exactly when every positive block of color `s₀` of every board has span `σ` (`ColorSpan s₀ σ`,
conditional: this is the statement that an irreducible block determinant fixes the largest row
minus the first column of the block, not proved here); then `startsColor_eq_startsOf_span` and the
suffix lists apply to boards.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

open Classical in
/-- The color of local flags: its span and whether it is a block of the color `s₀`. -/
noncomputable def spanColor (s₀ : Lambda) (f : Flags) : ℕ × Bool :=
  (spanOf f, decide (FlagColor s₀ f))

theorem spanDetermined_spanColor (s₀ : Lambda) : SpanDetermined (spanColor s₀) := by
  intro f g h
  have := congrArg Prod.fst h
  simpa [spanColor] using this

/-- **The span of a color.**  Every positive block of every board whose determinant is an associate
of `s₀` has span `σ`: the largest row minus the opening column of the block. -/
def ColorSpan (s₀ : Lambda) (σ : ℕ) : Prop :=
  ∀ (m : ℕ) (C I : Finset (Fin (m + 1))) (e : C ≃ I)
    (_ : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (_ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (k : ℕ)
    (P : PosBlock e k), Associated s₀ (bdet e k) →
      ((e P.closeC : Fin (m + 1)) : ℕ) - ((P.openC : Fin (m + 1)) : ℕ) = σ

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- The span of the local flags of a positive component is the length of the block of its start. -/
theorem spanOf_local_block
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a b : ℕ}
    (hP : IsPosComp (boardFlags e) a b) (s : C) (hs : ((s : Fin (m + 1)) : ℕ) = a)
    (P : PosBlock e (compIdx e s)) :
    ((e P.closeC : Fin (m + 1)) : ℕ) - ((P.openC : Fin (m + 1)) : ℕ) = b - a := by
  classical
  have hblk := posComp_block hweak hP s hs
  obtain ⟨s', hs'a, -, hab, ⟨c1, hc1, hc1b⟩, hmax⟩ := (isPosComp_iff e hweak a b).mp hP
  have hs's : s = s' := Subtype.ext (Fin.ext (by omega))
  subst hs's
  have hopen : ((P.openC : Fin (m + 1)) : ℕ) = a := by
    have h1 := (hblk P.openC).mp P.compIdx_openC
    have h2 := P.openC_le (c := s) rfl
    have h3 : ((P.openC : Fin (m + 1)) : ℕ) ≤ (s : Fin (m + 1)) := h2
    omega
  have hclose : ((e P.closeC : Fin (m + 1)) : ℕ) = b := by
    apply le_antisymm (hmax _ P.compIdx_closeC)
    have h1 : c1 ≤ P.closeC := P.le_closeC hc1
    rcases h1.lt_or_eq with hlt | heq
    · have := he c1 P.closeC hlt
      omega
    · rw [heq] at hc1b
      omega
  omega

open Classical in
/-- **Starts of a color with its span.**  If every positive block of color `s₀` has span `σ`, the
starts of the color `s₀` of a board are the starts of the color `(σ, true)` of `spanColor s₀`, the
form to which `Components.suffix_lists` applies. -/
theorem startsColor_eq_startsOf_span
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) :
    startsColor e s₀ = startsOf (spanColor s₀) (boardFlags e) (σ, true) (m + 1) := by
  ext x
  rw [startsColor_eq_startsOf he hweak hs₀]
  unfold startsOf
  simp only [Finset.mem_filter, Finset.mem_range, eq_iff_iff, iff_true]
  constructor
  · rintro ⟨hx, b, hP, hcol⟩
    refine ⟨hx, b, hP, ?_⟩
    obtain ⟨s, hsa, -, -, -, -⟩ := (isPosComp_iff e hweak x b).mp hP
    obtain ⟨P⟩ := exists_posBlock he hweak hP s hsa
    have h1 := hCS m C I e he hweak (compIdx e s) P ((flagColor_iff he hweak hP s hsa s₀).mp hcol)
    have h2 := spanOf_local_block he hweak hP s hsa P
    have h3 := spanOf_localFlags hP
    simp only [spanColor, Prod.mk.injEq]
    exact ⟨by omega, by simpa using hcol⟩
  · rintro ⟨hx, b, hP, hcol⟩
    refine ⟨hx, b, hP, ?_⟩
    simp only [spanColor, Prod.mk.injEq] at hcol
    simpa using hcol.2

/-- The span of a positive block in terms of its closing row and opening column. -/
theorem posBlock_span_eq
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {k : ℕ} (P : PosBlock e k) :
    ((P.span he : ℕ+) : ℕ) = ((e P.closeC : Fin (m + 1)) : ℕ) - ((P.openC : Fin (m + 1)) : ℕ) := by
  have h := P.span_eq he
  have h2 := P.rows_last_pos he
  simp only [PosBlock.rows, PosBlock.cols, PosBlock.closeC, PosBlock.openC] at h h2 ⊢
  omega

/-- **The span of a color.**  The determinants of two positive blocks that are associates have the
same span (`assoc_top_eq` for the linear forms in the top letter), so the span of the blocks of a
color is fixed by any one block of the color. -/
theorem colorSpan_of_block
    {m₀ : ℕ} {C₀ I₀ : Finset (Fin (m₀ + 1))} {e₀ : C₀ ≃ I₀}
    (he₀ : ∀ c d : C₀, ((c : Fin (m₀ + 1)) : ℕ) < (d : Fin (m₀ + 1)) →
      ((e₀ c : Fin (m₀ + 1)) : ℕ) < ((e₀ d : Fin (m₀ + 1)) : ℕ)) {k₀ : ℕ} (P₀ : PosBlock e₀ k₀)
    {s₀ : Lambda} (h₀ : Associated s₀ (bdet e₀ k₀)) :
    ColorSpan s₀
      (((e₀ P₀.closeC : Fin (m₀ + 1)) : ℕ) - ((P₀.openC : Fin (m₀ + 1)) : ℕ)) := by
  intro m C I e he _ k P hass
  obtain ⟨R, hR⟩ := P.linForm he
  obtain ⟨R₀, hR₀⟩ := P₀.linForm he₀
  have := assoc_top_eq hR hR₀ (hass.symm.trans h₀)
  rw [← posBlock_span_eq he P, ← posBlock_span_eq he₀ P₀, this]

end SkewRestorationClock.Ribbon
