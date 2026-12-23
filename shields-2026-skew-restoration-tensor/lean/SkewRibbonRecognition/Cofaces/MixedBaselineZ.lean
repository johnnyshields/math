-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBaselineZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBaselineZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBaselineZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineDet
import SkewRibbonRecognition.Comparison.MixedTwoCopyCounts

/-!
# The flags of `Z` as the sets of the square baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`, `ph:two-copy-equation`: for
a case-(d) mark the row flag of `Z = Row₂ ∘_μ J` is the row set of the baseline
(`betaX_twoCopy_d_eq`), and the column flag is the column set of the baseline with the column
`2r + s` replaced by `t` (`betaY_twoCopy_d_eq`).  The baseline is `det_baseline` at
`R₀ = X_W`, `C₀ = C₊ ∪ {s}`, `R₁ = B₋`, `C₁ = C₋`.

* `mixRows`, `mixCols`, `betaX_twoCopy_d_eq`, `betaY_twoCopy_d_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The row set of the baseline of a case-(d) two-copy diagram. -/
noncomputable def mixRows (ω : MarkedInner) : Finset ℤ :=
  (ordBp ω).image (2 * ω.period + ·) ∪
    ((ordBm ω ∪ ordBp ω).image (ω.period + ·) ∪ (ordBm ω ∪ ordBp ω))

/-- The mark columns of the baseline: `C₊ ∪ {s}`. -/
noncomputable def mixCs (ω : MarkedInner) (s t : ℤ) : Finset ℤ := insert s (mixCp ω s t)

/-- The column set of the baseline of a case-(d) two-copy diagram. -/
noncomputable def mixCols (ω : MarkedInner) (s t : ℤ) : Finset ℤ :=
  (mixCs ω s t).image (2 * ω.period + ·) ∪
    ((ordCm ω ∪ mixCs ω s t).image (ω.period + ·) ∪ (ordCm ω ∪ mixCs ω s t))

theorem mem_image_add (S : Finset ℤ) (c x : ℤ) : x ∈ S.image (c + ·) ↔ x - c ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [add_sub_cancel_left]
  · intro h; exact ⟨x - c, h, by ring⟩

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem betaX_twoCopy_d_eq : betaX (twoCopy ω) = mixRows ω := by
  ext k
  rw [mem_betaX_twoCopy_d hl hc hph]
  unfold mixRows
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl ⟨k - ω.period, Or.inr h, by ring⟩)
    · exact Or.inr (Or.inl ⟨k - ω.period, Or.inl h, by ring⟩)
    · exact Or.inl ⟨k - 2 * ω.period, h, by ring⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy | hy, rfl⟩ | hy | hy)
    · right; right; right; right
      rwa [add_sub_cancel_left]
    · right; right; right; left
      rwa [add_sub_cancel_left]
    · right; right; left
      rwa [add_sub_cancel_left]
    · right; left; exact hy
    · left; exact hy

theorem mem_mixCols {k : ℤ} :
    k ∈ mixCols ω s t ↔
      (k - 2 * ω.period = s ∨ k - 2 * ω.period ∈ mixCp ω s t) ∨
        (k - ω.period ∈ ordCm ω ∨ k - ω.period = s ∨ k - ω.period ∈ mixCp ω s t) ∨
        (k ∈ ordCm ω ∨ k = s ∨ k ∈ mixCp ω s t) := by
  unfold mixCols mixCs
  simp only [Finset.mem_union, mem_image_add, Finset.mem_insert]

theorem betaY_twoCopy_d_eq :
    betaY (twoCopy ω) = insert t ((mixCols ω s t).erase (2 * ω.period + s)) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have bnd1 : ∀ x, x ∈ mixCp ω s t → 0 ≤ x ∧ x ≤ ω.width ∧ x ≠ s ∧ x ≠ t := fun x hx => by
    obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := mem_mixCp.mp hx
    exact ⟨h1, h2, h4, h5⟩
  have bnd2 : ∀ x, x ∈ ordCm ω → (ω.width : ℤ) < x ∧ x < ω.period := fun x hx => by
    unfold ordCm at hx
    rw [Finset.mem_filter, Finset.mem_Ioo] at hx
    exact hx.1
  ext k
  rw [mem_betaY_twoCopy_d hl hc hph, Finset.mem_insert, Finset.mem_erase, mem_mixCols hl hc hph]
  constructor
  · rintro ((h | h | h | h | h) | h | h | h)
    · have := bnd1 _ h; right; exact ⟨by omega, by tauto⟩
    · have := bnd2 _ h; right; exact ⟨by omega, by tauto⟩
    · have := bnd1 _ h; right; exact ⟨by omega, by tauto⟩
    · have := bnd2 _ h; right; exact ⟨by omega, by tauto⟩
    · have := bnd1 _ h; right; exact ⟨by omega, by tauto⟩
    · left; exact h
    · right; exact ⟨by omega, by tauto⟩
    · right; exact ⟨by omega, by right; left; right; left; omega⟩
  · rintro (h | ⟨hne, (h | h) | (h | h | h) | (h | h | h)⟩)
    · right; left; exact h
    · omega
    · tauto
    · tauto
    · right; right; right; omega
    · tauto
    · tauto
    · right; right; left; exact h
    · tauto

end Z

end SkewRibbonRecognition
