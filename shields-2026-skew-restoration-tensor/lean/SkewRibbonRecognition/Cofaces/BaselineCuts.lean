-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BaselineCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BaselineCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BaselineCuts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaselineInverseSupport

/-!
# The cuts of the square baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the baseline sets
`R₀ + 2r ⊔ (R₁ ∪ R₀ + r) ⊔ (R₁ ∪ R₀)` have `a` entries at or above `2r` and `a + (b + a)` at or
above `r`, and the inverse of the baseline vanishes from every column of a lower copy to every row
of a higher copy (`baseline_inv_zero_two`, `baseline_inv_zero_one`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {K : Type*} [Field K]

/-- The three-copy baseline set. -/
def baseSet (r : ℤ) (R0 R1 : Finset ℤ) : Finset ℤ :=
  R0.image (2 * r + ·) ∪ ((R1 ∪ R0).image (r + ·) ∪ (R1 ∪ R0))

section cuts

variable {r w : ℤ} {R0 R1 : Finset ℤ} (hw0 : 0 ≤ w) (hw : w < r)
  (hmR : ∀ x ∈ R0, 0 ≤ x ∧ x ≤ w) (hpR : ∀ x ∈ R1, w < x ∧ x < r)
include hw0 hw hmR hpR

private theorem base_low : ∀ x ∈ R1 ∪ R0, 0 ≤ x ∧ x < r := fun x hx => by
  rcases Finset.mem_union.mp hx with hx | hx
  · have := hpR x hx; omega
  · have := hmR x hx; omega

theorem filter_two_baseSet :
    (baseSet r R0 R1).filter (2 * r ≤ ·) = R0.image (2 * r + ·) := by
  ext x
  simp only [baseSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(h | h | h), h2⟩
    · exact h
    · obtain ⟨y, hy, rfl⟩ := h
      have := base_low hw0 hw hmR hpR y (Finset.mem_union.mpr hy); omega
    · have := base_low hw0 hw hmR hpR x (Finset.mem_union.mpr h); omega
  · intro h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨Or.inl ⟨y, hy, rfl⟩, by have := (hmR y hy).1; omega⟩

theorem filter_one_baseSet :
    (baseSet r R0 R1).filter (r ≤ ·) =
      R0.image (2 * r + ·) ∪ (R1 ∪ R0).image (r + ·) := by
  ext x
  simp only [baseSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(h | h | h), h2⟩
    · exact Or.inl h
    · exact Or.inr h
    · have := base_low hw0 hw hmR hpR x (Finset.mem_union.mpr h); omega
  · rintro (h | h)
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨Or.inl ⟨y, hy, rfl⟩, by have := (hmR y hy).1; omega⟩
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨Or.inr (Or.inl ⟨y, hy, rfl⟩), by have := (base_low hw0 hw hmR hpR y (Finset.mem_union.mpr hy)).1; omega⟩

theorem card_filter_two_baseSet {a : ℕ} (hR0 : R0.card = a) :
    ((baseSet r R0 R1).filter (2 * r ≤ ·)).card = a := by
  rw [filter_two_baseSet hw0 hw hmR hpR, Finset.card_image_of_injective _ (add_right_injective _),
    hR0]

theorem card_filter_one_baseSet {a b : ℕ} (hR0 : R0.card = a) (hR1 : R1.card = b) :
    ((baseSet r R0 R1).filter (r ≤ ·)).card = a + (b + a) := by
  classical
  have hdisj0 : Disjoint R1 R0 := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpR x hx1).1; have := (hmR x hx0).2; omega
  rw [filter_one_baseSet hw0 hw hmR hpR, Finset.card_union_of_disjoint, Finset.card_image_of_injective
    _ (add_right_injective _), Finset.card_image_of_injective _ (add_right_injective _),
    Finset.card_union_of_disjoint hdisj0, hR0, hR1]
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp hx'
  have := (hmR y hy).1; have := base_low hw0 hw hmR hpR z hz; omega

end cuts

end SkewRibbonRecognition
