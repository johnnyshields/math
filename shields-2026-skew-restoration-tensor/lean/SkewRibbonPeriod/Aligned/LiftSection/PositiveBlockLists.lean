-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveLists
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockIndex

/-!
# The upper block of the beta lists of a row probe

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:caps`).

For the lists of the row probe `Row_j ∘_ω E` at a positive mark of period `q` and phases `(s, t)`
with `0 ≤ s`, `t < q`, the entries at least `j q` are
`{j q + s} ∪ {y + (j - 1) q : y ∈ ξ_E, y ≢ s, q ≤ y}` for the upper list (`mem_top_X`) and
`{z + (j - 1) q : z ∈ ζ_E, z ≢ t, q ≤ z}` for the lower list (`mem_top_Y`): the top entries of the
probe with `j` copies are those of the probe with one copy, shifted by `(j - 1) q`
(`topCorr_X`, `topCorr_Y`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset

section Lists

variable {XF YF XE YE : Finset ℤ} {q s t : ℤ} {j : ℕ}

/-- **The top entries of the upper list of a row probe.** -/
theorem mem_top_X (sh : PositiveListShape XF YF XE YE q s t j) (hq : 0 < q) (hs : 0 ≤ s)
    (hj : 1 ≤ j) (x : ℤ) :
    (x ∈ XF ∧ (j : ℤ) * q ≤ x) ↔
      (x = j * q + s ∨ ∃ y ∈ XE, y % q ≠ s ∧ q ≤ y ∧ x = y + ((j : ℤ) - 1) * q) := by
  obtain ⟨k', rfl⟩ : ∃ k', j = k' + 1 := ⟨j - 1, by omega⟩
  rw [sh.X x]
  push_cast
  constructor
  · rintro ⟨h | ⟨k, y, hk, hy, hmod, hle, rfl⟩, hge⟩
    · exact Or.inl h
    · right
      have hbd := (sh.XE y hy).2
      have hkk : k = k' := by
        by_contra hne
        have hk2 : k + 1 ≤ k' := by omega
        have : (k : ℤ) * q + q ≤ k' * q := by
          have := mul_le_mul_of_nonneg_right (by exact_mod_cast hk2 : ((k : ℤ) + 1) ≤ k') hq.le
          linarith
        nlinarith
      subst hkk
      refine ⟨y, hy, hmod, by nlinarith, by ring⟩
  · rintro (h | ⟨y, hy, hmod, hle, rfl⟩)
    · exact ⟨Or.inl h, by nlinarith⟩
    · refine ⟨Or.inr ⟨k', y, by omega, hy, hmod, Or.inr (by omega), by ring⟩, by nlinarith⟩

/-- **The top entries of the lower list of a row probe.** -/
theorem mem_top_Y (sh : PositiveListShape XF YF XE YE q s t j) (hq : 0 < q) (ht : t < q)
    (hj : 1 ≤ j) (y : ℤ) :
    (y ∈ YF ∧ (j : ℤ) * q ≤ y) ↔
      ∃ z ∈ YE, z % q ≠ t ∧ q ≤ z ∧ y = z + ((j : ℤ) - 1) * q := by
  obtain ⟨k', rfl⟩ : ∃ k', j = k' + 1 := ⟨j - 1, by omega⟩
  rw [sh.Y y]
  push_cast
  have hjq : q ≤ ((k' : ℤ) + 1) * q := by nlinarith [(Int.natCast_nonneg k')]
  constructor
  · rintro ⟨h | ⟨k, z, hk, hz, hmod, hcase, rfl⟩, hge⟩
    · omega
    · have hkk : (k : ℤ) * q ≤ k' * q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k')) hq.le
      rcases hcase with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · nlinarith
      · have hzq : z = q := by nlinarith
        refine ⟨z, hz, hmod, by omega, ?_⟩
        have : ((k' : ℤ) + 1 - 1) * q = k' * q := by ring
        nlinarith
      · have hk' : k = k' := by omega
        subst hk'
        exact ⟨z, hz, hmod, h1.le, by ring⟩
  · rintro ⟨z, hz, hmod, hle, rfl⟩
    refine ⟨Or.inr ⟨k', z, by omega, hz, hmod, ?_, by ring⟩, by nlinarith⟩
    by_cases hzq : z ≤ q
    · exact Or.inr (Or.inl ⟨by omega, hzq⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-- The top entries of the upper list with `j` copies are those with one copy, shifted. -/
theorem topCorr_X {XF₁ YF₁ : Finset ℤ} (shj : PositiveListShape XF YF XE YE q s t j)
    (sh1 : PositiveListShape XF₁ YF₁ XE YE q s t 1) (hq : 0 < q) (hs : 0 ≤ s) (hj : 1 ≤ j)
    (x : ℤ) :
    (x ∈ XF ∧ q + ((j : ℤ) - 1) * q ≤ x) ↔
      (x - ((j : ℤ) - 1) * q ∈ XF₁ ∧ q ≤ x - ((j : ℤ) - 1) * q) := by
  have h1 := mem_top_X shj hq hs hj x
  have h2 := mem_top_X sh1 hq hs le_rfl (x - ((j : ℤ) - 1) * q)
  have e : q + ((j : ℤ) - 1) * q = (j : ℤ) * q := by ring
  rw [e]
  rw [h1]
  have h2' : (x - ((j : ℤ) - 1) * q ∈ XF₁ ∧ q ≤ x - ((j : ℤ) - 1) * q) ↔
      (x - ((j : ℤ) - 1) * q = q + s ∨
        ∃ y ∈ XE, y % q ≠ s ∧ q ≤ y ∧ x - ((j : ℤ) - 1) * q = y) := by
    simpa using h2
  rw [h2']
  constructor
  · rintro (h | ⟨y, hy, hmod, hle, rfl⟩)
    · left; linarith
    · right; exact ⟨y, hy, hmod, hle, by ring⟩
  · rintro (h | ⟨y, hy, hmod, hle, h⟩)
    · left; linarith
    · right; exact ⟨y, hy, hmod, hle, by linarith⟩

/-- The top entries of the lower list with `j` copies are those with one copy, shifted. -/
theorem topCorr_Y {XF₁ YF₁ : Finset ℤ} (shj : PositiveListShape XF YF XE YE q s t j)
    (sh1 : PositiveListShape XF₁ YF₁ XE YE q s t 1) (hq : 0 < q) (ht : t < q) (hj : 1 ≤ j)
    (y : ℤ) :
    (y ∈ YF ∧ q + ((j : ℤ) - 1) * q ≤ y) ↔
      (y - ((j : ℤ) - 1) * q ∈ YF₁ ∧ q ≤ y - ((j : ℤ) - 1) * q) := by
  have h1 := mem_top_Y shj hq ht hj y
  have h2 := mem_top_Y sh1 hq ht le_rfl (y - ((j : ℤ) - 1) * q)
  have e : q + ((j : ℤ) - 1) * q = (j : ℤ) * q := by ring
  rw [e, h1]
  have h2' : (y - ((j : ℤ) - 1) * q ∈ YF₁ ∧ q ≤ y - ((j : ℤ) - 1) * q) ↔
      ∃ z ∈ YE, z % q ≠ t ∧ q ≤ z ∧ y - ((j : ℤ) - 1) * q = z := by
    simpa using h2
  rw [h2']
  constructor
  · rintro ⟨z, hz, hmod, hle, rfl⟩
    exact ⟨z, hz, hmod, hle, by ring⟩
  · rintro ⟨z, hz, hmod, hle, h⟩
    exact ⟨z, hz, hmod, hle, by linarith⟩

end Lists

end SkewRibbonPeriod
