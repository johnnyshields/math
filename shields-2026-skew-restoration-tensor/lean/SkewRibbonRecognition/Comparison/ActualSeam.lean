-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ActualSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ActualSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ActualSeam.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The available outside coordinates are the wave windows

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): "the outside coordinates are precisely
the available `P'_i` and `G'_j` with `v < i, j < N_J`; a numerator coordinate is available at a
missing row, and a denominator coordinate at a present column".

For a legal marked inner `μ` of period `r` and width `v`, with `N_J = r + v`, the available
positions `availableRows`, `availableCols` of the returned chart are the inputs of the wave
windows `ordinaryWaveSet`, `presentWaveSet` used by `chartSupport_actual`:

* `mem_availableRows_iff`, `mem_availableCols_iff`: a natural input `i` is available exactly when
  `v < i < r + v` and `i` is absent from (present in) the natural beta list.
* `mem_ordinaryWaveSet_iff`, `mem_presentWaveSet_iff`: a wave `(a, i)` lies in the window exactly
  when `1 ≤ a ≤ M - 1` and `i` is available.
* `availableRows_nonneg`, `availableCols_nonneg`: every available position is a natural number,
  so the two index sets correspond under the cast.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {μ : MarkedInner}

theorem span_eq_period_toNat_add (hμ : μ.IsLegal) :
    (span μ.E : ℤ) = ((μ.period.toNat + μ.width : ℕ) : ℤ) := by
  obtain ⟨hr, hsp⟩ := period_span hμ
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  exact hsp

theorem availableRows_nonneg {J : Diagram} {v : ℤ} (hv : 0 ≤ v) {i : ℤ}
    (hi : i ∈ availableRows J v) : 0 ≤ i := by
  unfold availableRows at hi
  rw [Finset.mem_filter, Finset.mem_Ioo] at hi
  omega

theorem availableCols_nonneg {J : Diagram} {v : ℤ} (hv : 0 ≤ v) {j : ℤ}
    (hj : j ∈ availableCols J v) : 0 ≤ j := by
  unfold availableCols at hj
  rw [Finset.mem_filter, Finset.mem_Ioo] at hj
  omega

/-- **The available numerator inputs are the missing-row window.** -/
theorem mem_availableRows_iff (hμ : μ.IsLegal) (i : ℕ) :
    (i : ℤ) ∈ availableRows μ.E μ.width ↔
      μ.width < i ∧ i < μ.period.toNat + μ.width ∧ i ∉ betaXNat μ.E := by
  unfold availableRows
  rw [Finset.mem_filter, Finset.mem_Ioo, span_eq_period_toNat_add hμ, mem_betaXNat]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, h3⟩

/-- **The available denominator inputs are the present-column window.** -/
theorem mem_availableCols_iff (hμ : μ.IsLegal) (j : ℕ) :
    (j : ℤ) ∈ availableCols μ.E μ.width ↔
      μ.width < j ∧ j < μ.period.toNat + μ.width ∧ j ∈ betaYNat μ.E := by
  unfold availableCols
  rw [Finset.mem_filter, Finset.mem_Ioo, span_eq_period_toNat_add hμ, mem_betaYNat]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, h3⟩

/-- **The numerator wave window of `chartSupport_actual` is the available rows.** -/
theorem mem_ordinaryWaveSet_iff (hμ : μ.IsLegal) (M : ℕ) (p : ℕ × ℕ) :
    p ∈ ordinaryWaveSet M μ.period.toNat μ.width (betaXNat μ.E) ↔
      (1 ≤ p.1 ∧ p.1 ≤ M - 1) ∧ (p.2 : ℤ) ∈ availableRows μ.E μ.width := by
  rw [mem_availableRows_iff hμ]
  unfold ordinaryWaveSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, by omega⟩, h4⟩

/-- **The denominator wave window of `chartSupport_actual` is the available columns.** -/
theorem mem_presentWaveSet_iff (hμ : μ.IsLegal) (M : ℕ) (p : ℕ × ℕ) :
    p ∈ presentWaveSet M μ.period.toNat μ.width (betaYNat μ.E) ↔
      (1 ≤ p.1 ∧ p.1 ≤ M - 1) ∧ (p.2 : ℤ) ∈ availableCols μ.E μ.width := by
  rw [mem_availableCols_iff hμ]
  unfold presentWaveSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, by omega⟩, h4⟩

end SkewRibbonRecognition.Comparison
