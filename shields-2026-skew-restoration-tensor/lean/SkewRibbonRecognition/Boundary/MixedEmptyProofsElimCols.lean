-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimCols.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimCols.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimCols.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedBlocks

/-!
# The columns of the actual source of a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the second display of `rt:mixed-empty-flags`: the
columns of the actual source `E = V ∘_μ J` of a mixed (d) finer.

* `mixed_cols_iff`: the columns of `E` are the fixed columns `j r + y` (`0 ≤ j ≤ M`, `y ∈ Ŷ`,
  `y ≠ s`) and `j r + c` (`0 ≤ j < M`, `c ∈ C₋`), the returned columns `y r + t`, `y ∈ Y_V`, and the
  columns `j r + s` at the copies `0 ≤ j ≤ M` with `X_V(j) = 0`.  The fixed columns are the square
  baseline of `mixed_baseline_iff` off the slots; the returned columns are read by the port table
  `(1 - Y_E(j r + s), Y_E(j r + t)) = (X_V(j), Y_V(j))` of case (d).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Cols

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
  {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hV

/-- **`rt:mixed-empty-flags`, the columns.**  The columns of the actual source `E = V ∘_μ J` of a
mixed (d) finer are the fixed columns `j r + y` (`0 ≤ j ≤ M`, `y ∈ Ŷ`, `y ≠ s`) and `j r + c`
(`0 ≤ j < M`, `c ∈ C₋`), the returned columns `y r + t` (`y ∈ Y_V`) and the columns `j r + s` at
the copies `0 ≤ j ≤ M` with `X_V(j) = 0`. -/
theorem mixed_cols_iff (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      (∃ j : ℕ, j ≤ span V ∧ ∃ y ∈ markCols μ t, y ≠ s ∧ k = j * μ.period + y) ∨
        (∃ j : ℕ, j < span V ∧ ∃ y ∈ privCols μ, k = j * μ.period + y) ∨
        (∃ y ∈ betaY V, k = y * μ.period + t) ∨
        (∃ j : ℕ, j ≤ span V ∧ Xw V j = 0 ∧ k = j * μ.period + s) := by
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hf := mixed_period_two hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hbase := mixed_baseline_iff hl hc hph hV k
  have hport := fun j (h0 : 0 ≤ j) (h1 : j ≤ (span V : ℤ)) => hl.compose_ports hph hV j h0 h1
  rw [hc] at hport
  simp only [portDecode, Prod.mk.injEq] at hport
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < μ.period → (j * μ.period + y) % μ.period = y :=
    fun j y h1 h2 => by rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  have hmc : ∀ y, y ∈ markCols μ t → 0 ≤ y ∧ y ≤ μ.width ∧ y ≠ t := fun y hy => by
    simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hy
    exact ⟨hy.2.1.1, hy.2.1.2, hy.1⟩
  have hpc : ∀ y, y ∈ privCols μ → (μ.width : ℤ) < y ∧ y < μ.period := fun y hy => by
    simp only [privCols, Finset.mem_filter, Finset.mem_Ioo] at hy; exact hy.1
  have hM := span_pos hV
  have hr : 0 < μ.period := by omega
  have hXM : Xw V (span V : ℤ) = 1 := Xw_span hM
  have hYM : Yw V (span V : ℤ) = 0 := Yw_span hM
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  set v : ℤ := (μ.width : ℤ)
  have hblk : ∀ j c : ℤ, j + 1 ≤ M → c < r → j * r + c < M * r := fun j c h1 h2 => by
    have : (j + 1) * r ≤ M * r := mul_le_mul_of_nonneg_right h1 hr.le
    nlinarith
  have hdiv : ∀ k : ℤ, 0 ≤ k → ∃ j y : ℤ, 0 ≤ j ∧ 0 ≤ y ∧ y < r ∧ k = j * r + y := fun k hk =>
    ⟨k / r, k % r, Int.ediv_nonneg hk hr.le, Int.emod_nonneg _ hr.ne', Int.emod_lt_of_pos _ hr,
      by have := Int.emod_add_ediv_mul k r; linarith⟩
  have hmem := mem_betaY_iff_Yw hF k
  rw [hS] at hmem
  have hmemV : ∀ y, y ∈ betaY V ↔ 0 ≤ y ∧ y < M ∧ Yw V y = 1 := fun y => mem_betaY_iff_Yw hV y
  constructor
  · intro hk
    obtain ⟨hk0, hk1, hk2⟩ := hmem.mp hk
    by_cases hks : k % r = s
    · obtain ⟨j, y, hj0, hy0, hyr, rfl⟩ := hdiv k hk0
      have hy : y = s := by rw [hmod j y hy0 hyr] at hks; exact hks
      subst hy
      have hjM : j ≤ M := by
        by_contra hj'
        have : (M + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) hr.le
        nlinarith
      have := (hport j hj0 hjM).1
      rw [hk2] at this
      exact Or.inr (Or.inr (Or.inr ⟨j.toNat, by omega, by rw [Int.toNat_of_nonneg hj0]; omega,
        by rw [Int.toNat_of_nonneg hj0]⟩))
    by_cases hkt : k % r = t
    · obtain ⟨j, y, hj0, hy0, hyr, rfl⟩ := hdiv k hk0
      have hy : y = t := by rw [hmod j y hy0 hyr] at hkt; exact hkt
      subst hy
      have hjM : j ≤ M := by
        by_contra hj'
        have : (M + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) hr.le
        nlinarith
      have h1 := (hport j hj0 hjM).2
      rw [hk2] at h1
      have hjM' : j < M := by
        rcases hjM.lt_or_eq with h | h
        · exact h
        · rw [h, hYM] at h1; omega
      exact Or.inr (Or.inr (Or.inl ⟨j, (hmemV j).mpr ⟨hj0, hjM', h1.symm⟩, rfl⟩))
    · have hkb : k ∈ mixedBaseline (μ.compose V) r s t (span V) := by
        simp only [mixedBaseline, Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨hk, hks, hkt⟩
      rcases hbase.mp hkb with ⟨j, hj, y, hy, rfl⟩ | ⟨j, hj, y, hy, rfl⟩
      · obtain ⟨hy0, hyv, hyt⟩ := hmc y hy
        refine Or.inl ⟨j, hj, y, hy, ?_, rfl⟩
        rintro rfl
        exact hks (hmod j _ hy0 (by omega))
      · exact Or.inr (Or.inl ⟨j, hj, y, hy, rfl⟩)
  · rintro (⟨j, hj, y, hy, hys, rfl⟩ | ⟨j, hj, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨j, hj, hXj, rfl⟩)
    · obtain ⟨hy0, hyv, hyt⟩ := hmc y hy
      have hkb := hbase.mpr (Or.inl ⟨j, hj, y, hy, rfl⟩)
      simp only [mixedBaseline, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_range] at hkb
      rcases hkb with ⟨hk, -, -⟩ | ⟨j', -, hj'⟩
      · exact hk
      · exfalso
        have h1 := hmod j y hy0 (by omega)
        have h2 : ((j' : ℤ) * r + s) % r = s := hmod j' s (by omega) (by omega)
        rw [← hj'] at h1
        have h3 : y = s := h1.symm.trans h2
        first | exact hys h3 | omega
    · obtain ⟨hyv, hyr⟩ := hpc y hy
      have hkb := hbase.mpr (Or.inr ⟨j, hj, y, hy, rfl⟩)
      simp only [mixedBaseline, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_range] at hkb
      rcases hkb with ⟨hk, -, -⟩ | ⟨j', -, hj'⟩
      · exact hk
      · exfalso
        have h1 := hmod j y (by omega) hyr
        have h2 : ((j' : ℤ) * r + s) % r = s := hmod j' s (by omega) (by omega)
        rw [← hj'] at h1
        have h3 : y = s := h1.symm.trans h2
        first | exact hys h3 | omega
    · obtain ⟨hy0, hyM, hY⟩ := (hmemV y).mp hy
      have h1 := (hport y hy0 hyM.le).2
      refine hmem.mpr ⟨by nlinarith, ?_, ?_⟩
      · have := hblk y t (by omega) (by omega); nlinarith
      · rw [h1]; exact hY
    · have hjM : (j : ℤ) < M := by
        have : (j : ℤ) ≤ M := by simp only [M]; exact_mod_cast hj
        rcases this.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [h] at hXj
          rw [hXM] at hXj; omega
      have h1 := (hport j (by positivity) hjM.le).1
      rw [hXj] at h1
      refine hmem.mpr ⟨by nlinarith, ?_, ?_⟩
      · have := hblk j s (by omega) (by omega); nlinarith
      · omega

end Cols
end SkewRibbonRecognition.Comparison
