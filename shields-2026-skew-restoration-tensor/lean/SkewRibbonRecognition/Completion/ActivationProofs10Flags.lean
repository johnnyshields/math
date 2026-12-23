-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Flags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Flags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Flags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs9Trace
import SkewRibbonRecognition.Comparison.MixedBlocks

/-!
# The true column flags of the two-copy diagram of a mixed mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  For a
legal mixed (d) mark `μ` with phases `(t, s)`, the two-copy diagram `F = μ.compose row2` has the
rows `markRows + j r` (`j ≤ 2`) and `privRows + j r` (`j < 2`) (`mixed_rows_iff`), and, by
`mixed_columns_two_iff`, the columns

* `Y_J ∩ [0, v]` (all of the low window, with the slots `s` and `t`),
* `r + (Y_J ∩ [0, v] \ {t})` (the slot `r + s` is a column, `r + t` is not),
* `2 r + (Y_J ∩ [0, v] \ {s, t})` (neither slot `2 r + s`, `2 r + t` is a column),
* `j r + C₋` for `j < 2`.

The slots are read from the port table at `j = 0, 1, 2`; the other positions repeat the native
column word, which `mixed_baseline_iff` already describes.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing

variable {μ : MarkedInner} {s t : ℤ}

section Columns

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

/-- The six slot values of the column word of the two-copy diagram of a mixed mark. -/
theorem twoCopy_slots :
    Yw (twoCopy μ) s = 1 ∧ Yw (twoCopy μ) (μ.period + s) = 1 ∧
      Yw (twoCopy μ) (2 * μ.period + s) = 0 ∧ Yw (twoCopy μ) t = 1 ∧
      Yw (twoCopy μ) (μ.period + t) = 0 ∧ Yw (twoCopy μ) (2 * μ.period + t) = 0 := by
  have hp : ∀ j : ℤ, 0 ≤ j → j ≤ 2 →
      (1 - Yw (twoCopy μ) (j * μ.period + s), Yw (twoCopy μ) (j * μ.period + t)) =
        (Xw row2 j, Yw row2 j) := fun j h0 h2 => by
    have := hl.compose_ports hph row2_connected j h0 (by rw [span_row2]; exact h2)
    rw [hc] at this
    simpa only [portDecode, twoCopy] using this
  have h0 := hp 0 le_rfl (by norm_num)
  have h1 := hp 1 (by norm_num) (by norm_num)
  have h2 := hp 2 (by norm_num) le_rfl
  have e2 := Xw_span (P := row2) (by rw [span_row2]; norm_num)
  have f2 := Yw_span (P := row2) (by rw [span_row2]; norm_num)
  rw [span_row2] at e2 f2
  simp only [Xw_zero, Yw_zero, Xw_row2_one, Yw_row2_one, Prod.mk.injEq, zero_mul, one_mul,
    zero_add] at h0 h1
  simp only [e2, f2, Prod.mk.injEq] at h2
  have h2' : (1 - Yw (twoCopy μ) (2 * μ.period + s) = 1) ∧ Yw (twoCopy μ) (2 * μ.period + t) = 0 := by
    simpa [e2, f2] using h2
  refine ⟨by omega, by omega, by omega, by omega, by omega, h2'.2⟩

/-- **The column flags of the two-copy diagram.** -/
theorem mixed_columns_two_iff (k : ℤ) :
    k ∈ betaY (twoCopy μ) ↔
      k ∈ insert t (markCols μ t) ∨ (∃ y ∈ markCols μ t, k = μ.period + y) ∨
        (∃ y ∈ markCols μ t, y ≠ s ∧ k = 2 * μ.period + y) ∨
        (∃ j : ℕ, j < 2 ∧ ∃ y ∈ privCols μ, k = j * μ.period + y) := by
  obtain ⟨hs0, hs1, hs2, ht0, ht1, ht2⟩ := twoCopy_slots hl hc hph
  obtain ⟨ht0', hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hF : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  have hS : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hB := mixed_baseline_iff hl hc hph row2_connected (s := s) (t := t)
  have hmc : ∀ y, y ∈ markCols μ t ↔ y ≠ t ∧ (0 ≤ y ∧ y ≤ μ.width) ∧ Yw μ.E y = 1 := fun y => by
    simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < μ.period → (j * μ.period + y) % μ.period = y :=
    fun j y h1 h2 => by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  have hsM : s ∈ markCols μ t := (hmc s).mpr ⟨by omega, ⟨by omega, hsv⟩, (mixed_slots hl hc hph).1⟩
  have htM : t ∉ markCols μ t := fun h => ((hmc t).mp h).1 rfl
  rw [mem_betaY_iff_Yw hF, hS]
  have hbase : ∀ k, 0 ≤ k → k < 2 * μ.period + μ.width → Yw (twoCopy μ) k = 1 →
      k % μ.period ≠ s → k % μ.period ≠ t →
      (∃ j : ℕ, j ≤ span row2 ∧ ∃ y ∈ markCols μ t, k = j * μ.period + y) ∨
        (∃ j : ℕ, j < span row2 ∧ ∃ y ∈ privCols μ, k = j * μ.period + y) := fun k h0 h1 h2 hks hkt => by
    apply (hB _).mp
    have : k ∈ betaY (twoCopy μ) := (mem_betaY_iff_Yw hF _).mpr ⟨h0, by rw [hS]; exact h1, h2⟩
    unfold mixedBaseline
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨this, hks, hkt⟩)
  have hsp2 : span row2 = 2 := by exact_mod_cast span_row2
  constructor
  · rintro ⟨h0, h1, h2⟩
    by_cases hks : k % μ.period = s
    · obtain ⟨j, hj0, hj2, rfl⟩ := port_index (f := μ.period) (w := s) (by omega) (by omega) h0
        (by omega) hks
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · left; rw [Finset.mem_insert]; right; simpa using hsM
      · right; left; exact ⟨s, hsM, by ring⟩
      · exfalso; rw [show (2 : ℤ) * μ.period + s = 2 * μ.period + s from rfl] at hs2
        omega
    by_cases hkt : k % μ.period = t
    · obtain ⟨j, hj0, hj2, rfl⟩ := port_index (f := μ.period) (w := t) (by omega) (by omega) h0
        (by omega) hkt
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · left; simp
      · exfalso; simp only [one_mul] at h2; omega
      · exfalso; omega
    rcases hbase k h0 h1 h2 hks hkt with ⟨j, hj, y, hy, rfl⟩ | ⟨j, hj, y, hy, rfl⟩
    · have hy' := (hmc y).mp hy
      have hym := hmod j y hy'.2.1.1 (by omega)
      have hys : y ≠ s := fun h => hks (by rw [hym, h])
      rw [hsp2] at hj
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · left; simp only [Nat.cast_zero, zero_mul, zero_add]; exact Finset.mem_insert_of_mem hy
      · right; left; exact ⟨y, hy, by simp⟩
      · right; right; left; exact ⟨y, hy, hys, by push_cast; ring⟩
    · rw [hsp2] at hj
      right; right; right; exact ⟨j, hj, y, hy, rfl⟩
  · have hfromB : ∀ k, k ∈ mixedBaseline (twoCopy μ) μ.period s t (span row2) →
        k % μ.period ≠ s → k ∈ betaY (twoCopy μ) := fun k hk hks => by
      unfold mixedBaseline at hk
      rcases Finset.mem_union.mp hk with h | h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        exact absurd (hmod j s (by omega) (by omega)) hks
    have hfin : ∀ k, k ∈ betaY (twoCopy μ) →
        0 ≤ k ∧ k < 2 * μ.period + μ.width ∧ Yw (twoCopy μ) k = 1 := fun k hk => by
      have := (mem_betaY_iff_Yw hF _).mp hk
      rwa [hS] at this
    rintro (hk | ⟨y, hy, rfl⟩ | ⟨y, hy, hys, rfl⟩ | ⟨j, hj, y, hy, rfl⟩)
    · rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact ⟨by omega, by omega, ht0⟩
      · have hy' := (hmc k).mp hk
        by_cases hks : k = s
        · subst hks; exact ⟨by omega, by omega, hs0⟩
        · refine hfin k (hfromB k ((hB _).mpr (Or.inl ⟨0, by omega, k, hk, by simp⟩)) ?_)
          have := hmod 0 k hy'.2.1.1 (by omega)
          rw [zero_mul, zero_add] at this
          rw [this]; exact hks
    · have hy' := (hmc y).mp hy
      by_cases hys : y = s
      · subst hys; exact ⟨by omega, by omega, hs1⟩
      · refine hfin _ (hfromB _ ((hB _).mpr (Or.inl ⟨1, by omega, y, hy, by simp⟩)) ?_)
        have := hmod 1 y hy'.2.1.1 (by omega)
        rw [one_mul] at this
        rw [this]; exact hys
    · have hy' := (hmc y).mp hy
      refine hfin _ (hfromB _ ((hB _).mpr (Or.inl ⟨2, by omega, y, hy, by simp⟩)) ?_)
      have := hmod 2 y hy'.2.1.1 (by omega)
      rw [this]; exact hys
    · have hy' := (mem_privCols hl hc hph).mp hy
      refine hfin _ (hfromB _ ((hB _).mpr (Or.inr ⟨j, by omega, y, hy, rfl⟩)) ?_)
      rw [hmod j y (by omega) (by omega)]; omega

end Columns

end SkewRibbonRecognition.Comparison
