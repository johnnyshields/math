/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.AmpPartition
import SkewRibbonRecognition.Cofaces.AmpFixedSolveH

/-!
# The rows and columns of the extended system, at phases of either kind

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: `amp_row_partition`
and `amp_col_partition` for phases of either kind.

* `ordXw_widthH`, `amp_row_partitionH`, `amp_col_partitionH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem ordXw_widthH {μ : MarkedInner} {s t : ℤ} (hl : μ.IsLegal) (hca : μ.case = .a)
    (hph : μ.HasPhases s t) : Xw μ.E μ.width = if s < μ.width then 1 else 0 := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hv : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    subst hs0
    rw [hv]
    simp [Xw_zero]
  · exact ordXw_width hl hW hca hphi

private theorem ex_shift (P : ℤ → Prop) (c e : ℤ) : (∃ i, P i ∧ c + i = e) ↔ P (e - c) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨e - c, h, by ring⟩

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

theorem amp_row_partitionH {e : ℤ} (h0 : 0 ≤ e) (h1 : e ≤ 2 * μ.period + μ.width) :
    e ∈ ampRows μ s ↔
      ¬ ((e < (span μ.E : ℤ) ∧ e ∉ betaX μ.E) ∨
        (μ.period ≤ e ∧ e - μ.period ∈ availableRows μ.E μ.width) ∨
        e = μ.period + s ∨ e = 2 * μ.period + s) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, -⟩ := ordWordsH hl hca hph
  have hXv : Xw μ.E μ.width = if s < μ.width then 1 else 0 := ordXw_widthH hl hca hph
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hN : (span μ.E : ℤ) = μ.period + μ.width := hsp
  unfold ampRows fixedRowsA fixedRows ampBp privX availableRows
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ioo, ex_shift, hX]
  have hXv' : (s < μ.width → Xw μ.E μ.width = 1) ∧ (¬ s < μ.width → Xw μ.E μ.width = 0) := by
    constructor <;> intro h <;> rw [hXv] <;> simp [h]
  have hcp : ∀ b : ℤ, 1 ≤ b → b < μ.width →
      (b = s → Xw μ.E (μ.period + b) = Xw μ.E b + 1) ∧
      (b ≠ s → Xw μ.E (μ.period + b) = Xw μ.E b) := fun b h1 h2 => by
    have := hcopy b h1 h2
    constructor <;> intro h <;> rw [this] <;> simp [h]
  by_cases hA : e < (span μ.E : ℤ)
  · omega
  by_cases hB : e = (span μ.E : ℤ)
  · have a0 : Xw μ.E e = 1 := by rw [hB, hN]; exact hXN
    have a1 : Xw μ.E (e - μ.period) = Xw μ.E μ.width := by
      rw [show e - μ.period = μ.width by omega]
    have := hXv'.1; have := hXv'.2
    omega
  by_cases hC : e < 2 * μ.period
  · omega
  · have b2 : 0 ≤ e - 2 * μ.period := by omega
    by_cases hx0 : e - 2 * μ.period = 0
    · have a1 : Xw μ.E (e - μ.period) = if s = 0 then 1 else 0 := by
        rw [show e - μ.period = μ.period by omega]; exact hXr
      by_cases hs0 : s = 0
      · rw [if_pos hs0] at a1; omega
      · rw [if_neg hs0] at a1; omega
    by_cases hxv : e - 2 * μ.period = μ.width
    · have a2 : Xw μ.E (e - 2 * μ.period) = Xw μ.E μ.width := by rw [hxv]
      have := hXv'.1; have := hXv'.2
      omega
    · have hxb : e - 2 * μ.period < μ.width := by omega
      have h := hcp (e - 2 * μ.period) (by omega) hxb
      have e' : μ.period + (e - 2 * μ.period) = e - μ.period := by ring
      rw [e'] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hxs : e - 2 * μ.period = s
      · have := h1 hxs
        have : Xw μ.E (e - 2 * μ.period) = 0 := by rw [hxs]; exact hXs
        omega
      · have := h2 hxs
        omega

theorem amp_col_partitionH {e : ℤ} (h0 : 0 ≤ e) (h1 : e ≤ 2 * μ.period + μ.width) :
    e ∈ ampCols μ t t ↔
      ((e ∈ betaY μ.E ∧ e ≠ t) ∨
        (μ.period ≤ e ∧ e - μ.period ∈ availableCols μ.E μ.width)) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, hYr, hcopyY, hYt, hYv, -⟩ :=
    ordWordsH hl hca hph
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hN : (span μ.E : ℤ) = μ.period + μ.width := hsp
  have hY0 : Yw μ.E 0 = 1 := Yw_zero _
  have hYt' : Yw μ.E t = 1 := hYt
  have hcp : ∀ b : ℤ, 1 ≤ b → b < μ.width →
      (b = t → Yw μ.E (μ.period + b) = Yw μ.E b - 1) ∧
      (b ≠ t → Yw μ.E (μ.period + b) = Yw μ.E b) := fun b h1 h2 => by
    have := hcopyY b h1 h2
    constructor <;> intro h <;> rw [this] <;> simp [h]
  have hYr' : (0 < t → Yw μ.E μ.period = 1) ∧ (¬ 0 < t → Yw μ.E μ.period = 0) := by
    constructor <;> intro h <;> rw [hYr] <;> simp [h]
  unfold ampCols fixedColsA privY ampCp availableCols
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ioo, ex_shift, hY]
  by_cases hA : e < 2 * μ.period
  · omega
  · have b2 : 0 ≤ e - 2 * μ.period := by omega
    by_cases hx0 : e - 2 * μ.period = 0
    · have a1 : e - μ.period = μ.period := by omega
      have a2 : e - 2 * μ.period = 0 := hx0
      rw [a1] at *
      rw [a2]
      have := hYr'.1; have := hYr'.2
      omega
    by_cases hxv : e - 2 * μ.period = μ.width
    · have a2 : Yw μ.E (e - 2 * μ.period) = Yw μ.E μ.width := by rw [hxv]
      have := hYv
      omega
    · have hxb : e - 2 * μ.period < μ.width := by omega
      have h := hcp (e - 2 * μ.period) (by omega) hxb
      have e' : μ.period + (e - 2 * μ.period) = e - μ.period := by ring
      rw [e'] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hxt : e - 2 * μ.period = t
      · have := h1 hxt
        have : Yw μ.E (e - 2 * μ.period) = 1 := by rw [hxt]; exact hYt
        omega
      · have := h2 hxt
        omega

end SkewRibbonRecognition
