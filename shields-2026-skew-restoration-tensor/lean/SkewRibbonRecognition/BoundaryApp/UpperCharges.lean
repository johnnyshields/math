-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/UpperCharges.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/UpperCharges.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/UpperCharges.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.HypOrdinary

/-!
# The comparisons supplied by an upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`, `rt:upper-intervals`, `rt:upper-charges`).

For a legal mark `ω` with a nonempty copy, of period `Q` and width `w`, the boundary words of its
inner `E` satisfy, for `1 ≤ i < w`,

* `A_{Q+i} ≤ A_i` (`wordA_upper_le`), and
* `B_i ≤ B_{Q+i}` (`wordB_upper_le`):

the `A` comparisons are nonincreasing and the `B` comparisons nondecreasing.  The difference
`A_i - A_{Q+i}` is the step `dLo i - dLo (i - 1)` of the lower-endpoint offset between the two
copies, and the four rows of `rt:upper-intervals` say that this offset is monotone
(`dLo_dHi_mono`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner}

/-- **`rt:upper-intervals`.**  The lower-endpoint offset between the two copies of a legal mark
is nondecreasing on the marked residues, and the upper-endpoint offset nonincreasing. -/
theorem dLo_dHi_mono (h : ω.IsLegalNonempty) {a b : ℤ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ ω.widthZ - 1) : ω.dLo a ≤ ω.dLo b ∧ ω.dHi b ≤ ω.dHi a := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hph
  have la := h.thin_lower a h0 (by omega)
  have lb := h.thin_lower b (by omega) hb
  have ua := h.thin_upper (a := a) h0 (by omega)
  have ub := h.thin_upper (a := b) (by omega) hb
  have sa := hS a h0 (by omega)
  have sb := hS b (by omega) hb
  have ta := hT a h0 (by omega)
  have tb := hT b (by omega) hb
  unfold TailLower at sa sb
  unfold TailUpper at ta tb
  cases hc : ω.case
  · have ca := h.sides_a hc h0 (by omega)
    have cb := h.sides_a hc (a := b) (by omega) hb
    by_cases h1 : s ≤ a <;> by_cases h2 : s ≤ b <;> by_cases h3 : a < t <;> by_cases h4 : b < t <;>
      simp only [h1, h2, h3, h4, iff_true, iff_false, not_or, not_lt] at sa sb ta tb <;> omega
  · have ca := h.sides_b hc h0 (by omega)
    have cb := h.sides_b hc (a := b) (by omega) hb
    by_cases h1 : s ≤ a <;> by_cases h2 : s ≤ b <;> by_cases h3 : a < t <;> by_cases h4 : b < t <;>
      simp only [h1, h2, h3, h4, iff_true, iff_false, not_or, not_lt] at sa sb ta tb <;> omega
  · have ca := h.sides_c hc h0 (by omega)
    have cb := h.sides_c hc (a := b) (by omega) hb
    have hlt := h.phases_lt (by simp [AttachCase.IsMixed, hc]) ⟨hs1, hs2, ht1, ht2, hS, hT⟩
    by_cases h1 : s ≤ a <;> by_cases h2 : s ≤ b <;> by_cases h3 : a < t <;> by_cases h4 : b < t <;>
      simp only [h1, h2, h3, h4, iff_true, iff_false, not_or, not_lt] at sa sb ta tb <;> omega
  · have ca := h.sides_d hc h0 (by omega)
    have cb := h.sides_d hc (a := b) (by omega) hb
    have hlt := h.phases_lt (by simp [AttachCase.IsMixed, hc]) ⟨hs1, hs2, ht1, ht2, hS, hT⟩
    by_cases h1 : s ≤ a <;> by_cases h2 : s ≤ b <;> by_cases h3 : a < t <;> by_cases h4 : b < t <;>
      simp only [h1, h2, h3, h4, iff_true, iff_false, not_or, not_lt] at sa sb ta tb <;> omega

theorem wordA_eq_lo (ω : MarkedInner) (k : ℤ) : wordA ω.E k = ω.lo (k - 1) - ω.lo k := by
  unfold wordA bitA MarkedInner.lo
  congr 2; ring

theorem wordB_eq_hi (ω : MarkedInner) (k : ℤ) : wordB ω.E k = ω.hi (k - 1) - ω.hi k := by
  unfold wordB bitB MarkedInner.hi
  congr 2; ring

/-- **`rt:upper-charges`, first column.**  `A_{Q+i} ≤ A_i` for `1 ≤ i < w`. -/
theorem wordA_upper_le (h : ω.IsLegalNonempty) {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ ω.widthZ - 1) :
    wordA ω.E (i + ω.period) ≤ wordA ω.E i := by
  have hm := (dLo_dHi_mono h (a := i - 1) (b := i) (by omega) (by omega) h2).1
  rw [wordA_eq_lo, wordA_eq_lo]
  unfold MarkedInner.dLo at hm
  have e : i + ω.period - 1 = i - 1 + ω.period := by ring
  rw [e]
  linarith

/-- **`rt:upper-charges`, second column.**  `B_i ≤ B_{Q+i}` for `1 ≤ i < w`. -/
theorem wordB_upper_le (h : ω.IsLegalNonempty) {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ ω.widthZ - 1) :
    wordB ω.E i ≤ wordB ω.E (i + ω.period) := by
  have hm := (dLo_dHi_mono h (a := i - 1) (b := i) (by omega) (by omega) h2).2
  rw [wordB_eq_hi, wordB_eq_hi]
  unfold MarkedInner.dHi at hm
  have e : i + ω.period - 1 = i - 1 + ω.period := by ring
  rw [e]
  linarith

end SkewRibbonRecognition
