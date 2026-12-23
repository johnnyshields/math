-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRowProofsCol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRowProofsCol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRowProofsCol.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRowProofs
import SkewRibbonRecognition.Reduction.ProbeSmall

/-!
# The column companion of a row mark, and the companion identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`, `g = 1`), the companion identity
`rt:line-companion`, `s_E^2 = h_w s_{F_R} + s_{F_C}`.

For a legal row mark `ω` of case (a) with single-row end windows, the row companion is the
two-copy diagram `F_R = Row₂ ∘_ω E` of `ph:rectangular-splice`, and the column companion is
`F_C = Col₂ ∘_ω E`.  Their closed words differ only at the two variable slots read by the second
cell of the outer: `X_{F_C}` has the extra row flag `S` and `Y_{F_C}` the extra column flag `Q`.
Hence `F_C` has the flag lists `(Q + X) ∪ X` and `(Q + Y) ∪ Y`, its Jacobi--Trudi matrix is the
block matrix `[[A, K_Q], [L, A]]` with a single nonzero entry `h_w` of `L`, and the determinant
expansion along that entry against the adjugate of `[[A, K_Q], [0, A]]` gives the identity.

The hypotheses `Xw E Q = 0` and `Yw E w = 0` at positive width say that no row flag of `E` sits
at `Q` and no column flag at `w`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

/-- The column companion `Col₂ ∘_ω E`. -/
def colCopy (ω : MarkedInner) : Diagram := ω.compose col2

theorem col2_connected : IsConnectedSkew col2 := by unfold col2; decide

theorem span_col2 : (span col2 : ℤ) = 2 := by
  have := span_eq_of_isConnectedSkew col2_connected
  have h1 : maxContent col2 = 0 := by decide
  have h2 : minContent col2 = -1 := by decide
  omega

theorem Xw_col2_zero : Xw col2 0 = 0 := Xw_zero _
theorem Xw_col2_one : Xw col2 1 = 1 := by decide
theorem Yw_col2_one : Yw col2 1 = 1 := by decide

section Words

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a) (hph : ω.HasPhases ω.width 0)
include hl hc hph

/-- The closed row word of a composite over an outer of span two. -/
theorem Xw_compose_two {D : Diagram} (hD : IsConnectedSkew D) (hs : (span D : ℤ) = 2) {k : ℤ}
    (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Xw (ω.compose D) k = if k % ω.period = ω.width then Xw D (k / ω.period)
      else Xw ω.E (natPos ω.period 2 k) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspF : (span (ω.compose D) : ℤ) = 2 * ω.period + ω.width := by
    rw [MarkedInner.span_compose hD hl, hs]
  by_cases hk : k % ω.period = ω.width
  · rw [if_pos hk]
    obtain ⟨j, hj0, hj2, rfl⟩ := port_index (by omega) hnar.2 h0 (by omega) hk
    have hp := hl.compose_ports hph hD j hj0 (by omega)
    rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq] at hp
    rw [hp.1]
    congr 1
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
      (by omega)]
    rw [zero_add]
  · rw [if_neg hk]
    have hf2 : 2 ≤ ω.period := by
      by_contra hf
      have : ω.period = 1 := by omega
      rw [this, Int.emod_one] at hk
      omega
    have hn := (hl.compose_native hph hf2 hD k h0 (by omega)).1
    rw [hc] at hn
    have hn' := hn (by simp only [holesB, Finset.mem_singleton]; exact hk)
    rw [hn', hs]

/-- The closed column word of a composite over an outer of span two. -/
theorem Yw_compose_two {D : Diagram} (hD : IsConnectedSkew D) (hs : (span D : ℤ) = 2) {k : ℤ}
    (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Yw (ω.compose D) k = if k % ω.period = 0 then Yw D (k / ω.period)
      else Yw ω.E (natPos ω.period 2 k) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspF : (span (ω.compose D) : ℤ) = 2 * ω.period + ω.width := by
    rw [MarkedInner.span_compose hD hl, hs]
  by_cases hk : k % ω.period = 0
  · rw [if_pos hk]
    obtain ⟨j, hj0, hj2, rfl⟩ := port_index (w := 0) le_rfl (by omega) h0 (by omega) hk
    have hp := hl.compose_ports hph hD j hj0 (by omega)
    rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq, add_zero] at hp
    rw [add_zero, hp.2]
    congr 1
    rw [Int.mul_ediv_cancel _ (by omega)]
  · rw [if_neg hk]
    have hf2 : 2 ≤ ω.period := by
      by_contra hf
      have : ω.period = 1 := by omega
      rw [this, Int.emod_one] at hk
      omega
    have hn := (hl.compose_native hph hf2 hD k h0 (by omega)).2
    rw [hc] at hn
    have hn' := hn (by simp only [holesA, Finset.mem_singleton]; exact hk)
    rw [hn', hs]

/-- The row word of the column companion: that of the row companion with the extra flag `S`. -/
theorem Xw_colCopy {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Xw (colCopy ω) k = if k = ω.period + ω.width then 1 else Xw (twoCopy ω) k := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  unfold colCopy twoCopy
  rw [Xw_compose_two hl hc hph col2_connected span_col2 h0 h1,
    Xw_compose_two hl hc hph row2_connected span_row2 h0 h1]
  by_cases hk : k % ω.period = ω.width
  · simp only [hk, if_true]
    obtain ⟨j, hj0, hj2, rfl⟩ := port_index (by omega) hnar.2 h0 (by omega) hk
    have hj : (j * ω.period + ω.width) / ω.period = j := by
      rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
        (by omega)]
      rw [zero_add]
    rw [hj]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [Xw_col2_zero, Xw_zero, if_neg (by nlinarith)]
    · rw [Xw_col2_one, Xw_row2_one, if_pos (by ring)]
    · have a := Xw_span (P := col2) (by rw [span_col2]; omega)
      have b := Xw_span (P := row2) (by rw [span_row2]; omega)
      rw [span_col2] at a
      rw [span_row2] at b
      rw [a, b, if_neg (by nlinarith)]
  · simp only [hk, if_false]
    rw [if_neg]
    intro h
    apply hk
    rw [h, Int.add_emod_left, Int.emod_eq_of_lt (by omega) hnar.2]

/-- The column word of the column companion: that of the row companion with the extra flag `Q`. -/
theorem Yw_colCopy {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Yw (colCopy ω) k = if k = ω.period then 1 else Yw (twoCopy ω) k := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  unfold colCopy twoCopy
  rw [Yw_compose_two hl hc hph col2_connected span_col2 h0 h1,
    Yw_compose_two hl hc hph row2_connected span_row2 h0 h1]
  by_cases hk : k % ω.period = 0
  · simp only [hk, if_true]
    obtain ⟨j, hj0, hj2, rfl⟩ := port_index (w := 0) le_rfl (by omega) h0 (by omega) hk
    have hj : (j * ω.period + 0) / ω.period = j := by
      rw [add_zero, Int.mul_ediv_cancel _ (by omega)]
    rw [hj]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [Yw_zero, Yw_zero, if_neg (by nlinarith)]
    · rw [Yw_col2_one, Yw_row2_one, if_pos (by ring)]
    · have a := Yw_span (P := col2) (by rw [span_col2]; omega)
      have b := Yw_span (P := row2) (by rw [span_row2]; omega)
      rw [span_col2] at a
      rw [span_row2] at b
      rw [a, b, if_neg (by nlinarith)]
  · simp only [hk, if_false]
    rw [if_neg]
    intro h
    apply hk
    rw [h, Int.emod_self]

end Words

end SkewRibbonRecognition
