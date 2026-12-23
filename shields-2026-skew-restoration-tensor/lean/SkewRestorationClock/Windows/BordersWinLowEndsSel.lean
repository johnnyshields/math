/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinLowEndsSel.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinLowEnds

/-!
# The ends of the selection of a board from the words of its first windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their supports give the actual directed windows by the coframe coordinates."

`lowEnds_sel` is `lowEnds_of_uAgree` with the hypothesis `UAgreeBelow` replaced by what it is used
for: the selected columns and rows of the first `w + 1` positions of the proper boards of the two
profiles agree, and so do those of their half-turns.  These are statements about the words of the
diagrams (`wordY`: the selected columns, `wordX`: the selected rows), not about the coefficients
of the inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

/-- **The ends of the selection** from the agreement of the selected columns and rows of the first
windows of the two boards and of their half-turns. -/
theorem lowEnds_sel {n n' : ℕ} (PH : Profile n) (Q : Profile n') {w N p : ℕ} (hCol : ∀ k, 1 ≤ k → k ≤ w → (ColAt PH k ↔ ColAt Q k))
    (hRow : ∀ k, 1 ≤ k → k ≤ w → (RowAt PH k ↔ RowAt Q k))
    (hColR : ∀ k, 1 ≤ k → k ≤ w → (ColAt PH.rotate k ↔ ColAt Q.rotate k))
    (hRowR : ∀ k, 1 ≤ k → k ≤ w → (RowAt PH.rotate k ↔ RowAt Q.rotate k))
    (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q) (hsQ : Prof.span Q = N * p + w)
    :
    (∀ c < w + 1, c ∈ posSet (Finset.univ.image (Prof.properCol PH)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properCol Q))) ∧
      (∀ c < w + 1, c ∈ posSet (Finset.univ.image (Prof.properRow PH)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properRow Q))) ∧
      ∃ (h₁ : (Prof.span PH - w) + (w + 1) ≤ Prof.span PH + 1)
        (h₂ : N * p + (w + 1) ≤ Prof.span Q + 1),
        winSel (Prof.span PH - w) w h₁ (Finset.univ.image (Prof.properCol PH)) =
          winSel (N * p) w h₂ (Finset.univ.image (Prof.properCol Q)) ∧
        winSel (Prof.span PH - w) w h₁ (Finset.univ.image (Prof.properRow PH)) =
          winSel (N * p) w h₂ (Finset.univ.image (Prof.properRow Q)) := by
  have hsPr : Prof.span PH.rotate = Prof.span PH := span_rotate_eq PH
  have hsQr : Prof.span Q.rotate = Prof.span Q := span_rotate_eq Q
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · rw [posSet_col, posSet_col]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
    · exact hCol c hc0 (by omega)
  · rw [posSet_row, posSet_row]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
    · exact hRow c hc0 (by omega)
  · have h₁ : (Prof.span PH - w) + (w + 1) ≤ Prof.span PH + 1 := by omega
    have h₂ : N * p + (w + 1) ≤ Prof.span Q + 1 := by omega
    refine ⟨h₁, h₂, ?_, ?_⟩
    · ext j
      simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_image_col, mem_image_col]
      have hj := j.2
      have e1 : Prof.span PH - w + (j : ℕ) = Prof.span PH - (w - j) := by omega
      have e2 : N * p + (j : ℕ) = Prof.span Q - (w - j) := by omega
      simp only [winEmb]
      rw [e1, e2, colAt_span_sub (by omega), colAt_span_sub (by omega)]
      rcases Nat.eq_zero_or_pos (w - j) with h0 | h0
      · rw [h0]; exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
      · exact hRowR _ h0 (by omega)
    · ext j
      simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_image_row, mem_image_row]
      have hj := j.2
      have e1 : Prof.span PH - w + (j : ℕ) = Prof.span PH - (w - j) := by omega
      have e2 : N * p + (j : ℕ) = Prof.span Q - (w - j) := by omega
      simp only [winEmb]
      rw [e1, e2, rowAt_span_sub (by omega), rowAt_span_sub (by omega)]
      rcases Nat.eq_zero_or_pos (w - j) with h0 | h0
      · rw [h0]; exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
      · exact hColR _ h0 (by omega)


/-- **`Strip.LowEnds` for the proper board of `PH` from the words of the first windows.** -/
theorem lowEnds_of_selection {n : ℕ} (PH : Profile n) {ω : MarkedInner} {R : Diagram} {p : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hR : IsConnectedSkew R)
    (hwP : ω.width < Prof.span PH)
    (hwQ : ω.width < Prof.span (cellProfile (ω.compose R)).2)
    (hCol : ∀ k, 1 ≤ k → k ≤ ω.width →
      (ColAt PH k ↔ ColAt (cellProfile (ω.compose R)).2 k))
    (hRow : ∀ k, 1 ≤ k → k ≤ ω.width →
      (RowAt PH k ↔ RowAt (cellProfile (ω.compose R)).2 k))
    (hColR : ∀ k, 1 ≤ k → k ≤ ω.width →
      (ColAt PH.rotate k ↔ ColAt (cellProfile (ω.compose R)).2.rotate k))
    (hRowR : ∀ k, 1 ≤ k → k ≤ ω.width →
      (RowAt PH.rotate k ↔ RowAt (cellProfile (ω.compose R)).2.rotate k)) :
    LowEnds (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH))
      ω p R :=
  lowEnds_sel PH (cellProfile (ω.compose R)).2 hCol hRow hColR hRowR hwP hwQ
    (by rw [Domino.span_cellProfile (hω.isConnectedSkew_compose hR),
      Strip.span_compose_nat hω hp hR])

end SkewRestorationClock.Windows
