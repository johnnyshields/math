/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinLowEnds.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinUAgree
import SkewRestorationClock.Strip.WordsDir
import SkewRestorationClock.Domino.RotateStrip

/-!
# The ends of the selection of a board from the agreement of the inputs below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their supports give the actual directed windows by the coframe coordinates."

The columns selected by the proper board of a profile in the positions `1 ≤ c < p` are the
support of `U` (`coeff_unitU_ne_zero_iff`) and the rows are the zeros of `V = 𝓗 U`
(`coeff_valueV_eq_zero_iff_properRow`).  So `UAgreeBelow p Q P` fixes the selections of the two
boards in the first window `[0, w]`, `w < p`.  In the last window `[m - w, m]` the selection is
that of the half-turn (`col_rotate_iff`, `row_rotate_iff`), whose input is the turned input
(`unitU_rotate`).  `lowEnds_of_uAgree` is the conclusion `Strip.LowEnds` for the proper board of a
profile `PH` against the strip `ω ∘ R`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

section Sel

variable {n n' : ℕ}

/-- `k` is a selected column of the proper board of `P`. -/
def ColAt (P : Profile n) (k : ℕ) : Prop := ∃ j : Fin n, ((Prof.properCol P j : Fin _) : ℕ) = k

/-- `k` is a selected row of the proper board of `P`. -/
def RowAt (P : Profile n) (k : ℕ) : Prop := ∃ j : Fin n, ((Prof.properRow P j : Fin _) : ℕ) = k

theorem mem_image_col (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properCol P) ↔ ColAt P x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ColAt]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj⟩

theorem mem_image_row (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properRow P) ↔ RowAt P x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, RowAt]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj⟩

theorem posSet_col (P : Profile n) (c : ℕ) :
    c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ ColAt P c := by
  constructor
  · rintro ⟨h, hc⟩
    exact (mem_image_col P ⟨c, h⟩).1 hc
  · intro h
    obtain ⟨j, hj⟩ := h
    have hlt : c < Prof.span P + 1 := hj ▸ (Prof.properCol P j).2
    exact ⟨hlt, (mem_image_col P ⟨c, hlt⟩).2 ⟨j, hj⟩⟩

theorem posSet_row (P : Profile n) (c : ℕ) :
    c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ RowAt P c := by
  constructor
  · rintro ⟨h, hc⟩
    exact (mem_image_row P ⟨c, h⟩).1 hc
  · intro h
    obtain ⟨j, hj⟩ := h
    have hlt : c < Prof.span P + 1 := hj ▸ (Prof.properRow P j).2
    exact ⟨hlt, (mem_image_row P ⟨c, hlt⟩).2 ⟨j, hj⟩⟩

theorem not_colAt_zero (P : Profile n) : ¬ ColAt P 0 := by
  rintro ⟨j, hj⟩
  exact Prof.properPadded_zero_notMem P
    ((mem_image_col P 0).2 ⟨j, hj⟩)

theorem not_rowAt_zero (P : Profile n) : ¬ RowAt P 0 := by
  rintro ⟨j, hj⟩
  have := P.xi_pos j.succ
  simp only [Prof.properRow, Prof.rowIdx] at hj
  omega

/-- The selected columns below `p` are those of the support of `U`. -/
theorem colAt_iff {Q : Profile n} {P : Profile n'} {p : ℕ}
    (h : ∀ k, k < p → coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) (hQ : k ≤ Prof.span Q) (hP : k ≤ Prof.span P) :
    ColAt Q k ↔ ColAt P k := by
  have u1 := Prof.coeff_unitU_ne_zero_iff Q (s := ⟨k, by omega⟩) hk1
  have u2 := Prof.coeff_unitU_ne_zero_iff P (s := ⟨k, by omega⟩) hk1
  have hu := h k hk
  have e1 : ColAt Q k ↔ coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
    rw [u1]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j, congrArg Fin.val hj⟩
  have e2 : ColAt P k ↔ coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
    rw [u2]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j, congrArg Fin.val hj⟩
  rw [e1, e2, hu]

/-- The selected rows below `p` are the zeros of `V = 𝓗 U`. -/
theorem rowAt_iff {Q : Profile n} {P : Profile n'} {p : ℕ}
    (h : ∀ k, k < p → coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p) (hQ : k < Prof.span Q) (hP : k < Prof.span P) :
    RowAt Q k ↔ RowAt P k := by
  have v1 := coeff_valueV_eq_zero_iff_properRow Q hk1 hQ
  have v2 := coeff_valueV_eq_zero_iff_properRow P hk1 hP
  have hv := coeff_valueV_congr h hk
  rw [RowAt, RowAt, ← v1, ← v2, hv]

/-- The selected columns at the end are the reflected selected rows of the half-turn. -/
theorem colAt_span_sub {P : Profile n} {k : ℕ} (hk : k ≤ Prof.span P) :
    ColAt P (Prof.span P - k) ↔ RowAt P.rotate k := by
  have := row_rotate_iff P k
  unfold ColAt RowAt
  simp only [Prof.properCol, Prof.colIdx, Prof.properRow, Prof.rowIdx]
  rw [this]
  have hs : Prof.span P = (P.xi 0).toNat := rfl
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by omega⟩

/-- The selected rows at the end are the reflected selected columns of the half-turn. -/
theorem rowAt_span_sub {P : Profile n} {k : ℕ} (hk : k ≤ Prof.span P) :
    RowAt P (Prof.span P - k) ↔ ColAt P.rotate k := by
  have := col_rotate_iff P k
  unfold ColAt RowAt
  simp only [Prof.properCol, Prof.colIdx, Prof.properRow, Prof.rowIdx]
  rw [this]
  have hs : Prof.span P = (P.xi 0).toNat := rfl
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by omega⟩

end Sel

/-- The conclusion of `lowEnds_of_uAgree` for a profile `Q` of span `N p + w`. -/
theorem lowEnds_aux {n n' : ℕ} (PH : Profile n) (Q : Profile n') {w p N : ℕ} (hwp : w < p)
    (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q) (hsQ : Prof.span Q = N * p + w)
    (hU : UAgreeBelow p PH Q) :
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
  have hF := hU.1
  have hFr : ∀ k, k < p → coeff k (unitU (Prof.span PH.rotate)
      (Prof.properPaddedInverse PH.rotate) jtSeries) =
      coeff k (unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries) := by
    intro k hk
    rw [unitU_rotate, unitU_rotate]
    exact hU.2 k hk
  have hsPr : Prof.span PH.rotate = Prof.span PH := span_rotate_eq PH
  have hsQr : Prof.span Q.rotate = Prof.span Q := span_rotate_eq Q
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · rw [posSet_col, posSet_col]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact iff_of_false (not_colAt_zero _) (not_colAt_zero _)
    · exact colAt_iff hF hc0 (by omega) (by omega) (by omega)
  · rw [posSet_row, posSet_row]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact iff_of_false (not_rowAt_zero _) (not_rowAt_zero _)
    · exact rowAt_iff hF hc0 (by omega) (by omega) (by omega)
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
      · exact rowAt_iff hFr h0 (by omega) (by omega) (by omega)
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
      · exact colAt_iff hFr h0 (by omega) (by omega) (by omega)

/-- **The proper board of a profile has the ends of a strip when the inputs agree below `p`.**
`UAgreeBelow p PH Q` for `Q` the profile of the composite `ω ∘ R` (equal forward and turned inputs
below `p`, `ω.width < p`) gives the first window `[0, w]` and the last window `[m - w, m]` of the
selection of the proper board of `PH` equal to those of the proper board of `ω ∘ R`
(`Strip.LowEnds`). -/
theorem lowEnds_of_uAgree {n : ℕ} (PH : Profile n) {ω : MarkedInner} {R : Diagram} {p : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hR : IsConnectedSkew R) (hwp : ω.width < p)
    (hwP : ω.width < Prof.span PH)
    (hwQ : ω.width < Prof.span (cellProfile (ω.compose R)).2)
    (hU : UAgreeBelow p PH (cellProfile (ω.compose R)).2) :
    LowEnds (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH))
      ω p R :=
  lowEnds_aux PH (cellProfile (ω.compose R)).2 hwp hwP hwQ
    (by rw [Domino.span_cellProfile (hω.isConnectedSkew_compose hR),
      Strip.span_compose_nat hω hp hR]) hU

end SkewRestorationClock.Windows
