/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ProfilePresentation.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Statements.Setting
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Operators.WordLink

/-!
# Profile presentations of connected diagrams with at least two rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:private-return`):
the diagrams `F` and `H` of the statement are translates of the cell diagram of a profile with more than one
row.

`exists_profile_succ`: a connected skew diagram with at least two rows is a translate of the cell diagram of a
`Profile (m + 1)`.  `heightB_profile_zero`: a diagram with one row (`Profile 0`) has height one at every
position below its span.  `index_pos_of_chart`: a diagram with a proper legal chart of nonribbon outer has more
than one row, since the composite has height other than one at `j p + w` when the outer does at `j`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

/-- **A connected skew diagram with at least two rows is a translate of the cells of a `Profile (m + 1)`.** -/
theorem exists_profile_succ {D : Diagram} (hD : IsConnectedSkew D) (h : 2 ≤ numRows D) :
    ∃ (m : ℕ) (P : Profile (m + 1)) (v : ℤ × ℤ), D = translate v P.cells := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  generalize cellProfile D = c at hv
  obtain ⟨n, P⟩ := c
  have hr : numRows D = n + 1 := by rw [hv]; exact numRows_translate_cells P v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨m, P, v, hv⟩

/-- **A row has height one at every position below its span.** -/
theorem heightB_profile_zero (P : Profile 0) {j : ℕ} (hj : j < Prof.span P) :
    heightB P.cells j = 1 := by
  refine heightB_row P.isConnectedSkew_cells (N := Prof.span P) Prof.span_cells ?_ hj
  intro i hi1 _
  rw [Prof.wordY_cells, if_neg]
  rintro ⟨k, hk⟩
  have : k = Fin.last 0 := Fin.ext (by have := k.2; omega)
  subst this
  rw [P.zeta_last] at hk
  omega

/-- **A diagram with a proper legal chart of nonribbon outer has more than one row**: no one-row profile
presents it. -/
theorem index_pos_of_chart {p : ℕ} {F : Diagram} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) {n : ℕ} (P : Profile n) {v : ℤ × ℤ}
    (hv : F = translate v P.cells) : 1 ≤ n := by
  by_contra hn
  obtain rfl : n = 0 := by omega
  obtain ⟨hspF, -, -, hp2, hwp⟩ := hχ.span_data hF
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hχ.2]; rfl
  have hDc : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨j, hj, hne⟩ : ∃ j, j < span χ.D ∧ heightB χ.D j ≠ 1 := by
    by_contra hall
    push_neg at hall
    exact hD ⟨hDc, hall⟩
  obtain ⟨t, ht⟩ := hF
  have hC := hω.isConnectedSkew_compose hDc
  have hsp := span_compose_nat hω hωp hDc
  have hwj : χ.ω.width < p := hwp
  have hjp : (j + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p hj
  have e : (j + 1) * p = j * p + p := by ring
  have hk : j * p + χ.ω.width < span (χ.ω.compose χ.D) := by omega
  have h1 : heightB (χ.ω.compose χ.D) (j * p + χ.ω.width) = heightB χ.D j :=
    heightB_compose_head hω hωp hp2 hDc hj
  have h2 : heightB F (j * p + χ.ω.width) = heightB (χ.ω.compose χ.D) (j * p + χ.ω.width) := by
    rw [ht]; exact heightB_translate hC t hk.le
  have hspP : span P.cells = span F := by rw [hv, SkewGluing.span_translate]
  have h3 : heightB F (j * p + χ.ω.width) = heightB P.cells (j * p + χ.ω.width) := by
    rw [hv]; exact heightB_translate P.isConnectedSkew_cells v (by omega)
  have h4 : heightB P.cells (j * p + χ.ω.width) = 1 := by
    apply heightB_profile_zero P
    have hPs : Prof.span P = span F := Prof.span_cells.symm.trans hspP
    omega
  exact hne (by rw [← h1, ← h2, h3, h4])

/-- **A diagram with a proper legal chart of nonribbon outer is a translate of the cells of a
`Profile (m + 1)`.** -/
theorem exists_profile_succ_of_chart {p : ℕ} {F : Diagram} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) :
    ∃ (m : ℕ) (P : Profile (m + 1)) (v : ℤ × ℤ), F = translate v P.cells := by
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  obtain ⟨v, hv⟩ := hFc.exists_translate_cells
  generalize cellProfile F = c at hv
  obtain ⟨n, P⟩ := c
  have := index_pos_of_chart hχ hF hD P hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨m, P, v, hv⟩

end SkewRestorationClock.Grid
