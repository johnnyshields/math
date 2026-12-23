/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinThinPorts
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Probes.NonribbonHeads

/-!
# `NonribbonThinLower` at the thin heads of every chart of four marks, all outers, all mates

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`lem:span-head`) and «The end inclusions for ribbon outers» (`lem:enter`).

`thin_bits_cases`: at a thin head `j` of a connected outer the port bits are `(0, 0)` or `(1, 1)`.
`thinAt_symm`: `ThinAt D j` gives `ThinAt D (span D - j)`.

`thinLower_of_either_corner`: for a chart `χ` of positive width, a thin head `j`, and every
connected `H` with the Schur function of the parent, `NonribbonThinLower` at `j` holds as soon as
the plain source corner at `j p` or at `(M' + 1 - j) p` is nonzero.

`thinLower_V_rowFive`, `thinLower_V_rowInnerFour`, `thinLower_V_markP4W2`, `thinLower_V_pairMark`:
for every proper legal chart `(D, ω)` of the mark and every thin head `j` of `D` with the port bits
`(1, 1)` at `j` or at `span D - j`, the two conclusions of `NonribbonThinLower` hold for every
connected `H` with the Schur function of the parent.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock Matrix PowerSeries

/-- **The port bits at a thin head are `(0, 0)` or `(1, 1)`.** -/
theorem thin_bits_cases {D : Diagram} (hD : IsConnectedSkew D) {j : ℕ} (hj1 : 1 ≤ j)
    (hth : ThinAt D j) :
    (wordX D j = 0 ∧ wordY D j = 0) ∨ (wordX D j = 1 ∧ wordY D j = 1) := by
  obtain ⟨h1, h2, -, -⟩ := hth
  have hs := Strip.heightB_succ D (j - 1)
  rw [show j - 1 + 1 = j by omega] at hs
  obtain ⟨hx, hy⟩ := Ribbon.word_binary hD j
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · exfalso; rw [hx, hy, h1] at hs; omega
  · exfalso; rw [hx, hy, h1] at hs; omega
  · exact Or.inr ⟨hx, hy⟩

/-- **A thin head `j` gives the thin head `span D - j`.** -/
theorem thinAt_symm {D : Diagram} {j : ℕ} (hj : j ≤ span D) (hth : ThinAt D j) :
    ThinAt D (span D - j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hth
  unfold ThinAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show span D - j - 1 = span D - j - 1 from rfl]; exact h4
  · exact h3
  · rw [show span D - (span D - j) = j by omega]; exact h2
  · rw [show span D - (span D - j) - 1 = j - 1 by omega]; exact h1

/-- **`NonribbonThinLower` at a thin head whose source corner is nonzero at `j p` or at
`(M' + 1 - j) p`**, for every connected `H` with the Schur function of the parent. -/
theorem thinLower_of_either_corner {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hw0 : 0 < χ.ω.width) {M' j : ℕ}
    (hM' : span χ.D = M' + 1) (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j)
    (hcorn : ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 ∨
      blk (Prof.properPaddedInverse PF) ((M' + 1 - j) * p) ((M' + 1 - j) * p)
        (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0)
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := j * p)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := (M' + 1 - j) * p)
        (antiT (Prof.properPaddedInverse PH)) := by
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  obtain ⟨hsp, -, -, -, -, -, -⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  have hmul : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hsum : j * p + (χ.ω.width + 1) + (M' + 1 - j) * p = Prof.span PF + 1 := by
    rw [Nat.sub_mul]; omega
  rcases hcorn PF u hFeq with hx | hx
  · exact Domino.thinLower_of_source_corners hχ hF PF u hFeq PH hSch hM' hj1 hjM hth hw0 (Or.inl hx)
  · refine Domino.thinLower_of_source_corners hχ hF PF u hFeq PH hSch hM' hj1 hjM hth hw0
      (Or.inr ?_)
    have hsum' : (M' + 1 - j) * p + (χ.ω.width + 1) + j * p = Prof.span PF + 1 := by omega
    rw [corner_blk_antiT hsum']
    exact hx

/-- **The thin heads with port bits `(1, 1)` at `j` or at `span D - j`, for a mark whose corner
is nonzero at the port bits `(1, 1)`.** -/
theorem thinLower_V_of_corner {ω : MarkedInner} {p : ℕ} (hw0 : 0 < ω.width)
    (hc : ∀ {D F : Diagram}, IsProperLegalOfPitch (Chart.mk D ω) p →
      (Chart.mk D ω).IsChartOf F → ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ),
      F = translate u PF.cells → ∀ {M' : ℕ}, span D = M' + 1 → ∀ {j : ℕ}, 1 ≤ j → j < M' + 1 →
      ThinAt D j → (wordX D j = 1 ∧ wordY D j = 1) →
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (ω.width + 1) 0 (Fin.last ω.width) ≠ 0)
    {D F : Diagram} (hχ : IsProperLegalOfPitch (Chart.mk D ω) p)
    (hF : (Chart.mk D ω).IsChartOf F) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : (wordX D j = 1 ∧ wordY D j = 1) ∨
      (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1))
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := ω.width) (s := j * p)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := ω.width) (s := (M' + 1 - j) * p)
        (antiT (Prof.properPaddedInverse PH)) := by
  have hth' : ThinAt D (M' + 1 - j) := by
    have := thinAt_symm (D := D) (by omega) hth
    rwa [show span D - j = M' + 1 - j by omega] at this
  exact thinLower_of_either_corner (χ := Chart.mk D ω) hχ hF hw0 hM' hj1 hjM hth
    (fun PF u hFeq => by
      rcases hbits with hb | hb
      · exact Or.inl (hc hχ hF PF u hFeq hM' hj1 hjM hth hb)
      · exact Or.inr (hc hχ hF PF u hFeq hM' (by omega) (by omega) hth' hb))
    H hH hS PH v hHeq

theorem thinLower_V_rowFive {D F : Diagram} (hχ : IsProperLegalOfPitch (Chart.mk D rowFive) 4)
    (hF : (Chart.mk D rowFive).IsChartOf F) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : (wordX D j = 1 ∧ wordY D j = 1) ∨
      (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1))
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := 1) (s := j * 4)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := 1) (s := (M' + 1 - j) * 4)
        (antiT (Prof.properPaddedInverse PH)) :=
  thinLower_V_of_corner (ω := rowFive) (p := 4) (by rw [rowFive_width]; norm_num)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [rowFive_width]
      exact thin_corner_rowFive hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF hM' hj1 hjM hth hbits H hH hS PH v hHeq |> fun h => by rwa [rowFive_width] at h

theorem thinLower_V_rowInnerFour {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowInnerFour) 3)
    (hF : (Chart.mk D rowInnerFour).IsChartOf F) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : (wordX D j = 1 ∧ wordY D j = 1) ∨
      (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1))
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := 1) (s := j * 3)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := 1) (s := (M' + 1 - j) * 3)
        (antiT (Prof.properPaddedInverse PH)) := by
  have hw : rowInnerFour.width = 1 := Probes.w4_width
  have h := thinLower_V_of_corner (ω := rowInnerFour) (p := 3) (by rw [hw]; norm_num)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_rowInnerFour hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF hM' hj1 hjM hth hbits H hH hS PH v hHeq
  rwa [hw] at h

theorem thinLower_V_markP4W2 {D F : Diagram} (hχ : IsProperLegalOfPitch (Chart.mk D markP4W2) 4)
    (hF : (Chart.mk D markP4W2).IsChartOf F) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : (wordX D j = 1 ∧ wordY D j = 1) ∨
      (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1))
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := 2) (s := j * 4)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := 2) (s := (M' + 1 - j) * 4)
        (antiT (Prof.properPaddedInverse PH)) := by
  have hw : markP4W2.width = 2 := by decide +kernel
  have h := thinLower_V_of_corner (ω := markP4W2) (p := 4) (by rw [hw]; norm_num)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_markP4W2 hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF hM' hj1 hjM hth hbits H hH hS PH v hHeq
  rwa [hw] at h

theorem thinLower_V_pairMark {D F : Diagram} (hχ : IsProperLegalOfPitch (Chart.mk D pairMark) 3)
    (hF : (Chart.mk D pairMark).IsChartOf F) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : (wordX D j = 1 ∧ wordY D j = 1) ∨
      (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1))
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := 2) (s := j * 3)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := 2) (s := (M' + 1 - j) * 3)
        (antiT (Prof.properPaddedInverse PH)) := by
  have hw : pairMark.width = 2 := pairMark_width
  have h := thinLower_V_of_corner (ω := pairMark) (p := 3) (by rw [hw]; norm_num)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_pairMark hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF hM' hj1 hjM hth hbits H hH hS PH v hHeq
  rwa [hw] at h

end SkewRestorationClock.Windows
