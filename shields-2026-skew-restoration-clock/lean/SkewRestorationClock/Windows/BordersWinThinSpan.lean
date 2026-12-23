/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinSpanWindow
import SkewRestorationClock.Windows.BordersWinThinUniversal
import SkewRestorationClock.Windows.BordersWinThinZero

/-!
# At a thin head the corner is nonzero exactly when no height inside the window is `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`lem:span-head`).

`thin_corner_iff_noInnerCut`: for a proper legal chart `(D, ω)` of positive width and a thin head
`j`, the corner of the source at `j p` is nonzero iff `InnerCut PF (j p) w` fails: the head spans
iff the window has no cut inside (`lem:span-head`: "a cut head spans if it has a positive component
from `0` to `w`").

`thin_corner_of_noInnerCut_model`: if a model composite of the same mark with the same port bits,
thin at its port, has no height `1` in its window, the source corner is nonzero.  Unlike
`thin_corner_of_model` it needs no flag pattern, so it covers the marks whose window pattern is a
positive component with more than one column (`chartFigureInner`: pattern `(110, 011)`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock Matrix PowerSeries

/-- **The corner of the source at a thin head is nonzero iff the window has no inner cut.** -/
theorem thin_corner_iff_noInnerCut {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile (n + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j) (hw0 : 0 < χ.ω.width) :
    blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 ↔ ¬ InnerCut PF (j * p) χ.ω.width := by
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp, -⟩ := hχ.span_data hF
  have hmul : (j + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  rw [Nat.add_mul, one_mul] at hmul
  exact corner_ne_zero_iff_noInnerCut PF (Nat.mul_pos hj1 (by omega)) hw0 (by omega)
    (by simpa using hC) hD

/-- **The corner at a thin head from a model composite with no inner cut.** -/
theorem thin_corner_of_noInnerCut_model {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile (n + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j) (hw0 : 0 < χ.ω.width)
    {A₂ : Diagram} {n₂ : ℕ} (P₂ : Profile n₂) {v₂ : ℤ × ℤ} (hA₂ : IsConnectedSkew A₂)
    (h₂ : P₂.cells = translate v₂ (χ.ω.compose A₂)) {j₂ : ℕ} (hj₂1 : 1 ≤ j₂)
    (hj₂M : j₂ < span A₂)
    (hport : wordX χ.D j = wordX A₂ j₂ ∧ wordY χ.D j = wordY A₂ j₂)
    (hH₂ : heightB P₂.cells (j₂ * p - 1) = 1) (hno : ¬ InnerCut P₂ (j₂ * p) χ.ω.width) :
    blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) ≠ 0 := by
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp, -⟩ := hχ.span_data hF
  obtain ⟨t, ht⟩ := hF
  have h₁ : PF.cells = translate (t - u) (χ.ω.compose χ.D) := cells_eq_translate_of hFeq ht
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hper : χ.ω.period = p := hχ.2
  rw [thin_corner_iff_noInnerCut hχ ⟨t, ht⟩ PF u hFeq hM' hj1 hjM hth hw0]
  intro hcut
  exact hno (innerCut_transfer (ω := χ.ω) P₂ PF hω hper (by omega) hA₂ hχ.1.1 h₂ h₁ hj₂1 hj₂M
    hj1 (by omega) ⟨hport.1.symm, hport.2.symm⟩ hH₂ (by simpa using hC) hcut)

/-- The composite of `chartFigureInner` over `thinOuter`. -/
def thinCompFig : Profile 9 where
  r := ![2, 3, 2, 4, 4, 4, 3, 2, 3, 1]
  g := ![1, 1, 1, 2, 3, 1, 1, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem thinCompFig_composite :
    normalize thinCompFig.cells = normalize (chartFigureInner.compose thinOuter) := by
  decide +kernel

theorem thinCompFig_h2 : heightB thinCompFig.cells 2 = 1 := by decide +kernel
theorem thinCompFig_h3 : heightB thinCompFig.cells 3 ≠ 1 := by decide +kernel
theorem thinCompFig_h4 : heightB thinCompFig.cells 4 ≠ 1 := by decide +kernel

theorem thinCompFig_noInnerCut : ¬ InnerCut thinCompFig (1 * 3) 2 := by
  rintro ⟨r, hr, hh⟩
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl
  · exact thinCompFig_h3 (by simpa using hh)
  · exact thinCompFig_h4 (by simpa using hh)

/-- **The corner at a thin head of a chart of `chartFigureInner` over any outer with the bits
`(1, 1)` at the port is nonzero**: the window pattern `(110, 011)` is a positive component. -/
theorem thin_corner_chartFig {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D chartFigureInner) 3)
    (hF : (Chart.mk D chartFigureInner).IsChartOf F) {n : ℕ} (PF : Profile (n + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : wordX D j = 1 ∧ wordY D j = 1) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  have hw0 : chartFigureInner.width = 2 := by decide +kernel
  have hw : (Chart.mk D chartFigureInner).ω.width = 2 := hw0
  obtain ⟨v₂, hv₂⟩ : ∃ v, thinCompFig.cells = translate v (chartFigureInner.compose thinOuter) :=
    exists_translate_of_normalize_eq thinCompFig_composite
  have b1 : wordX thinOuter 1 = 1 := by decide +kernel
  have b2 : wordY thinOuter 1 = 1 := by decide +kernel
  have := thin_corner_of_noInnerCut_model hχ hF PF u hFeq hM' hj1 hjM hth (by rw [hw]; norm_num)
    thinCompFig thinOuter_connected hv₂ (j₂ := 1) (by norm_num)
    (by rw [thinOuter_span]; norm_num) ⟨hbits.1.trans b1.symm, hbits.2.trans b2.symm⟩
    (by simpa using thinCompFig_h2) (by rw [hw]; exact thinCompFig_noInnerCut)
  rw [hw] at this
  exact this

/-- The composite of `chartFigureInner` over `(4, 3)/(1)`, the horizontal step at the port `1`. -/
def mFig : Profile 7 where
  r := ![2, 4, 4, 4, 4, 4, 3, 1]
  g := ![1, 1, 2, 3, 1, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem mFig_composite :
    normalize mFig.cells = normalize (chartFigureInner.compose hOuter) := by decide +kernel

theorem mFig_h2 : heightB mFig.cells 2 = 1 := by decide +kernel
theorem mFig_h4 : heightB mFig.cells 4 = 1 := by decide +kernel

/-- **The corner at a thin head of a chart of `chartFigureInner` over any outer with the bits
`(0, 0)` at the port vanishes.** -/
theorem thin_corner_zero_chartFig {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D chartFigureInner) 3)
    (hF : (Chart.mk D chartFigureInner).IsChartOf F) {n : ℕ} (PF : Profile (n + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : wordX D j = 0 ∧ wordY D j = 0) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  have hw0 : chartFigureInner.width = 2 := by decide +kernel
  have hw : (Chart.mk D chartFigureInner).ω.width = 2 := hw0
  obtain ⟨v₂, hv₂⟩ : ∃ v, mFig.cells = translate v (chartFigureInner.compose hOuter) :=
    exists_translate_of_normalize_eq mFig_composite
  have b1 : wordX hOuter 1 = 0 := by decide +kernel
  have b2 : wordY hOuter 1 = 0 := by decide +kernel
  have := thin_corner_zero_of_model hχ hF PF u hFeq hM' hj1 hjM hth mFig hOuter_connected
    hv₂ (j₂ := 1) (by norm_num) (by rw [hOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by simpa using mFig_h2)
    (by rw [hw]; exact ⟨1, by omega, by simpa using mFig_h4⟩)
  rw [hw] at this
  exact this

theorem thinLower_V_chartFig {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D chartFigureInner) 3)
    (hF : (Chart.mk D chartFigureInner).IsChartOf F) {M' j : ℕ} (hM' : span D = M' + 1)
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt D j)
    (hbits : (wordX D j = 1 ∧ wordY D j = 1) ∨
      (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1))
    (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    EnterDeviationLower (m := Prof.span PH) (w := 2) (s := j * 3)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := 2) (s := (M' + 1 - j) * 3)
        (antiT (Prof.properPaddedInverse PH)) := by
  have hw : chartFigureInner.width = 2 := by decide +kernel
  have h := thinLower_V_of_corner (ω := chartFigureInner) (p := 3) (by rw [hw]; norm_num)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_chartFig hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF hM' hj1 hjM hth hbits H hH hS PH v hHeq
  rwa [hw] at h

theorem sourceCorners_zero_chartFig {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D chartFigureInner) 3)
    (hF : (Chart.mk D chartFigureInner).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hb : wordX D j = 0 ∧ wordY D j = 0)
    (hb' : wordX D (M' + 1 - j) = 0 ∧ wordY D (M' + 1 - j) = 0) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  have hw : chartFigureInner.width = 2 := by decide +kernel
  have h := sourceCorners_zero_of_zero (ω := chartFigureInner) (p := 3)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_zero_chartFig hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF PF u hFeq hM' hj1 hjM hth hb hb'
  rwa [hw] at h

end SkewRestorationClock.Windows
