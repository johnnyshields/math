/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinThinUniversal
import SkewRestorationClock.Operators.HeadsPairChart

/-!
# The corner at a thin head with port bits `(0, 0)` vanishes, for four marks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:ports`) and «An internal component spanning the head» (`lem:span-head`).

`thin_corner_zero_of_model`: for a proper legal chart `(D, ω)`, a thin head `j` of `D` and a model
composite of the same mark with the same port bits, thin at the port and with a cut inside its
window (`InnerCut`), the corner of the source at `j p` vanishes.

The models are the composites of `rowFive`, `rowInnerFour`, `markP4W2` over the outer
`(4, 3)/(1)` (span `5`, bits `(0, 0)` at the port `1`); for `pairMark` the model is `b20Partner`
(`thin_corner_zero_pairMark`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock Matrix PowerSeries

/-- **The corner of the source at a thin head vanishes when a model with the same port bits has a
cut inside its window.** -/
theorem thin_corner_zero_of_model {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile (n + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j) {A₂ : Diagram} {n₂ : ℕ}
    (P₂ : Profile n₂) {v₂ : ℤ × ℤ} (hA₂ : IsConnectedSkew A₂)
    (h₂ : P₂.cells = translate v₂ (χ.ω.compose A₂)) {j₂ : ℕ} (hj₂1 : 1 ≤ j₂)
    (hj₂M : j₂ < span A₂)
    (hport : wordX χ.D j = wordX A₂ j₂ ∧ wordY χ.D j = wordY A₂ j₂)
    (hH₂ : heightB P₂.cells (j₂ * p - 1) = 1) (hcut : InnerCut P₂ (j₂ * p) χ.ω.width) :
    blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp, -⟩ := hχ.span_data hF
  obtain ⟨t, ht⟩ := hF
  have h₁ : PF.cells = translate (t - u) (χ.ω.compose χ.D) := cells_eq_translate_of hFeq ht
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hper : χ.ω.period = p := hχ.2
  have hcut1 : InnerCut PF (j * p) χ.ω.width :=
    innerCut_transfer (ω := χ.ω) PF P₂ hω hper (by omega) hχ.1.1 hA₂ h₁ h₂ hj1 (by omega) hj₂1
      hj₂M hport hC hH₂ hcut
  have hspan : j * p + χ.ω.width ≤ Prof.span PF := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M' + 1 by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  exact corner_eq_zero_of_innerCut PF (Nat.mul_pos hj1 (by omega)) hspan hcut1

def hOuter : Diagram := skewOf [4, 3] [1]

theorem hOuter_connected : IsConnectedSkew hOuter := by decide +kernel
theorem hOuter_span : span hOuter = 5 := by decide +kernel

def mFive : Profile 1 where
  r := ![13, 13]
  g := ![5]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def mInner : Profile 1 where
  r := ![10, 10]
  g := ![4]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def mP4W2 : Profile 14 where
  r := ![2, 1, 2, 2, 1, 3, 3, 3, 3, 3, 2, 2, 1, 2, 2]
  g := ![0, 0, 1, 0, 0, 2, 1, 2, 2, 0, 1, 0, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem mFive_composite : normalize mFive.cells = normalize (rowFive.compose hOuter) := by
  decide +kernel
theorem mInner_composite : normalize mInner.cells = normalize (rowInnerFour.compose hOuter) := by
  decide +kernel
theorem mP4W2_composite : normalize mP4W2.cells = normalize (markP4W2.compose hOuter) := by
  decide +kernel

theorem mFive_h3 : heightB mFive.cells 3 = 1 := by decide +kernel
theorem mFive_h4 : heightB mFive.cells 4 = 1 := by decide +kernel
theorem mInner_h2 : heightB mInner.cells 2 = 1 := by decide +kernel
theorem mInner_h3 : heightB mInner.cells 3 = 1 := by decide +kernel
theorem mP4W2_h3 : heightB mP4W2.cells 3 = 1 := by decide +kernel
theorem mP4W2_h4 : heightB mP4W2.cells 4 = 1 := by decide +kernel

/-- **The corner at a thin head of a chart of `rowFive` over any outer with the bits `(0, 0)` at
the port vanishes.** -/
theorem thin_corner_zero_rowFive {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowFive) 4)
    (hF : (Chart.mk D rowFive).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 0 ∧ wordY D j = 0) :
    blk (Prof.properPaddedInverse PF) (j * 4) (j * 4) (1 + 1) 0 (Fin.last 1) = 0 := by
  have hw0 : rowFive.width = 1 := rowFive_width
  have hw : (Chart.mk D rowFive).ω.width = 1 := hw0
  obtain ⟨v₂, hv₂⟩ : ∃ v, mFive.cells = translate v (rowFive.compose hOuter) :=
    exists_translate_of_normalize_eq mFive_composite
  have b1 : wordX hOuter 1 = 0 := by decide +kernel
  have b2 : wordY hOuter 1 = 0 := by decide +kernel
  have := thin_corner_zero_of_model hχ hF PF u hFeq hM' hj1 hjM hth mFive hOuter_connected
    hv₂ (j₂ := 1) (by norm_num) (by rw [hOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by simpa using mFive_h3)
    (by rw [hw]; exact ⟨0, by omega, by simpa using mFive_h4⟩)
  rw [hw] at this
  exact this

/-- **The corner at a thin head of a chart of `rowInnerFour` over any outer with the bits `(0, 0)`
at the port vanishes.** -/
theorem thin_corner_zero_rowInnerFour {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowInnerFour) 3)
    (hF : (Chart.mk D rowInnerFour).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 0 ∧ wordY D j = 0) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (1 + 1) 0 (Fin.last 1) = 0 := by
  have hw0 : rowInnerFour.width = 1 := Probes.w4_width
  have hw : (Chart.mk D rowInnerFour).ω.width = 1 := hw0
  obtain ⟨v₂, hv₂⟩ : ∃ v, mInner.cells = translate v (rowInnerFour.compose hOuter) :=
    exists_translate_of_normalize_eq mInner_composite
  have b1 : wordX hOuter 1 = 0 := by decide +kernel
  have b2 : wordY hOuter 1 = 0 := by decide +kernel
  have := thin_corner_zero_of_model hχ hF PF u hFeq hM' hj1 hjM hth mInner hOuter_connected
    hv₂ (j₂ := 1) (by norm_num) (by rw [hOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by simpa using mInner_h2)
    (by rw [hw]; exact ⟨0, by omega, by simpa using mInner_h3⟩)
  rw [hw] at this
  exact this

/-- **The corner at a thin head of a chart of `markP4W2` over any outer with the bits `(0, 0)` at
the port vanishes.** -/
theorem thin_corner_zero_markP4W2 {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D markP4W2) 4)
    (hF : (Chart.mk D markP4W2).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 0 ∧ wordY D j = 0) :
    blk (Prof.properPaddedInverse PF) (j * 4) (j * 4) (2 + 1) 0 (Fin.last 2) = 0 := by
  have hw0 : markP4W2.width = 2 := by decide +kernel
  have hw : (Chart.mk D markP4W2).ω.width = 2 := hw0
  obtain ⟨v₂, hv₂⟩ : ∃ v, mP4W2.cells = translate v (markP4W2.compose hOuter) :=
    exists_translate_of_normalize_eq mP4W2_composite
  have b1 : wordX hOuter 1 = 0 := by decide +kernel
  have b2 : wordY hOuter 1 = 0 := by decide +kernel
  have := thin_corner_zero_of_model hχ hF PF u hFeq hM' hj1 hjM hth mP4W2 hOuter_connected
    hv₂ (j₂ := 1) (by norm_num) (by rw [hOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by simpa using mP4W2_h3)
    (by rw [hw]; exact ⟨0, by omega, by simpa using mP4W2_h4⟩)
  rw [hw] at this
  exact this

/-- **Both source corners at a thin head vanish when the port bits are `(0, 0)` at `j` and at
`span D - j`**, for a mark whose corner vanishes at the bits `(0, 0)`. -/
theorem sourceCorners_zero_of_zero {ω : MarkedInner} {p : ℕ}
    (hz : ∀ {D F : Diagram}, IsProperLegalOfPitch (Chart.mk D ω) p →
      (Chart.mk D ω).IsChartOf F → ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ),
      F = translate u PF.cells → ∀ {M' : ℕ}, span D = M' + 1 → ∀ {j : ℕ}, 1 ≤ j → j < M' + 1 →
      ThinAt D j → (wordX D j = 0 ∧ wordY D j = 0) →
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (ω.width + 1) 0 (Fin.last ω.width) = 0)
    {D F : Diagram} (hχ : IsProperLegalOfPitch (Chart.mk D ω) p)
    (hF : (Chart.mk D ω).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hb : wordX D j = 0 ∧ wordY D j = 0)
    (hb' : wordX D (M' + 1 - j) = 0 ∧ wordY D (M' + 1 - j) = 0) :
    blk (Prof.properPaddedInverse PF) (j * p) (j * p) (ω.width + 1) 0 (Fin.last ω.width) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (ω.width + 1) 0
        (Fin.last ω.width) = 0 := by
  have hth' : ThinAt D (M' + 1 - j) := by
    have := thinAt_symm (D := D) (by omega) hth
    rwa [show span D - j = M' + 1 - j by omega] at this
  obtain ⟨hsp0, -, -, -, -, -, -⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  have hsp : Prof.span PF = (M' + 1) * p + ω.width := hsp0
  have hmul : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hsum : (M' + 1 - j) * p + (ω.width + 1) + j * p = Prof.span PF + 1 := by
    rw [Nat.sub_mul]; omega
  refine ⟨hz hχ hF PF u hFeq hM' hj1 hjM hth hb, ?_⟩
  rw [corner_blk_antiT (a := (M' + 1 - j) * p) (a' := j * p) hsum]
  exact hz hχ hF PF u hFeq hM' (by omega) (by omega) hth' hb'

/-- **`NonribbonThinLower` for the chart of the outer `D` with parent `F`, width `w`, pitch `p`**:
both conclusions at every thin head, for every connected `H` with the Schur function of `F`. -/
def ThinLowerAt (D F : Diagram) (w p : ℕ) : Prop :=
  ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F → ∀ {r : ℕ} (PH : Profile (r + 1))
    (v : ℤ × ℤ), H = translate v PH.cells → ∀ {M' : ℕ}, span D = M' + 1 → ∀ j, 1 ≤ j →
    j < M' + 1 → ThinAt D j →
      EnterDeviationLower (m := Prof.span PH) (w := w) (s := j * p)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := w) (s := (M' + 1 - j) * p)
        (antiT (Prof.properPaddedInverse PH))

/-- **rowFive: every thin head with the bits `(1, 1)` at `j` or at `span D - j` is covered, all
mates.** -/
theorem thinLowerAt_of_V_rowFive {D F : Diagram} (hχ : IsProperLegalOfPitch (Chart.mk D rowFive) 4)
    (hF : (Chart.mk D rowFive).IsChartOf F)
    (hV : ∀ {M' j : ℕ}, span D = M' + 1 → 1 ≤ j → j < M' + 1 → ThinAt D j →
      (wordX D j = 1 ∧ wordY D j = 1) ∨ (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1)) :
    ThinLowerAt D F 1 4 :=
  fun H hH hS _ PH v hHeq _ hM' j hj1 hjM hth =>
    thinLower_V_rowFive hχ hF hM' hj1 hjM hth (hV hM' hj1 hjM hth) H hH hS PH v hHeq

/-- **rowFive, the residual**: at a thin head with the bits `(0, 0)` at `j` and at `span D - j`
both source corners at `j p` (plain and turned) vanish, so by `corner_pair_of_cuts` both mate
corners vanish (branch B). -/
theorem sourceCorners_zero_rowFive {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowFive) 4)
    (hF : (Chart.mk D rowFive).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hb : wordX D j = 0 ∧ wordY D j = 0)
    (hb' : wordX D (M' + 1 - j) = 0 ∧ wordY D (M' + 1 - j) = 0) :
    blk (Prof.properPaddedInverse PF) (j * 4) (j * 4) (1 + 1) 0 (Fin.last 1) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * 4) (j * 4) (1 + 1) 0
        (Fin.last 1) = 0 := by
  have hw : rowFive.width = 1 := rowFive_width
  have h := sourceCorners_zero_of_zero (ω := rowFive) (p := 4)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_zero_rowFive hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF PF u hFeq hM' hj1 hjM hth hb hb'
  rwa [hw] at h

/-- **rowInnerFour: every thin head with the bits `(1, 1)` at `j` or at `span D - j` is covered, all
mates.** -/
theorem thinLowerAt_of_V_rowInnerFour {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowInnerFour) 3)
    (hF : (Chart.mk D rowInnerFour).IsChartOf F)
    (hV : ∀ {M' j : ℕ}, span D = M' + 1 → 1 ≤ j → j < M' + 1 → ThinAt D j →
      (wordX D j = 1 ∧ wordY D j = 1) ∨ (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1)) :
    ThinLowerAt D F 1 3 :=
  fun H hH hS _ PH v hHeq _ hM' j hj1 hjM hth =>
    thinLower_V_rowInnerFour hχ hF hM' hj1 hjM hth (hV hM' hj1 hjM hth) H hH hS PH v hHeq

/-- **rowInnerFour, the residual**: at a thin head with the bits `(0, 0)` at `j` and at `span D - j`
both source corners at `j p` (plain and turned) vanish, so by `corner_pair_of_cuts` both mate
corners vanish (branch B). -/
theorem sourceCorners_zero_rowInnerFour {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowInnerFour) 3)
    (hF : (Chart.mk D rowInnerFour).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hb : wordX D j = 0 ∧ wordY D j = 0)
    (hb' : wordX D (M' + 1 - j) = 0 ∧ wordY D (M' + 1 - j) = 0) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (1 + 1) 0 (Fin.last 1) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * 3) (j * 3) (1 + 1) 0
        (Fin.last 1) = 0 := by
  have hw : rowInnerFour.width = 1 := Probes.w4_width
  have h := sourceCorners_zero_of_zero (ω := rowInnerFour) (p := 3)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_zero_rowInnerFour hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF PF u hFeq hM' hj1 hjM hth hb hb'
  rwa [hw] at h

/-- **markP4W2: every thin head with the bits `(1, 1)` at `j` or at `span D - j` is covered, all
mates.** -/
theorem thinLowerAt_of_V_markP4W2 {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D markP4W2) 4)
    (hF : (Chart.mk D markP4W2).IsChartOf F)
    (hV : ∀ {M' j : ℕ}, span D = M' + 1 → 1 ≤ j → j < M' + 1 → ThinAt D j →
      (wordX D j = 1 ∧ wordY D j = 1) ∨ (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1)) :
    ThinLowerAt D F 2 4 :=
  fun H hH hS _ PH v hHeq _ hM' j hj1 hjM hth =>
    thinLower_V_markP4W2 hχ hF hM' hj1 hjM hth (hV hM' hj1 hjM hth) H hH hS PH v hHeq

/-- **markP4W2, the residual**: at a thin head with the bits `(0, 0)` at `j` and at `span D - j`
both source corners at `j p` (plain and turned) vanish, so by `corner_pair_of_cuts` both mate
corners vanish (branch B). -/
theorem sourceCorners_zero_markP4W2 {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D markP4W2) 4)
    (hF : (Chart.mk D markP4W2).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hb : wordX D j = 0 ∧ wordY D j = 0)
    (hb' : wordX D (M' + 1 - j) = 0 ∧ wordY D (M' + 1 - j) = 0) :
    blk (Prof.properPaddedInverse PF) (j * 4) (j * 4) (2 + 1) 0 (Fin.last 2) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * 4) (j * 4) (2 + 1) 0
        (Fin.last 2) = 0 := by
  have hw : markP4W2.width = 2 := by decide +kernel
  have h := sourceCorners_zero_of_zero (ω := markP4W2) (p := 4)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_zero_markP4W2 hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF PF u hFeq hM' hj1 hjM hth hb hb'
  rwa [hw] at h

/-- **pairMark: every thin head with the bits `(1, 1)` at `j` or at `span D - j` is covered, all
mates.** -/
theorem thinLowerAt_of_V_pairMark {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D pairMark) 3)
    (hF : (Chart.mk D pairMark).IsChartOf F)
    (hV : ∀ {M' j : ℕ}, span D = M' + 1 → 1 ≤ j → j < M' + 1 → ThinAt D j →
      (wordX D j = 1 ∧ wordY D j = 1) ∨ (wordX D (M' + 1 - j) = 1 ∧ wordY D (M' + 1 - j) = 1)) :
    ThinLowerAt D F 2 3 :=
  fun H hH hS _ PH v hHeq _ hM' j hj1 hjM hth =>
    thinLower_V_pairMark hχ hF hM' hj1 hjM hth (hV hM' hj1 hjM hth) H hH hS PH v hHeq

/-- **pairMark, the residual**: at a thin head with the bits `(0, 0)` at `j` and at `span D - j`
both source corners at `j p` (plain and turned) vanish, so by `corner_pair_of_cuts` both mate
corners vanish (branch B). -/
theorem sourceCorners_zero_pairMark {D F : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D pairMark) 3)
    (hF : (Chart.mk D pairMark).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' j : ℕ} (hM' : span D = M' + 1) (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hb : wordX D j = 0 ∧ wordY D j = 0)
    (hb' : wordX D (M' + 1 - j) = 0 ∧ wordY D (M' + 1 - j) = 0) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * 3) (j * 3) (2 + 1) 0
        (Fin.last 2) = 0 := by
  have hw : pairMark.width = 2 := pairMark_width
  have h := sourceCorners_zero_of_zero (ω := pairMark) (p := 3)
    (fun {D'} {F'} hχ' hF' {n} PF u hFeq {M''} hM'' {j'} hj1' hjM' hth' hb => by
      rw [hw]
      exact thin_corner_zero_pairMark hχ' hF' PF u hFeq hM'' hj1' hjM' hth' hb)
    hχ hF PF u hFeq hM' hj1 hjM hth hb hb'
  rwa [hw] at h

end SkewRestorationClock.Windows
