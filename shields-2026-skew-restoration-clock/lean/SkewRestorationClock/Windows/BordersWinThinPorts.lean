/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinSeamFlags
import SkewRestorationClock.Windows.BordersWinThinChart3
import SkewRestorationClock.Windows.BordersWinThinChart2
import SkewRestorationClock.Windows.BordersWinL2Pair
import SkewRestorationClock.Windows.BordersWinB20Flags

/-!
# The corner at a thin head depends only on the mark and the port bits

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:ports`) and «An internal component spanning the head» (`lem:span-head`).

`thin_corner_of_model`: for a proper legal chart `(D, ω)` of pitch `p ≥ 2` and width `w > 0`, a thin
head `j` of `D` and a model composite `ω ∘ A₂` (a profile `P₂`, a port `j₂`) with the same bits
`(x, y)` at the port and `WindowFlags` at its window, the corner of the source at `j p` is nonzero.
The cuts come from the heights at the thin head (`thin_heights`).

`thin_corner_rowFive`, `thin_corner_rowInnerFour`, `thin_corner_markP4W2`, `thin_corner_pairMark`:
for each of these marks and every proper legal chart over any outer, the corner at a thin head with
the port bits `(x, y) = (1, 1)` is nonzero; the model is a composite over `thinOuter` or
`thinOuter3`.  `thin_corner_zero_pairMark`: for `pairMark` and the port bits `(0, 0)` the corner
vanishes (a cut inside the window, from the model `b20Partner`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock Matrix PowerSeries

/-- Translating back: if `F = translate u P.cells` and `F = translate t Q` then
`P.cells = translate (t - u) Q`. -/
theorem cells_eq_translate_of {F Q P : Diagram} {u t : ℤ × ℤ} (h1 : F = translate u P)
    (h2 : F = translate t Q) : P = translate (t - u) Q := by
  have e : P = translate (-u) F := by
    rw [h1, Windows.translate_translate_eq]; simp [SkewGluing.translate_zero]
  rw [e, h2, Windows.translate_translate_eq]
  congr 1; abel

/-- **The corner of the source at a thin head, from a model composite with the same port bits.** -/
theorem thin_corner_of_model {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt χ.D j) {A₂ : Diagram} {n₂ : ℕ}
    (P₂ : Profile n₂) {v₂ : ℤ × ℤ} (hA₂ : IsConnectedSkew A₂)
    (h₂ : P₂.cells = translate v₂ (χ.ω.compose A₂)) {j₂ : ℕ} (hj₂1 : 1 ≤ j₂)
    (hj₂M : j₂ < span A₂)
    (hport : wordX χ.D j = wordX A₂ j₂ ∧ wordY χ.D j = wordY A₂ j₂)
    (hmodel : WindowFlags P₂ (j₂ * p) χ.ω.width) :
    blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) ≠ 0 := by
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp, -⟩ := hχ.span_data hF
  obtain ⟨t, ht⟩ := hF
  have h₁ : PF.cells = translate (t - u) (χ.ω.compose χ.D) := cells_eq_translate_of hFeq ht
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hper : χ.ω.period = p := hχ.2
  obtain ⟨-, ⟨c1, c2, -, -⟩, -⟩ :=
    head_cuts_of_local_heights PF PF rfl (M := M' + 1) (p := p) (w := χ.ω.width)
      (by omega) hsp (i := j) hjM (fun _ => hC) hD (fun _ => hE) hF'
  exact corner_ne_zero_of_port_model PF P₂ hω hper hp hχ.1.1 hA₂ h₁ h₂ hj1 (by omega) hj₂1 hj₂M
    hport hmodel c1 (by simpa [add_assoc] using c2)

/-- `WindowFlags` for explicit flag sets, as a decidable statement. -/
theorem windowFlags_of_finsets {n : ℕ} (P : Profile n) {C R : Finset ℕ} (hC : profCols P = C)
    (hR : profRows P = R) (a w : ℕ)
    (h : a ∈ C ∧ (∀ k ∈ Finset.Icc 1 w, a + k ∉ C) ∧ a + w ∈ R ∧
      ∀ k ∈ Finset.range w, a + k ∉ R) : WindowFlags P a w := by
  subst hC hR
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, fun k hk1 hk2 => h2 k (Finset.mem_Icc.2 ⟨hk1, hk2⟩), h3,
    fun k hk => h4 k (Finset.mem_range.2 hk)⟩

/-- Translation of a model: the profile of a chart parent has the parent as a translate. -/
theorem profile_cells_translate_of_parent {χ : Chart} {n : ℕ} {P : Profile n} {u : ℤ × ℤ}
    (h : χ.parent = translate u P.cells) : P.cells = translate (-u) χ.parent := by
  rw [h, translate_translate]; simp [SkewGluing.translate_zero]

theorem thinParent_windowFlags_four : WindowFlags thinParentProfile (1 * 4) 1 :=
  windowFlags_of_finsets thinParentProfile thinComp_cols thinComp_rows _ _ (by decide +kernel)

/-- **The corner at a thin head of a chart of `rowFive` over any outer with the bits `(1, 1)` at the
port.** -/
theorem thin_corner_rowFive {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowFive) 4)
    (hF : (Chart.mk D rowFive).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 1 ∧ wordY D j = 1) :
    blk (Prof.properPaddedInverse PF) (j * 4) (j * 4) (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  have hw : (Chart.mk D rowFive).ω.width = 1 := rowFive_width
  have h₂ : thinParentProfile.cells = translate (-(0, -12)) (rowFive.compose thinOuter) :=
    profile_cells_translate_of_parent (χ := Chart.mk thinOuter rowFive) thinParent_eq
  have b1 : wordX thinOuter 1 = 1 := by decide +kernel
  have b2 : wordY thinOuter 1 = 1 := by decide +kernel
  have := thin_corner_of_model hχ hF PF u hFeq hM' hj1 hjM hth thinParentProfile thinOuter_connected
    h₂ (j₂ := 1) (by norm_num) (by rw [thinOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by rw [hw]; exact thinParent_windowFlags_four)
  rw [hw] at this
  exact this

/-- The composite of `pairMark` over `thinOuter`. -/
def thinCompPair : Profile 7 where
  r := ![2, 3, 5, 4, 3, 5, 4, 2]
  g := ![0, 2, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem thinCompPair_cols : profCols thinCompPair = {1, 3, 6, 7, 9, 12, 15} := by decide +kernel
theorem thinCompPair_rows : profRows thinCompPair = {2, 5, 8, 9, 11, 14, 15} := by decide +kernel

theorem thinCompPair_composite :
    normalize thinCompPair.cells = normalize (pairMark.compose thinOuter) := by decide +kernel

theorem thinCompPair_windowFlags : WindowFlags thinCompPair (1 * 3) 2 :=
  windowFlags_of_finsets thinCompPair thinCompPair_cols thinCompPair_rows _ _ (by decide +kernel)

theorem thinComp2_windowFlags : WindowFlags thinComp2 (1 * 3) 1 :=
  windowFlags_of_finsets thinComp2 thinComp2_cols thinComp2_rows _ _ (by decide +kernel)

theorem thinComp3_windowFlags : WindowFlags thinComp3 (3 * 4) 2 :=
  windowFlags_of_finsets thinComp3 thinComp3_cols thinComp3_rows _ _ (by decide +kernel)

/-- **The corner at a thin head of a chart of `rowInnerFour` over any outer with the bits `(1, 1)`
at the port.** -/
theorem thin_corner_rowInnerFour {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D rowInnerFour) 3)
    (hF : (Chart.mk D rowInnerFour).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 1 ∧ wordY D j = 1) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  have hw : (Chart.mk D rowInnerFour).ω.width = 1 := Probes.w4_width
  obtain ⟨v₂, hv₂⟩ : ∃ v, thinComp2.cells = translate v (rowInnerFour.compose thinOuter) :=
    exists_translate_of_normalize_eq thinComp2_composite
  have b1 : wordX thinOuter 1 = 1 := by decide +kernel
  have b2 : wordY thinOuter 1 = 1 := by decide +kernel
  have := thin_corner_of_model hχ hF PF u hFeq hM' hj1 hjM hth thinComp2 thinOuter_connected
    hv₂ (j₂ := 1) (by norm_num) (by rw [thinOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by rw [hw]; exact thinComp2_windowFlags)
  rw [hw] at this
  exact this

/-- **The corner at a thin head of a chart of `markP4W2` over any outer with the bits `(1, 1)` at
the port.** -/
theorem thin_corner_markP4W2 {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D markP4W2) 4)
    (hF : (Chart.mk D markP4W2).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 1 ∧ wordY D j = 1) :
    blk (Prof.properPaddedInverse PF) (j * 4) (j * 4) (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  have hw0 : markP4W2.width = 2 := by decide +kernel
  have hw : (Chart.mk D markP4W2).ω.width = 2 := hw0
  obtain ⟨v₂, hv₂⟩ : ∃ v, thinComp3.cells = translate v (markP4W2.compose thinOuter3) :=
    exists_translate_of_normalize_eq thinComp3_composite
  have b1 : wordX thinOuter3 3 = 1 := by decide +kernel
  have b2 : wordY thinOuter3 3 = 1 := by decide +kernel
  have := thin_corner_of_model hχ hF PF u hFeq hM' hj1 hjM hth thinComp3 thinOuter3_connected
    hv₂ (j₂ := 3) (by norm_num) (by rw [thinOuter3_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by rw [hw]; exact thinComp3_windowFlags)
  rw [hw] at this
  exact this

/-- **The corner at a thin head of a chart of `pairMark` over any outer with the bits `(1, 1)` at
the port.** -/
theorem thin_corner_pairMark {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D pairMark) 3)
    (hF : (Chart.mk D pairMark).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 1 ∧ wordY D j = 1) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  have hw : (Chart.mk D pairMark).ω.width = 2 := pairMark_width
  obtain ⟨v₂, hv₂⟩ : ∃ v, thinCompPair.cells = translate v (pairMark.compose thinOuter) :=
    exists_translate_of_normalize_eq thinCompPair_composite
  have b1 : wordX thinOuter 1 = 1 := by decide +kernel
  have b2 : wordY thinOuter 1 = 1 := by decide +kernel
  have := thin_corner_of_model hχ hF PF u hFeq hM' hj1 hjM hth thinCompPair thinOuter_connected
    hv₂ (j₂ := 1) (by norm_num) (by rw [thinOuter_span]; norm_num) ⟨hbits.1.trans b1.symm,
      hbits.2.trans b2.symm⟩ (by rw [hw]; exact thinCompPair_windowFlags)
  rw [hw] at this
  exact this

theorem b20Partner_height_three : heightB b20Partner.cells 3 = 1 := by decide +kernel

/-- **The corner at a thin head of a chart of `pairMark` over any outer with the bits `(0, 0)` at
the port vanishes**: the window has a cut strictly inside, as at the thin head `1` of the
`N = 20` source `b20Partner`. -/
theorem thin_corner_zero_pairMark {F : Diagram} {D : Diagram}
    (hχ : IsProperLegalOfPitch (Chart.mk D pairMark) 3)
    (hF : (Chart.mk D pairMark).IsChartOf F) {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt D j) (hbits : wordX D j = 0 ∧ wordY D j = 0) :
    blk (Prof.properPaddedInverse PF) (j * 3) (j * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  have hw : (Chart.mk D pairMark).ω.width = 2 := pairMark_width
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp, -⟩ := hχ.span_data hF
  obtain ⟨t, ht⟩ := hF
  have h₁ : PF.cells = translate (t - u) (pairMark.compose D) := cells_eq_translate_of hFeq ht
  obtain ⟨t₂, ht₂⟩ := b20Partner_chartOf
  have h₂ : b20Partner.cells = translate t₂ (pairMark.compose b20OuterP) := ht₂
  have hb1 : wordX b20OuterP 1 = 0 := by decide +kernel
  have hb2 : wordY b20OuterP 1 = 0 := by decide +kernel
  have hcut : InnerCut b20Partner (1 * 3) 2 :=
    ⟨0, by norm_num, by simpa using b20Partner_height_three⟩
  have hw2 : pairMark.width = 2 := pairMark_width
  have hcut1 : InnerCut PF (j * 3) 2 :=
    innerCut_transfer (ω := pairMark) PF b20Partner pairMark_legal pairMark_period (by norm_num)
      hχ.1.1 b20OuterP_connected h₁ h₂ hj1 (show j < span D by omega) (j₂ := 1) (by norm_num)
      (by rw [b20OuterP_span]; norm_num) ⟨hbits.1.trans hb1.symm, hbits.2.trans hb2.symm⟩
      (by simpa using hC) (by simpa using b20Partner_height_two) (by rw [hw2]; exact hcut)
  have hspan : j * 3 + 2 ≤ Prof.span PF := by
    have := Nat.mul_le_mul_right 3 (show j + 1 ≤ M' + 1 by omega)
    rw [Nat.add_mul, one_mul] at this
    have h2 := hsp
    simp only [pairMark_width] at h2
    omega
  exact corner_eq_zero_of_innerCut PF (Nat.mul_pos hj1 (by norm_num)) hspan hcut1

end SkewRestorationClock.Windows
