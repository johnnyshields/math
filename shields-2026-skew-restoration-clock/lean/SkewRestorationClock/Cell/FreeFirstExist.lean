/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeFirstAll

/-!
# `eq:free-first` for a free first head, with one cell in the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "in any read with first internal head free".

* `hFreeP_of_exists_cell`: the plus read, first head free, the mate has a large component (a cell)
  anywhere; whether the last head is covered or free is immaterial.
* `hFreeT_of_exists_cell`: the minus read, whose first head is the last head of the plus read, free;
  the mate has a large component anywhere.

The hypothesis `∃ a l, LargeComp P₂ p w a l` is the existence of a cell in the mate, the cell whose
window is `K`; it is needed to build the `Setting` of the matched border.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix
  PowerSeries MvPolynomial

private theorem xi_zero_eq_schur_ex {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **`hFreeP` in the cell setting, no height condition on the outer.** -/
theorem hFreeP_of_exists_cell {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨hn1, a, l, hl⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hspF' := hspF
  rw [hM, hwid] at hspF'
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF'
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hM1 : 1 ≤ M' := by omega
  have hch0 := hch
  obtain ⟨u, hu⟩ := hch
  obtain ⟨-, hpc⟩ := largeComp_cell hp0 hcells hl
  have hP := Cell.properDet_eq_of_schur_eq hS (xi_zero_eq_schur_ex hS)
  have hlg : p ≤ a * p + (p + w) - a * p := by omega
  obtain ⟨S, hA, -, hO₁⟩ := setting_of_component_of_chart_src ⟨hχ, hper⟩ hu hwid hS hP hpc hlg
  have hnc : ¬ CoverHead P₂ p w 1 := by
    rintro ⟨a', l', hl', h1, h2⟩
    have := hl'.pos
    exact hn1 ⟨l', by obtain rfl : a' = 1 := by omega
                      exact hl'⟩
  have hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l := fun ⟨a', l', hl', h1, h2⟩ =>
    hnc ⟨a', l', hl', h1, by omega⟩
  have cF2 := (freeHeadCuts_of_cells K hS hχ hch0 hper hwid hM hsK hini hterm hcells hKwin 1
    (by omega) hnc).2
  rw [one_mul] at cF2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hguard : S.O₁.a 1 = S.O₂.a 1 → heightB χ.D 1 = 1 := by
    intro heq
    by_contra hne
    have hpos : 0 < heightB χ.D 1 := (closedWord_wordX_wordY hD).height_pos 1 (by rw [hM]; omega)
    exact guard_of_complete hχ hch0 hper hwid hM (by omega) hP hfree hpc hlg S hA hO₁
      (fun B₁ hB₁ h2 => by
        obtain ⟨e1, e2⟩ := hfn_of_cells K hS hcells hKwin hpc hlg hB₁ (by omega)
        exact ⟨by omega, e2⟩) heq
  have hnext : heightB χ.D (M' - 1) ≠ 1 → Prof.span P₁ - S.O₁.a S.O₁.r ≠ S.O₂.mate.e 0 := by
    intro hne
    have hpos : 0 < heightB χ.D (M' - 1) :=
      (closedWord_wordX_wordY hD).height_pos (M' - 1) (by rw [hM]; omega)
    have hH2 : 2 ≤ heightB χ.D (M' - 1) := by omega
    obtain ⟨A', hA', hA'p⟩ := source_comp_at_last hχ hch0 hper hwid hM hM1 hH2
    obtain ⟨e1, e2⟩ := hfn_of_cells K hS hcells hKwin hpc hlg hA' (by omega)
    obtain ⟨i, hi1, hi2⟩ := last_occ_of_function S hsp (by omega) hO₁ (A' := A') hA' (by omega) e2
    have h2 := o2_a1_ge hχ hch0 hper hwid hP hfree hpc hlg S
    have he : S.O₂.e 0 = S.O₂.a 1 + (a * p + (p + w) - a * p) := S.O₂.e_eq 0 S.O₂.r_pos
    have hlt := hA'.1
    have e0 : S.O₂.mate.e 0 = S.O₂.e 0 := rfl
    have hr : S.O₁.a S.O₁.r = A' := by rw [← hi1]; exact hi2
    have hMp : (M' + 1) * p = M' * p + p := by ring
    rw [hr, e0, he]
    omega
  exact freeFirst_of_border_data_M hS hχ hch0 hper hwid hM hM1 hwp S (by omega) hfree cF2
    (sourceHeadSumsM_of_chart_source hS hχ hch0 hper hwid hM hM1 hwp S (by omega) hguard hnext)

/-- **`hFreeT` in the cell setting, no height condition on the outer**: `hFreeP_of_exists_cell`
for the half-turned data (`rot_hcells`, `rot_hKwin`), read on the board `antiT (properPaddedInverse P₂)`. -/
theorem hFreeT_of_exists_cell {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ((∃ a l, LargeComp P₂ p w a l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨⟨a₀, l, hl⟩, hno⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp1 : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspan : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hsp : Prof.span P₂ = (M' + 1) * p + w := hspan.trans hsp1
  have hpM : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  have hsKR : Prof.span K.rotate = p + w := (Domino.span_rotate_eq (P := K)).trans hsK
  have hwK : w ≤ Prof.span K := by omega
  have hiniR : ∀ j, j < p → wordX P₂.rotate.cells j = wordX K.rotate.cells j ∧
      wordY P₂.rotate.cells j = wordY K.rotate.cells j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hterm j hj
    have hjP : j ≤ Prof.span P₂ := by omega
    have hjK : j ≤ Prof.span K := by omega
    rw [wordX_rot P₂ hjP, wordX_rot K hjK, wordY_rot P₂ hjP, wordY_rot K hjK, hsK]
    exact ⟨h2, h1⟩
  have htermR : ∀ c, c < p → wordX P₂.rotate.cells (Prof.span P₂.rotate - c) =
      wordX K.rotate.cells (p + w - c) ∧
      wordY P₂.rotate.cells (Prof.span P₂.rotate - c) = wordY K.rotate.cells (p + w - c) := by
    intro c hc
    obtain ⟨h1, h2⟩ := hini c hc
    have hcP : c ≤ Prof.span P₂ := by omega
    have e1 : Prof.span P₂ - (Prof.span P₂ - c) = c := by omega
    have hcK : p + w - c ≤ Prof.span K := by omega
    rw [Domino.span_rotate_eq, wordX_rot P₂ (by omega), wordY_rot P₂ (by omega),
      wordX_rot K hcK, wordY_rot K hcK, e1, hsK, show p + w - (p + w - c) = c by omega]
    exact ⟨h2, h1⟩
  have hSR : P₁.rotate.schur = P₂.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  have hpat : ((¬ ∃ l, LargeComp P₂.rotate p w 1 l) ∧
      ∃ a l, LargeComp P₂.rotate p w a l) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨l', hl'⟩
      obtain ⟨hle, hL'⟩ := largeComp_rotate hsp hl'
      exact hno ⟨M' + 1 - 1 - l', l', hL', by omega⟩
    · obtain ⟨hle, hL'⟩ := largeComp_rotate_conv hsp hl
      exact ⟨M' + 1 - a₀ - l, l, hL'⟩
  have key := hFreeP_of_exists_cell (P₁ := P₁.rotate) (P₂ := P₂.rotate) (χ := χ.rotate)
    (M' := M') K.rotate hSR hχ.rotate hch' hper ((MarkedInner.width_rotate χ.ω).trans hwid) hspD
    hsKR hiniR htermR (rot_hcells P₂ hcells) (rot_hKwin P₂ K hsK hKwin) hpat
  have hrot : ∀ a, Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
      jtSeries) a a (w + 1) = Operators.blk (projOp (Prof.span P₂)
        (antiT (Prof.properPaddedInverse P₂)) jtSeries) a a (w + 1) := by
    intro a
    have h := Strip.blk_projOp_cast (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate) a w
    rw [Operators.properPaddedInverse_rotate P₂] at h
    exact h.symm
  have hW2 : boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries =
      boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries := by
    rw [← boardW_cast_eq (Domino.span_rotate_eq P₂) (Prof.properPaddedInverse P₂.rotate),
      Operators.properPaddedInverse_rotate P₂, boardW_antiT_board]
  intro x hx
  rw [← hW2] at hx
  have := key x hx
  rw [hrot, hrot, Domino.span_rotate_eq P₂] at this
  exact this

end SkewRestorationClock.Cell
