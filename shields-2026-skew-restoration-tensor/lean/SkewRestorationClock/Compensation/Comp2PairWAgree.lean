/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairWAgree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairInitial
import SkewRestorationClock.Cell.WAgree

/-!
# The series `W` of the source and of the mate agree through degree `w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:windows`).

`boardW_agree_of_windows`: for a chart source and a mate with the windows of the inner, the series
`W = H U^+ U^-` of the proper boards of `PF` and `castBoard PH` agree through degree `w`
(`boardW_prefix_eq_of_sel`; the low selections agree by the word flags, as in `hini_of_window_words`).
Hence the Gram matrices `gram w W` of the two boards are equal and the source star duality of
`blk_projOp_adj_antiT` uses the Gram matrix of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Cell

theorem boardW_agree_of_windows {F : Diagram} {χ : Chart} {p w M' : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    {u : ℤ × ℤ} (hFu : F = translate u PF.cells) (hS : PF.schur = PH.schur)
    (hwid : χ.ω.width = w) (hM' : span χ.D = M' + 1)
    (hE : WindowsAgree p χ.ω.E PH.cells) (hspan : Prof.span PH = Prof.span PF) :
    ∀ i, i ≤ w → coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (castBoard PH hspan) jtSeries) := by
  classical
  subst hwid
  set w := χ.ω.width with hwdef
  obtain ⟨hχ, hper⟩ := hχp
  have hch : χ.IsChartOf PF.cells := isChartOf_cells hF PF u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hper
  have hwp' : χ.ω.width < p := hwp
  have hsP₁ : p ≤ span PF.cells := by
    rw [hspF]
    have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
    rw [one_mul] at this
    omega
  have hsP₂ : p ≤ span PH.cells := by
    have e : span PH.cells = span PF.cells :=
      (Prof.span_cells (P := PH)).trans (hspan.trans (Prof.span_cells (P := PF)).symm)
    rw [e]; exact hsP₁
  obtain ⟨t, ht⟩ := hch
  have hY := windowsAgree_composite_inner (p := p) hω hχ.1 hωp ht
  obtain ⟨a, b⟩ := wordsFL_of_windowsAgree (Profile.isConnectedSkew_cells PF)
    (Profile.isConnectedSkew_cells PH) hwp' hsP₁ hsP₂ (hY.trans hE)
  have hb : ∀ j, j ≤ w → wordX PF.cells (Prof.span PF - j) = wordX PH.cells (Prof.span PH - j) ∧
      wordY PF.cells (Prof.span PF - j) = wordY PH.cells (Prof.span PH - j) := fun j hj => by
    have := b j hj
    rwa [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
  have ha : ∀ j, j ≤ w → wordX PF.cells j = wordX PH.cells j ∧ wordY PF.cells j = wordY PH.cells j :=
    fun j hj => a j hj
  have hch' : χ.IsChartOf PF.cells := ⟨t, ht⟩
  have hN : SkewGluing.span PF.cells = (M' + 1) * p + w := by
    rw [hspF, hM']
  have hcutsF := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) (rfl : PF.schur = PF.schur)
    hχ hch' hper rfl hp2 (by omega) hwp' hN
  have hcutsH := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ hch' hper rfl hp2
    (by omega) hwp' hN
  have hwle : w ≤ Prof.span PF := by
    have : Prof.span PF = (M' + 1) * p + w := (Prof.span_cells (P := PF)).symm.trans hN
    omega
  have cH : IsCut (castBoard PH hspan) (w + 1) := by
    unfold castBoard
    exact (isCut_cast hspan _ _).mpr hcutsH.1.1
  have cHT : IsCut (antiT (castBoard PH hspan)) (w + 1) := by
    unfold castBoard
    rw [antiT_cast hspan]
    exact (isCut_cast hspan _ _).mpr hcutsH.1.2
  have colsF : ∀ x, x ≤ w → (x ∈ profCols PF ↔ x ∈ profCols PH) := fun x hx =>
    col_flag_of_word PF PH x x (by omega) (by omega) (ha x hx).2 Iff.rfl
  have rowsF : ∀ x, x ≤ w → (x ∈ profRows PF ↔ x ∈ profRows PH) := fun x hx =>
    row_flag_of_word PF PH x x (by omega) (by omega) (ha x hx).1
      ⟨fun h => by omega, fun h => by omega⟩
  have colsL : ∀ x, x ≤ w → (Prof.span PF - x ∈ profCols PF ↔ Prof.span PF - x ∈ profCols PH) :=
    fun x hx => by
      have := col_flag_of_word PF PH (Prof.span PF - x) (Prof.span PH - x) (by omega) (by omega)
        (hb x hx).2 ⟨fun h => by omega, fun h => by omega⟩
      rwa [hspan] at this
  have rowsL : ∀ x, x ≤ w → (Prof.span PF - x ∈ profRows PF ↔ Prof.span PF - x ∈ profRows PH) :=
    fun x hx => by
      have := row_flag_of_word PF PH (Prof.span PF - x) (Prof.span PH - x) (by omega) (by omega)
        (hb x hx).1 ⟨fun h => by omega, fun h => by omega⟩
      rwa [hspan] at this
  have hFp := castBoard_padded PF (rfl : Prof.span PF = Prof.span PF)
  have hHp := castBoard_padded PH hspan
  obtain ⟨h0H, hlH⟩ := n17_cast_sel PH hspan hHp
  obtain ⟨h0F, hlF⟩ := n17_cast_sel PF (rfl : Prof.span PF = Prof.span PF) hFp
  have hwF : 0 + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hmain := boardW_prefix_eq_of_sel (w := w) hFp h0F hlF hHp h0H hlH hwF hwF
    (by simpa [castBoard] using hcutsF.1.1) (by simpa using cH)
    (by simpa [castBoard] using hcutsF.1.2) (by simpa using cHT)
    (fun c hc => by
      rw [mem_posSet_iff (by omega), mem_posSet_iff (by omega)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact colsF c (by omega))
    (fun c hc => by
      rw [mem_posSet_iff (by omega), mem_posSet_iff (by omega)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact rowsF c (by omega))
    (fun c hc => by
      rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
        mem_posSet_iff (by omega), mem_posSet_iff (by omega)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact rowsL c (by omega))
    (fun c hc => by
      rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
        mem_posSet_iff (by omega), mem_posSet_iff (by omega)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact colsL c (by omega))
  exact hmain

/-- The Gram matrix depends on the coefficients of `W` through degree `w` only. -/
theorem gram_eq_of_coeff_eq {w : ℕ} {W W' : LambdaField⟦X⟧} (h : ∀ i, i ≤ w → coeff i W = coeff i W') :
    Operators.gram w W = Operators.gram w W' := by
  ext i j
  simp only [Operators.gram, Matrix.of_apply]
  split_ifs with hij
  · exact h _ (by omega)
  · rfl

/-- **The Gram matrices of the source and of the mate agree.** -/
theorem gram_agree_of_windows {F : Diagram} {χ : Chart} {p w M' : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    {u : ℤ × ℤ} (hFu : F = translate u PF.cells) (hS : PF.schur = PH.schur)
    (hwid : χ.ω.width = w) (hM' : span χ.D = M' + 1)
    (hE : WindowsAgree p χ.ω.E PH.cells) (hspan : Prof.span PH = Prof.span PF) :
    Operators.gram w (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries *
        unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) =
      Operators.gram w (jtSeries * unitU (Prof.span PF) (castBoard PH hspan) jtSeries *
        unitU (Prof.span PF) (antiT (castBoard PH hspan)) jtSeries) := by
  refine gram_eq_of_coeff_eq fun i hi => ?_
  have := boardW_agree_of_windows hχp hF PF PH hFu hS hwid hM' hE hspan i hi
  simp only [boardW, wOf, mul_assoc] at this ⊢
  exact this

end SkewRestorationClock.Compensation
