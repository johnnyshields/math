/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitCellNoWords.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqUnitStartsTotals

/-!
# The `0`-diagonal of `lem:unique-end` in the cell setting, from the totals of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`) and «Admitting a mark
on a single copy» (`prop:admission`): "Only the total `m + 1` need agree with the owning initial cap at this
point. Neither list contains zero, so the changes off the first row sum to zero. [...] At `d = 0` use the
isolated indicators directly in the same square."

`uniqueEndDiag_unit_of_cell_noWords`: `uniqueEndDiag_unit_of_cell` with the word equalities of the first and the
last `w + 1` words of the source and the mate replaced by one hypothesis `hTot` on the mate alone: the plain and
the turned initial heads of the mate start a unit equally often strictly between `0` and `w`, when the first
rows of the two source heads differ at the entry `(0, 0)` (`hD`).  The unit starts of
the first head and the initial head are compared through their totals (`unitStartsOff_sum_of_totals`) and the
diagonal entries of the deviation, which are integers, are zero by the sum of squares (`unit_diag_zero_of_sum`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 3200000 in
-- the proof assembles the cell setting with the unit caps of the source and the matrix form of the free head
/-- **`UniqueEndDiag D 0` in the cell setting.** -/
theorem uniqueEndDiag_unit_of_cell_noWords {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hwpos : 0 < w)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hlastU : ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0)
    (hrunU : ∀ Y, EnterOut (Prof.span P₁) w p D.LH Y → Y (Fin.last w) (Fin.last w) = 0)
    (hD : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0)
    (hTot : ∀ (e : D.CH ≃ D.IH)
      (_ : ∀ c d : D.CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((e c : Fin (Prof.span P₁ + 1)) : ℕ) < ((e d : Fin (Prof.span P₁ + 1)) : ℕ))
      (_ : ∀ c : D.CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((e c : Fin (Prof.span P₁ + 1)) : ℕ)),
      (∀ y : Fin (w + 1), 0 < (y : ℕ) →
        (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 ≠
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0 →
      ((Finset.Ioo 0 w).filter (· ∈ startsColor e 1)).card =
        ((Finset.Ioo 0 w).filter (· ∈ startsColor (turnPair e) 1)).card) :
    UniqueEndDiag D 0 := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = span χ.D * p + χ.ω.width := hspan.trans hsp
  have hw0' : 0 < χ.ω.width := hwpos
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  -- the cuts of the mate at the terminal window and at `0`
  have hwT : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by omega
  have cb : IsCut D.LH (span χ.D * p) := by rw [hLH]; exact cbM
  have cbw : IsCut D.LH (span χ.D * p + (χ.ω.width + 1)) := by
    rw [show span χ.D * p + (χ.ω.width + 1) = Prof.span P₁ + 1 by omega]; exact isCut_top _
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (χ.ω.width + 1)) := by simpa using D.cH0
  have hc1T : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hc2T : IsCut (antiT D.LH) (0 + (χ.ω.width + 1)) := by simpa using D.cK0
  intro Y hY i j hij
  have hYfull := hY
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hU : constantCoeff (unitU (Prof.span P₁) D.LH jtSeries) = 1 :=
    Domino.constantCoeff_unitU D.hH D.h0H
  have hU' : constantCoeff (unitU (Prof.span P₁) (antiT D.LH) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0'
  have hH0c : constantCoeff (jtSeries : PowerSeries LambdaField) = 1 := constantCoeff_jtSeries
  have hu : constantCoeff ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU]; simp
  have hv : constantCoeff (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) = 1 := by
    rw [map_mul, hH0c, hU]; simp
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hBt := blk_projOp_head D.LH hwT cb cbw
  have hB0 := blk_projOp_head D.LH hw0 hc1 hc2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  have hW := constantCoeff_boardW_ne_zero D.hH D.h0H D.hlastH
  have hfreeP' : ∀ x, rhoRow χ.ω.width (boardW (Prof.span P₁) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
          (χ.ω.width + 1) *ᵥ x := by
    rw [hLH]; simpa only [one_mul] using hfreeP
  obtain ⟨col, hcol⟩ := matrix_form_of_free hW
    (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
        (χ.ω.width + 1))
    (fun x hx => by rw [Matrix.sub_mulVec, hfreeP' x hx, sub_self])
  -- the deviation of `lem:enter` at the first head
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨hY0, hp, -, -, hpolar⟩ := hY
  simp only [hBp, hBm, hB0] at hp hpolar
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF' D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hrS hrT
  have hz := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  rw [hB0] at hz
  obtain ⟨hvanA, hXa⟩ := gauged_vanishing_of_enter
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1 D.cK2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)
    ((unitU (Prof.span P₁) (antiT D.LH) jtSeries)⁻¹)
    (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries) 0 (by omega) hrowP hrowM Y hY0 hp
    hpolar hz
  have hlne : Fin.last χ.ω.width ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hdiagA : (mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
      ((HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L -
        (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).L) *
      mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries))
      (Fin.last χ.ω.width) (Fin.last χ.ω.width) = 0 := by
    rw [← hXa _ _ hlne]; exact hrunU Y hYfull
  -- the corner of the first head
  have hP0 : (mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L *
      mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)) 0
      (Fin.last χ.ω.width) = 0 :=
    gauged_row0_zero _ _ _ 0 hrowP (Fin.last χ.ω.width) (by simp; omega)
  have hcornP : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    rw [hBp]; exact hP0
  have hturn : ∀ x, x ≤ χ.ω.width →
      (x ∈ startsColor (HeadBoard.ofWindow he hweak D.hH hwT cb cbw).e 1 ↔
        χ.ω.width - x ∈ startsColor (HeadBoard.ofWindow (turnPair_mono e he)
          (turnPair_weak e hweak) hL' hw0 hc1T hc2T).e 1) := by
    intro x hx
    rw [ofWindow_startUnit he hweak D.hH hwT cb cbw x,
      ofWindow_startUnit (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T
        (χ.ω.width - x), zero_add]
    have hti := Ribbon.Homog.turn_indicator_unit he hweak (i := 0) (j := span χ.D) (p := p)
      (w := χ.ω.width) (by rw [hsp]; simp) (balanced_of_isCut he hweak D.hH cb)
      (l := χ.ω.width - x) (by omega)
    simp only [zero_mul, zero_add] at hti
    rw [show χ.ω.width - (χ.ω.width - x) = x by omega] at hti
    constructor
    · rintro ⟨h, -⟩; exact ⟨hti.mpr ⟨by omega, h⟩, by omega⟩
    · rintro ⟨h, -⟩; exact ⟨(hti.mp h).2, by omega⟩
  have hH0P : ∀ x, x ∈ startsColor (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).e 1 ↔
      (x ∈ startsColor e 1 ∧ x < χ.ω.width + 1) := fun x => by
    have := ofWindow_startUnit he hweak D.hH hw0 hc1 hc2 x
    rwa [zero_add] at this
  have hH0M : ∀ x, x ∈ startsColor (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
      hL' hw0 hc1T hc2T).e 1 ↔ (x ∈ startsColor (turnPair e) 1 ∧ x < χ.ω.width + 1) := fun x => by
    have := ofWindow_startUnit (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T x
    rwa [zero_add] at this
  have hcM : χ.ω.width ≤ χ.ω.width + 1 := by omega
  have hT := hTot e he hweak (fun y hy => ⟨hrS y hy, hrT y hy⟩) hD
  have hTot' : ∑ x ∈ Finset.Ioo 0 χ.ω.width, unitStart
      (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2) x =
      ∑ x ∈ Finset.Ioo 0 χ.ω.width, unitStart (HeadBoard.ofWindow (turnPair_mono e he)
        (turnPair_weak e hweak) hL' hw0 hc1T hc2T) x := by
    rw [sum_unitStart_Ioo _ hH0P hcM, sum_unitStart_Ioo _ hH0M hcM, hT]
  have hsum := unitStartsOff_sum_of_totals
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow he hweak D.hH hwT cb cbw)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) hu hv
    hW col
    (by
      have h := hcol
      rw [hBp, hBt] at h
      exact h)
    (fun x hx => by
      have h : (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
          Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
            (χ.ω.width + 1)) x (Fin.last χ.ω.width) = 0 := by
        by_cases hx0 : (x : ℕ) = 0
        · have hx0' : x = 0 := Fin.ext hx0
          subst hx0'
          rw [Matrix.sub_apply, hcornP, terminal_corner_zero D.hH D.hlastH
            (by omega : span χ.D * p + χ.ω.width = Prof.span P₁), sub_zero]
        · exact hlastU x (by omega) hx
      rw [hBp, hBt] at h
      exact h)
    hturn hvanA hdiagA hTot'
  have hrz : ∀ k : Fin (χ.ω.width + 1), 0 < (k : ℕ) →
      (mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
          (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L *
          mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) -
        mulMat χ.ω.width ((unitU (Prof.span P₁) (antiT D.LH) jtSeries)⁻¹) *
          (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1
            D.cK2).L *
          mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries)) 0 k = 0 := by
    intro k hk
    rw [Matrix.sub_apply, gauged_row0_zero _ _ _ 0 hrowP k hk, gauged_row0_zero _ _ _ 0 hrowM k hk,
      sub_zero]
  have hdz := unit_diag_zero_of_sum
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) hu hv
    _ Y hrz hY0 hpolar hvanA hXa hsum
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    exact hY0 j
  · have hij' : i = j := Fin.ext (by simpa using hij)
    subst hij'
    exact hdz i

end SkewRestorationClock.Cell
