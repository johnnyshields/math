/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellAdmissionExit.lean (cited tensor)
import SkewRestorationTensor.CellInnerCuts
import SkewRestorationTensor.HeadAdmission
import SkewRestorationTensor.NonribbonChainStep
import SkewRestorationClock.Cell.AdmissionWindows
import SkewRestorationClock.Cell.AdmitProfile

/-!
# A legal mark from the projected cell comparison

The singleton heights transfer from the source inner. The projected comparison on the
actual cell's caps gives `eq:admission` and hence a mark on its literal diagram.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Probes SkewRestorationClock.Grid SkewRestorationClock.Strip
  SkewRestorationClock.Windows
open scoped Matrix

/-- Translate an admitted mark on a translate of `K` back onto `K`. -/
theorem legalMarkOn_of_admits {p w : ℕ} {K : Diagram} {u : ℤ × ℤ}
    (h : Cell.AdmitsLegalMark p w (translate u K)) : LegalMarkOn p w K := by
  obtain ⟨ω, hω, hp, hw, v, hv⟩ := h
  refine ⟨ω.translate (-(v + u)), MarkedInner.isLegal_translate _ hω, ?_, ?_, ?_⟩
  · rw [MarkedInner.translate_E, hv, SkewGluing.translate_translate,
      SkewGluing.translate_translate, show -(v + u) + v + u = (0 : ℤ × ℤ) by abel,
      SkewGluing.translate_zero]
  · rw [MarkedInner.period_translate]; exact hp
  · rw [MarkedInner.width_translate]; exact hw

/-- Admission on the literal cell from the projected comparison of its actual cap operators.
The singleton heights are transferred from the source mark; the mate need not have a mark. -/
theorem cell_mark_of_projected_admission {r p : ℕ} (P : Profile (r + 1)) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p)
    (hS : P.schur = cellSchur ω.E)
    (hproj : let m := Prof.span P
      let L := Prof.properPaddedInverse P
      let w := ω.width
      ∀ x, ClosedPath.rho (headCoefficientWeight (Cell.boardW m L jtSeries) w) x = 0 →
        ∃ a : LambdaField, (Cell.headA m w L jtSeries - Cell.headT m w p L jtSeries) *ᵥ x =
          a • (Pi.single 0 1 : ClosedPath.Coeff LambdaField w)) :
    LegalMarkOn p ω.width P.cells := by
  obtain ⟨hspan, hleft, hright⟩ := cell_mate_singletons_of_source_mark P.isConnectedSkew_cells
    hω hper ((cellSchur_cells P).trans hS)
  have hw : ω.width < p := by
    have h : (ω.width : ℤ) < ω.period := hω.2.2.1.2
    rw [hper] at h
    exact_mod_cast h
  have hspan' := Prof.span_cells.symm.trans hspan
  refine legalMarkOn_of_admits (u := 0) ?_
  rw [SkewGluing.translate_zero]
  exact Cell.admitsLegalMark_of_heights P hp hw P.isConnectedSkew_cells hspan' hleft hright hproj

/-- Projected admission can be measured on the whole mate. Its own cap comparison yields
support inclusion at those caps; the two common end windows transfer it to the literal cell.
No equality of the mate's and cell's gauges is needed. -/
theorem cell_mark_of_mate_projected_admission {r s b p : ℕ} (P : Profile r) (K : Profile s)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p) (hb : p ≤ b)
    (hS : K.schur = cellSchur ω.E) (hspan : b + ω.width = Prof.span P)
    (hwin : WindowsAgree p K.cells P.cells)
    (c0 : IsCut (Prof.properPaddedInverse P) (ω.width + 1))
    (cb : IsCut (Prof.properPaddedInverse P) b)
    (hproj : let m := Prof.span P
      let L := Prof.properPaddedInverse P
      let w := ω.width
      ∀ x, ClosedPath.rho (headCoefficientWeight (Cell.boardW m L jtSeries) w) x = 0 →
        ∃ a : LambdaField, (Cell.headA m w L jtSeries - Cell.headT m w b L jtSeries) *ᵥ x =
          a • (Pi.single 0 1 : ClosedPath.Coeff LambdaField w)) :
    LegalMarkOn p ω.width K.cells := by
  obtain ⟨hK, hleft, hright⟩ := cell_mate_singletons_of_source_mark K.isConnectedSkew_cells
    hω hper ((cellSchur_cells K).trans hS)
  have hw : ω.width < p := by
    have h : (ω.width : ℤ) < ω.period := hω.2.2.1.2
    rw [hper] at h
    exact_mod_cast h
  have hm := Cell.terminalInInitial_of_operator P (show 0 < b by omega) hspan.symm c0 cb hproj
  obtain ⟨hini, hterm⟩ :=
    Cell.hini_hterm_of_windowsAgree P K hw hb hspan (Prof.span_cells.symm.trans hK) hwin
  have hincl : Cell.TerminalInInitial p ω.width K.cells := by
    intro ℓ j hj hKterm
    obtain ⟨h0X, h0Y⟩ := hini j hj
    obtain ⟨h1X, h1Y⟩ := hterm j hj
    have hPterm : support (wordX P.cells) (wordY P.cells) ℓ (b + j) = 1 := by
      cases ℓ <;> simpa only [support, h1X, h1Y] using hKterm
    have hPinit := hm ℓ j hj hPterm
    cases ℓ <;> simpa only [support, h0X, h0Y] using hPinit
  refine legalMarkOn_of_admits (u := 0) ?_
  rw [SkewGluing.translate_zero]
  exact Cell.admitsLegalMark_of_inclusion K.isConnectedSkew_cells hp hw hK hleft hright hincl

/-- If the first free head already has the initial positive rows, the free-first observation
gives projected admission without an exceptional run. -/
theorem cell_mark_of_immediate_free_stop {r s b p : ℕ} (P : Profile r) (K : Profile s)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p) (hb : p ≤ b)
    (hS : K.schur = cellSchur ω.E) (hspan : b + ω.width = Prof.span P)
    (hwin : WindowsAgree p K.cells P.cells)
    (c0 : IsCut (Prof.properPaddedInverse P) (ω.width + 1))
    (cb : IsCut (Prof.properPaddedInverse P) b)
    (hrows : let m := Prof.span P
      let L := Prof.properPaddedInverse P
      let w := ω.width
      ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
        Cell.headT m w p L jtSeries i j = Cell.headA m w L jtSeries i j)
    (hfree : let m := Prof.span P
      let L := Prof.properPaddedInverse P
      let w := ω.width
      ∀ x, ClosedPath.rho (headCoefficientWeight (Cell.boardW m L jtSeries) w) x = 0 →
        Cell.headT m w p L jtSeries *ᵥ x = Cell.headT m w b L jtSeries *ᵥ x) :
    LegalMarkOn p ω.width K.cells := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let w := ω.width
  have hdiff : ClosedPath.HasScalarImage (Cell.headA m w L jtSeries - Cell.headT m w p L jtSeries) :=
    (ClosedPath.hasScalarImage_iff _).2 (fun i j hi => sub_eq_zero.mpr (hrows i hi j).symm)
  apply cell_mark_of_mate_projected_admission P K hω hper hp hb hS hspan hwin c0 cb
  dsimp only
  intro x hx
  obtain ⟨a, ha⟩ := hdiff x
  rw [Matrix.sub_mulVec, hfree x hx] at ha
  exact ⟨a, by rwa [Matrix.sub_mulVec]⟩

end SkewRestorationTensor
