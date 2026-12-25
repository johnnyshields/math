/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RestorationExit.lean (cited tensor)
import SkewRestorationTensor.BoundaryWords
import SkewGluing.CellSchur
import SkewGluing.CommonFactorGraph

/-!
# Chart reconstruction on the specified mate

Formalizes the exit of `thm:restoration` in `shields-2026-skew-restoration-tensor.tex`,
«Restoration on the specified diagram» (`sec:transfer`). The proof obtains the mate's span and area
from Schur equality, then constructs the chart using two-slot recognition. The at-most-two bound
is the input supplied in the paper by the ribbon, cell, and free-head comparisons.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- The closure step for `thm:restoration`, from the bound on the number of varying slots. -/
theorem restore_of_at_most_two_slots {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hH : IsConnectedSkew H) (hSchur : cellSchur H = cellSchur F)
    (hV : (diagramVariesSet H p).card ≤ 2) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨hD, hd, he, hω⟩ := hχ
  have hConnected : IsConnectedSkew F := by
    rw [ht]
    exact isConnectedSkew_translate t (hω.isConnectedSkew_compose hD)
  have hperiod : χ.ω.period = (p : ℤ) := hp
  have hwz : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
  have heSpan := SkewGluing.two_le_span_of_two_le_card hω.1.1 he
  have hePitch := hω.1.span_eq
  have hp' : 2 ≤ p := by omega
  have hw : χ.ω.width < p := by omega
  have hM : 2 ≤ span χ.D := SkewGluing.two_le_span_of_two_le_card hD hd
  have hspan : span F = span χ.D * p + χ.ω.width := by
    have hspanZ := MarkedInner.span_compose hD hω
    change (span χ.parent : ℤ) = (span χ.D : ℤ) * χ.period + χ.ω.width at hspanZ
    rw [hp] at hspanZ
    rw [ht, span_translate]
    exact_mod_cast hspanZ
  have hN := (span_eq_of_cellSchur_eq hH hConnected hSchur).trans hspan
  have hFpoly := isWeightedHomogeneous_cellSchur hConnected.1
  have hHpoly := isWeightedHomogeneous_cellSchur hH.1
  rw [hSchur] at hHpoly
  have hnonzero : cellSchur F ≠ 0 := by
    rw [cellSchur_of_isConnectedSkew hConnected]
    exact (barekatIrreducibility _ _).ne_zero
  have hcard := MvPolynomial.IsWeightedHomogeneous.inj_right hnonzero hHpoly hFpoly
  obtain ⟨hCount, ψ, hlegal, hchart, hperiod, hwidth, hOut, hIn, _, _, hAreaOut, hAreaIn, _⟩ :=
    two_slots_recognition hH hp' hM hw hN hV
  exact ⟨hCount.1, ψ, hlegal, hchart, hperiod, hwidth, hOut, hIn, hlegal.2.1,
    hAreaOut.trans_eq hcard, hlegal.2.2.1, hAreaIn.trans_eq hcard⟩

end SkewRestorationTensor
