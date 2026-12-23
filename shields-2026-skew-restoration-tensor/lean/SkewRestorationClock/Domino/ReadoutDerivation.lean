/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ReadoutDerivation.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderTwoOrdinary
import SkewMarkedFactor.FactorRecovery
import SkewMarkedFactor.MixedVanishing

/-!
# The same-pitch readout of two domino charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts given»
(`sec:probes`, the readout of `lem:probes`): "The charts are both ordinary or both mixed according
as `δ_p P ≠ 0` or `= 0`.  They have common inner function and common read outer function."

From the copied `SkewMarkedFactor`: a mixed chart has `δ_p s_F = 0`
(`mixed_chart_derivative_zero`), a proper ordinary chart has `δ_p s_F ≠ 0`
(`ordinary_parent_first_derivative_ne_zero`), and the canonical outer readout, a function of
`(s_F, p)` alone, recovers the adjusted outer (`factor_recovery_outer_primitive`).  Hence two
Schur-equal charts of one pitch are both ordinary or both mixed and have the same adjusted outer
function; for domino outers this fixes the seat kind (`yDrop_iff_numRows`).

`samePitchReadout`: `SamePitchReadout` holds given `ThmPitch`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words

theorem numRows_rotate' (D : Diagram) : numRows (SkewGluing.rotate D) = numRows D := by
  unfold numRows rowSet SkewGluing.rotate
  rw [Finset.image_image]
  have : (Prod.fst ∘ fun x : ℤ × ℤ => -x) = (fun a : ℤ => -a) ∘ Prod.fst := by
    funext x; simp
  rw [this, ← Finset.image_image]
  exact Finset.card_image_of_injective _ neg_injective

theorem numRows_antitranspose' (D : Diagram) : numRows (antitranspose D) = numCols D := by
  rw [antitranspose_eq_rotate_transpose, numRows_rotate']; rfl

/-- A connected diagram of span two is a row (`y₁ = 0`, one row) or a column (`y₁ = 1`, two
rows). -/
theorem dom_e {D : Diagram} (hD : IsConnectedSkew D) (h2 : span D = 2) :
    (wordY D 1 = 0 ∧ numRows D = 1) ∨ (wordY D 1 = 1 ∧ numRows D = 2) := by
  rcases translate_dom_cases hD h2 with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · left
    have hr : IsConnectedSkew rowDom := by decide
    refine ⟨?_, by rw [numRows_translate']; decide⟩
    rw [wordY_translate hr v (by decide)]; decide
  · right
    have hc : IsConnectedSkew colDom := by decide
    refine ⟨?_, by rw [numRows_translate']; decide⟩
    rw [wordY_translate hc v (by decide)]; decide

/-- The adjusted outer diagram of an ordinary chart: the outer, antitransposed in case (b). -/
def adjDiagram (χ : Chart) : Diagram := if χ.ω.case = .b then antitranspose χ.D else χ.D

/-- **The seat kind is the shape of the adjusted outer.**  For an ordinary chart with a domino outer
the parent drops in `Y` exactly when the adjusted outer is a row. -/
theorem yDrop_iff_numRows {B : Diagram} (hB : IsConnectedSkew B) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) {p w : ℕ} (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hw : w < p) (hN : span B = 2 * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) (hD2 : span χ.D = 2)
    (hord : χ.ω.case = .a ∨ χ.ω.case = .b) :
    YDrop B p ↔ numRows (adjDiagram χ) = 1 := by
  rw [yDrop_iff_chart hB hχ hch hper hwid hp hw hN hV]
  have hD := hχ.1
  have hee : wordX χ.D 1 = wordY χ.D 1 := by
    rcases outer_bits hD hD2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  have hsum := span_add_one_eq_numRows_add_numCols hD
  rw [hD2] at hsum
  have hde := dom_e hD hD2
  rcases hord with hc | hc
  · simp only [adjDiagram, hc, chartYDrop]
    simp only [reduceCtorEq, ite_false]
    rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · simp only [adjDiagram, hc, chartYDrop, ite_true]
    rw [numRows_antitranspose', hee]
    rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] <;> omega

theorem adjDiagram_connected {χ : Chart} (h : IsConnectedSkew χ.D) :
    IsConnectedSkew (adjDiagram χ) := by
  unfold adjDiagram
  split_ifs
  · exact isConnectedSkew_antitranspose h
  · exact h

/-- **The same-pitch readout of `lem:probes`** for two domino charts of one pitch with Schur-equal
parents: the charts are both ordinary or both mixed, and in the ordinary case the parents restore
the same kind of seat. -/
theorem samePitchReadout (hThm : ThmPitch) : SamePitchReadout := by
  intro p r PF PH χ χ' hb _
  obtain ⟨hχ, hχ', hs⟩ := hb.pair
  have hr : ∀ c : Chart, c.IsProperLegal → c.IsProperReadoutLegal :=
    fun c h => ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩
  have hper : χ.period.toNat = p := by have := hχ.2; omega
  have hper' : χ'.period.toNat = p := by have := hχ'.2; omega
  have key : ∀ (c c' : Chart), IsProperLegalOfPitch c p → IsProperLegalOfPitch c' p →
      cellSchur c'.parent = cellSchur c.parent → c.ω.case.IsMixed → c'.ω.case.IsMixed := by
    intro c c' h h' hsc hm
    by_contra hnm
    have hp1 : c.period.toNat = p := by have := h.2; omega
    have hp2 : c'.period.toNat = p := by have := h'.2; omega
    have h0 := SkewMarkedFactor.mixed_chart_derivative_zero (hr c h.1) hm (F := c.parent)
      ⟨0, (translate_zero).symm⟩ (k := 1) one_pos
    have h1 := SkewMarkedFactor.ordinary_parent_first_derivative_ne_zero
      (χ := c') ⟨hr c' h'.1, hnm⟩
    rw [one_mul, hp1] at h0
    rw [hp2, hsc] at h1
    exact h1 h0
  have hiff : χ.ω.case.IsMixed ↔ χ'.ω.case.IsMixed :=
    ⟨key χ χ' hχ hχ' hs, key χ' χ hχ' hχ hs.symm⟩
  refine ⟨hiff, fun hmix => ?_⟩
  have hmix' : ¬ χ'.ω.case.IsMixed := fun h => hmix (hiff.mpr h)
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hb.dom hb.dom'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  have hord : ∀ c : Chart, ¬ c.ω.case.IsMixed → c.ω.case = .a ∨ c.ω.case = .b := by
    intro c hc
    revert hc
    cases c.ω.case <;> simp [AttachCase.IsMixed]
  have e1 := yDrop_iff_numRows hFc hχ.1 hch hχ.2 hwid hp2 hw hNF hVF
    (span_eq_two_of_card_two hb.dom.1 hb.dom.2) (hord χ hmix)
  have e2 := yDrop_iff_numRows hHc hχ'.1 hch' hχ'.2 hwid' hp2 hw hNH hVH
    (span_eq_two_of_card_two hb.dom'.1 hb.dom'.2) (hord χ' hmix')
  have hadj : SkewMarkedFactor.adjustedOuter χ = SkewMarkedFactor.adjustedOuter χ' := by
    rw [← SkewMarkedFactor.factor_recovery_outer_primitive (χ := χ) ⟨hr χ hχ.1, hmix⟩,
      ← SkewMarkedFactor.factor_recovery_outer_primitive (χ := χ') ⟨hr χ' hχ'.1, hmix'⟩,
      hper, hper', hs]
  rw [SkewMarkedFactor.adjustedOuter_cellSchur, SkewMarkedFactor.adjustedOuter_cellSchur] at hadj
  have hrows := numRows_eq_of_cellSchur_eq (adjDiagram_connected hb.dom.1)
    (adjDiagram_connected hb.dom'.1) (by simpa only [adjDiagram] using hadj)
  rw [e1, e2, hrows]

end SkewRestorationClock.Domino
