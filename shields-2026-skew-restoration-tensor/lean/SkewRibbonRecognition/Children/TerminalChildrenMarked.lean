-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/TerminalChildrenMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/TerminalChildrenMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/TerminalChildrenMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.TerminalChildren
import SkewRibbonRecognition.Cofaces.ActiveDichotomyMarked

/-!
# The terminal children with mark factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:transpose`: the cut
children of a terminal `G`- or `P`-pair when the coface relation carries a ratio `m₁ / m₂` of mark
factors of ceiling at most `v` below the inputs.  The equal-children step is
`child_equality_ceiling_signed`.

* `terminal_children_marked`, `terminal_P_children_marked`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Finset Comparison

theorem terminal_children_marked {J : Diagram} (hJ : IsConnectedSkew J) (jk : Fin (cellProfile J).1)
    (jk' : Fin (cellProfile (SkewGluing.rotate J)).1) {c : ℚ}
    {v : ℕ} {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters v)
    (hm₂v : m₂ ∈ lowLetters v) (hvj : (v : ℤ) < properCols (cellProfile J).2 jk)
    (hvk : (v : ℤ) < properCols (cellProfile (SkewGluing.rotate J)).2 jk')
    (heq : cofaceG (cellProfile (SkewGluing.rotate J)).2 jk' =
      (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) * cofaceG (cellProfile J).2 jk) :
    ∃ (h : ℕ) (S T : Diagram),
      SignedCuts J h (span J - h) (properCols (cellProfile J).2 jk).toNat
        (span J - (properCols (cellProfile (SkewGluing.rotate J)).2 jk').toNat) S T ∧
      cellSchur S = cellSchur T ∧ S.card < J.card ∧ T.card < J.card ∧
      properCols (cellProfile J).2 jk ≤ h ∧
      properCols (cellProfile (SkewGluing.rotate J)).2 jk' ≤ h ∧ h < span J := by
  have hR := isConnectedSkew_rotate hJ
  obtain ⟨S, A, e, hS, hjS, hSN, hSX, hSY, hScard, hA, hAsp, hG⟩ := coface_G_child hJ jk
  obtain ⟨S', A', e', hS', hjS', hSN', hSX', hSY', hScard', hA', hAsp', hG'⟩ :=
    coface_G_child hR jk'
  rw [hG, hG'] at heq
  have hst := child_equality_ceiling_signed hS' hS hA' hA hAsp' hAsp (by omega) (by omega) hm₁ hm₂
    hm₁v hm₂v e' e heq
  have hspan : span S' = span S := span_eq_of_cellSchur_eq hS' hS hst
  rw [span_rotate] at hSN'
  set h := span S with hhdef
  set N := span J with hNdef
  set j := properCols (cellProfile J).2 jk with hjdef
  set k := properCols (cellProfile (SkewGluing.rotate J)).2 jk' with hkdef
  have hj0 : 0 < j := properCols_pos _ _
  have hk0 : 0 < k := properCols_pos _ _
  have hpos : 0 < span S' := by have := span_pos hS'; omega
  have hNpos : 0 < N := by omega
  refine ⟨h, S, SkewGluing.rotate S', ⟨hS, isConnectedSkew_rotate hS', by omega, rfl,
    by rw [span_rotate, hspan], fun x hx => hSX x hx, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩, by rw [cellSchur_rotate, hst], hScard, ?_, hjS, by omega, by omega⟩
  · rw [hSY x hx]
    congr 2
    exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩
  · rw [closedX_rotate hS' hpos (by omega), hspan, hSY' (h - x) (by omega),
      closedY_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]
    congr 2
    exact propext ⟨fun h1 => by omega, fun h1 => by omega⟩
  · rw [closedY_rotate hS' hpos (by omega), hspan, hSX' (h - x) (by omega),
      closedX_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]
  · rw [Chart.card_rotate]; rw [Chart.card_rotate] at hScard'; exact hScard'

theorem terminal_P_children_marked {J : Diagram} (hJ : IsConnectedSkew J) {a a' : ℤ} (ha0 : 0 < a)
    (hne : ∀ i, (cellProfile J).2.xi i ≠ a) (haN : a < (cellProfile J).2.xi 0) (ha0' : 0 < a')
    (hne' : ∀ i, (cellProfile (SkewGluing.rotate J)).2.xi i ≠ a')
    (haN' : a' < (cellProfile (SkewGluing.rotate J)).2.xi 0) {c : ℚ}
    {v : ℕ} {m₁ m₂ : Lambda} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁v : m₁ ∈ lowLetters v)
    (hm₂v : m₂ ∈ lowLetters v) (hva : (v : ℤ) < a) (hva' : (v : ℤ) < a')
    (heq : cofaceP (cellProfile (SkewGluing.rotate J)).2 a' =
      (c : FractionRing Lambda) * (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) * cofaceP (cellProfile J).2 a) :
    ∃ (h : ℕ) (S T : Diagram),
      SignedCuts (antitranspose J) h (span J - h) a.toNat (span J - a'.toNat) S T ∧
      cellSchur S = cellSchur T ∧ S.card < J.card ∧ T.card < J.card ∧
      a ≤ h ∧ a' ≤ h ∧ h < span J := by
  have hR := isConnectedSkew_rotate hJ
  obtain ⟨S, A, e, hS, haS, hSN, hSX, hSY, hScard, hA, hAsp, hP⟩ := coface_P_child hJ ha0 hne haN
  obtain ⟨S', A', e', hS', haS', hSN', hSX', hSY', hScard', hA', hAsp', hP'⟩ :=
    coface_P_child hR ha0' hne' haN'
  rw [hP, hP'] at heq
  have hst := child_equality_ceiling_signed hS' hS hA' hA hAsp' hAsp (by omega) (by omega) hm₁ hm₂
    hm₁v hm₂v e' e heq
  have hspan : span S' = span S := span_eq_of_cellSchur_eq hS' hS hst
  rw [span_rotate] at hSN'
  set h := span S with hhdef
  set N := span J with hNdef
  have hpos : 0 < span S' := by have := span_pos hS'; omega
  have hNpos : 0 < N := by omega
  have hRS' := isConnectedSkew_rotate hS'
  refine ⟨h, antitranspose S, antitranspose (SkewGluing.rotate S'),
    ⟨isConnectedSkew_antitranspose hS, isConnectedSkew_antitranspose hRS',
      by rw [span_antitranspose]; omega,
      span_antitranspose, by rw [span_antitranspose, span_rotate, hspan],
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    by rw [cellSchur_antitranspose, cellSchur_antitranspose, cellSchur_rotate, hst],
    by rw [card_antitranspose]; exact hScard,
    by rw [card_antitranspose, Chart.card_rotate]; rw [Chart.card_rotate] at hScard'; exact hScard',
    haS, by rw [← hspan]; exact haS', hSN⟩
  · rw [closedX_antitranspose hS hx, closedX_antitranspose hJ (by omega), hSY x hx]
  · rw [closedY_antitranspose hS hx, closedY_antitranspose hJ (by omega), hSX x hx]
    have e : ((x : ℤ) = a) ↔ x = a.toNat := ⟨fun h1 => by omega, fun h1 => by omega⟩
    simp only [e]; ring
  · rw [closedX_antitranspose hRS' (by rw [span_rotate, hspan]; exact hx),
      closedX_antitranspose hJ (by omega), closedY_rotate hS' hpos (by rw [hspan]; exact hx),
      hspan, hSX' (h - x) (by omega), closedX_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]
    have e : (((h - x : ℕ) : ℤ) = a') ↔ x + (N - h) = N - a'.toNat :=
      ⟨fun h1 => by omega, fun h1 => by omega⟩
    simp only [e]; ring
  · rw [closedY_antitranspose hRS' (by rw [span_rotate, hspan]; exact hx),
      closedY_antitranspose hJ (by omega), closedX_rotate hS' hpos (by rw [hspan]; exact hx),
      hspan, hSY' (h - x) (by omega), closedY_rotate hJ hNpos (by omega)]
    rw [show N - (h - x) = x + (N - h) by omega]

end SkewRibbonRecognition
