/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HHStrip.lean (neutral strip)
import SkewRestorationClock.Domino.HHChart
import SkewRestorationClock.Domino.DominoWords
import SkewRestorationClock.Domino.NeutralSquare

/-!
# The domino strip of an HH chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`).

`dominoStrip_HH`: for a connected diagram `B` of span `2p + w` of HH type (hypotheses of
`hh_chart_word_facts`) and a cyclic padded inverse `L` of the phase square of its neutral phases,
the `DominoStrip` over the generic heat of the profile of `B` exists, with the restored seat the Y
slot `t`.  The cyclic padded inverse (that is, the invertibility of the phase square at `t = 0`) is
the remaining input.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

theorem wordX_cellProfile {B : Diagram} (hB : IsConnectedSkew B) (k : ℕ) :
    wordX B k = wordX (cellProfile B).2.cells k := by
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  conv_lhs => rw [hv]
  exact wordX_translate v (cellProfile B).2.isConnectedSkew_cells k

theorem wordY_cellProfile {B : Diagram} (hB : IsConnectedSkew B) (k : ℕ) :
    wordY B k = wordY (cellProfile B).2.cells k := by
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  conv_lhs => rw [hv]
  exact wordY_translate v (cellProfile B).2.isConnectedSkew_cells k

theorem span_cellProfile {B : Diagram} (hB : IsConnectedSkew B) :
    Prof.span (cellProfile B).2 = span B := by
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  conv_rhs => rw [hv]
  rw [SkewGluing.span_translate]
  exact (SkewRestorationClock.Operators.Prof.span_cells (P := (cellProfile B).2)).symm

theorem heightB_cellProfile {B : Diagram} (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B) :
    heightB (cellProfile B).2.cells k = heightB B k := by
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have hc := (cellProfile B).2.isConnectedSkew_cells
  have hsp : span (cellProfile B).2.cells = span B := by
    conv_rhs => rw [hv]
    rw [SkewGluing.span_translate]
  have := heightB_translate hc v (k := k) (by omega)
  rw [← hv] at this
  exact this.symm

/-- **The domino strip of an HH chart.** -/
theorem dominoStrip_HH {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2)
    (hHH : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf B → χ.period = p → χ.ω.width = w →
      span χ.D = 2 → χ.ω.case = AttachCase.a ∧ wordX χ.D 1 = 0 ∧ wordY χ.D 1 = 0) :
    ∃ S : DominoStrip LambdaField p jtSeries, S.m = Prof.span (cellProfile B).2 := by
  obtain ⟨t, ht, hY, hX, hs, hz, hH1, hH2⟩ := hh_chart_word_facts hB hp hw hN hV hHH
  have hm : 2 * p ≤ Prof.span (cellProfile B).2 := by rw [span_cellProfile hB, hN]; omega
  have hsp := span_cellProfile hB
  obtain ⟨L, hL⟩ := exists_cyclic_paddedInverse (cellProfile B).2 (by omega) hm
    (by rw [heightB_cellProfile hB (by omega)]; exact hH1)
    (by rw [heightB_cellProfile hB (by omega)]; exact hH2)
  refine ⟨DominoStrip.ofWords (cellProfile B).2 (by omega) hm L ⟨t, ht⟩ hL ?_ ?_ ?_ ?_, rfl⟩
  · intro k hk h1 h0
    rw [← wordY_cellProfile hB] at h1 ⊢
    exact hY k hk h1 h0
  · intro i hi
    rw [← wordX_cellProfile hB] at hi ⊢
    exact hX i i.2 hi
  · rw [← wordY_cellProfile hB]; exact hs
  · rw [← wordY_cellProfile hB]; exact hz

end SkewRestorationClock.Domino
