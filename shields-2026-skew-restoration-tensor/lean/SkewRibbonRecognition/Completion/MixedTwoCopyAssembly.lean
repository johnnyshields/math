-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MixedTwoCopyAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MixedTwoCopyAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MixedTwoCopyAssembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CurrentEqOrdinary

/-!
# The equal two-copy Schur functions at a mixed original upper of positive width

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("In a mixed upper, the
column-two parent has the same two copies as the row-two parent ... Equal whole functions thus
force the same selector ... by area in the mixed cases").

For a mixed original mark the composition maps `Φ_{χ.ω}` and `Φ_{ψ.ω}` agree on `h₂`
(`mixed_compositionMap_hPos_two`), so the row-domino parents of the two marks have equal
functions; a mixed legal mark of positive overlap is the only legal mark of its width on its
diagram (`eq_of_isMixed`), so the second mark is the transfer.

* `mixed_twoCopy_pair`: `cellSchur (twoCopy χ.ω) = cellSchur (twoCopy ψ.ω)`.
* `twoCopy_eq_mixed`: the statement for the transfer.
* `currentEq_of_branch_mixed`: `CurrentEq L` at a mixed original upper.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod

set_option maxHeartbeats 1600000 in
-- the readout lemmas elaborate slowly
theorem mixed_compositionMap_hPos_two {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hmχ : χ.ω.case.IsMixed) (hmψ : ψ.ω.case.IsMixed) :
    compositionMap χ.ω (hPos 2) = compositionMap ψ.ω (hPos 2) := by
  have hχ := h.properF
  have hψ := h.properH
  have cF := h.minF.2.1
  have cH := h.minH.2.1
  have hP : cellSchur χ.parent = cellSchur ψ.parent := by
    obtain ⟨t, ht⟩ := cF
    obtain ⟨t', ht'⟩ := cH
    have := h.schur
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have hψrib : SkewGluing.Plan.IsRibbon ψ.D := by
    have := equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)
    exact isRibbon_of_interior_empty hψ.1 this.2.2
  obtain ⟨hE, hDs⟩ := mixed_readout hχ hψ hmχ hmψ h.ribbon hψrib hp hP
  have hN := mixed_normalizer_eq hχ hψ hmχ hmψ h.ribbon hψrib hp hP
  have hΦ : compositionMap χ.ω (cellSchur χ.D) = compositionMap ψ.ω (cellSchur χ.D) := by
    rw [compositionMap_cellSchur hχ.2.2.2 hχ.1, hDs,
      compositionMap_cellSchur hψ.2.2.2 hψ.1, hN]
    congr 1
  have h1 : compositionMap χ.ω (hPos 1) = compositionMap ψ.ω (hPos 1) := by
    rw [compositionMap_h_one, compositionMap_h_one, hE]
  have h2 : (elem 2 : Lambda) = hPos 1 ^ 2 - hPos 2 := by
    rw [elem_two_eq, pPoly_one]
  have hrel : hPos 1 ^ 2 = hPos 2 + elem 2 := by rw [h2]; ring
  rcases hDdom.cellSchur with h0 | h0
  · rw [h0] at hΦ; exact hΦ
  · rw [h0] at hΦ
    have : (hPos 2 : Lambda) = hPos 1 ^ 2 - elem 2 := by rw [hrel]; ring
    rw [this]
    simp only [map_sub, map_pow, h1, hΦ]

set_option maxHeartbeats 1600000 in
-- the readout lemmas elaborate slowly
theorem mixed_twoCopy_pair {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hmχ : χ.ω.case.IsMixed) (hmψ : ψ.ω.case.IsMixed) :
    cellSchur (Comparison.twoCopy χ.ω) = cellSchur (Comparison.twoCopy ψ.ω) := by
  have hχ := h.properF
  have hψ := h.properH
  have hrow : IsDomino Comparison.row2 := isDomino_row2
  have hr2 : cellSchur Comparison.row2 = hPos 2 := by rw [row2_eq_rowCells]; exact cellSchur_rowTwo'
  have hΦ := mixed_compositionMap_hPos_two h hp hDdom hmχ hmψ
  have key : fullNormalizer χ.ω Comparison.row2 * cellSchur (χ.ω.compose Comparison.row2) =
      fullNormalizer ψ.ω Comparison.row2 * cellSchur (ψ.ω.compose Comparison.row2) := by
    rw [← compositionMap_cellSchur hχ.2.2.2 hrow.connected,
      ← compositionMap_cellSchur hψ.2.2.2 hrow.connected, hr2]
    exact hΦ
  exact probe_functions_eq hχ.2.2.2 hψ.2.2.2 hp hrow hrow key

set_option maxHeartbeats 1600000 in
-- the readout lemmas elaborate slowly
theorem twoCopy_eq_mixed {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hmχ : χ.ω.case.IsMixed) (hwid : ψ.ω.width = χ.ω.width) {η₂ : MarkedInner}
    (hη : η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) {U : Diagram} {t' : ℤ × ℤ}
    (hU : η₂.E = translate t' U) (s0 : ℤ × ℤ) (hwpos : 0 < χ.ω.width)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize U) (χ.ω.translate s0).W (χ.ω.translate s0).v
      (χ.ω.translate s0).case).IsLegal) :
    cellSchur (Comparison.twoCopy (χ.ω.translate s0)) =
      cellSchur (Comparison.twoCopy (MarkedInner.mk (SkewGluing.normalize U)
        (χ.ω.translate s0).W (χ.ω.translate s0).v (χ.ω.translate s0).case)) := by
  classical
  have hχ := h.properF
  have hψ := h.properH
  have cF := h.minF.2.1
  have cH := h.minH.2.1
  have hmψ : ψ.ω.case.IsMixed := (same_category hχ hψ cF cH h.schur hp).mp hmχ
  obtain ⟨H', ψ', h', hψ', hp', hwid', hmψ'⟩ : ∃ (H' : Diagram) (ψ' : Chart),
      OriginalCharts n F H' χ ψ' ∧ ψ'.ω = η₂ ∧ χ.period = ψ'.period ∧
      ψ'.ω.width = χ.ω.width ∧ ψ'.ω.case.IsMixed := by
    rcases hη with rfl | rfl
    · exact ⟨H, ψ, h, rfl, hp, hwid, hmψ⟩
    · refine ⟨SkewGluing.rotate H, ψ.rotate, originalCharts_rotate_second h, rfl, ?_, ?_, ?_⟩
      · change χ.period = ψ.ω.rotate.period; rw [MarkedInner.period_rotate]; exact hp
      · change ψ.ω.rotate.width = _; rw [MarkedInner.width_rotate]; exact hwid
      · change (ψ.ω.rotate.case).IsMixed
        rw [MarkedInner.rotate_case]
        revert hmψ
        cases hc : ψ.ω.case <;> simp [AttachCase.rotate, AttachCase.IsMixed]
  have hpair := mixed_twoCopy_pair h' hp' hDdom hmχ hmψ'
  rw [hψ'] at hpair hwid' hmψ'
  have hη₂l : η₂.IsLegal := by rw [← hψ']; exact h'.properH.2.2.2
  set ω₀ := χ.ω.translate s0 with hω₀
  set ω₁ := MarkedInner.mk (SkewGluing.normalize U) ω₀.W ω₀.v ω₀.case with hω₁
  have hwpos' : 0 < ω₀.width := by rw [hω₀, MarkedInner.width_translate]; exact hwpos
  have hWne : ω₀.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hW
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    omega
  set η' := η₂.translate (-(sw U) - t') with hη'
  have hη'l : η'.IsLegal := MarkedInner.isLegal_translate _ hη₂l
  have hη'W : η'.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hW
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    rw [hη', MarkedInner.width_translate, hwid'] at this
    omega
  have hE : η'.E = ω₁.E := by
    rw [hη', MarkedInner.translate_E, hU, translate_translate]
    change _ = SkewGluing.normalize U
    unfold SkewGluing.normalize
    congr 1; abel
  have hw : η'.width = ω₁.width := by
    rw [hη', MarkedInner.width_translate, hwid', hω₁]
    change _ = ω₀.width
    rw [hω₀, MarkedInner.width_translate]
  have hmix1 : ω₁.case.IsMixed := by
    change ω₀.case.IsMixed
    exact hmχ
  have heq : η' = ω₁ :=
    MarkedInner.IsLegal.eq_of_isMixed hU0 hη'l hWne hη'W hE hw hmix1
  rw [hω₀, cellSchur_twoCopy_translate] at *
  rw [← heq, hη', cellSchur_twoCopy_translate]
  exact hpair

end SkewRibbonRecognition
