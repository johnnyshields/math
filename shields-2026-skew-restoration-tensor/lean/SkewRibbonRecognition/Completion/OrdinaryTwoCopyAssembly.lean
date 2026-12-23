-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdinaryTwoCopyAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdinaryTwoCopyAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdinaryTwoCopyAssembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdinaryTransferPair
import SkewRibbonRecognition.Boundary.CrossedCover

/-!
# The equal two-copy Schur functions at an ordinary original upper of positive width

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("After this transfer the
selectors agree ... Equal whole functions thus force the same selector by row count in the ordinary
cases").

For original charts with an ordinary mark of positive width on a domino outer and a second source
`η₂ = ψ.ω` or `ψ.ω.rotate` on a translate of `U`, the original upper mark carried to `normalize`
and its transfer `ω₁` to `normalize U` have the same two-copy Schur function.

* `twoCopy_eq_ordinary`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewMarkedFactor SkewRibbonPeriod

set_option maxHeartbeats 1600000 in
-- the readout lemmas elaborate slowly
theorem twoCopy_eq_ordinary {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hoχ : χ.ω.IsOrdinary) (hwid : ψ.ω.width = χ.ω.width) {η₂ : MarkedInner}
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
  have hmixψ : ¬ ψ.ω.case.IsMixed := by
    intro hm
    exact hoχ ((same_category hχ hψ cF cH h.schur hp).mpr hm)
  -- the second chart, rotated or not, as original charts with ordinary second mark `η₂`
  obtain ⟨H', ψ', h', hψ', hp', hwid', hoψ'⟩ : ∃ (H' : Diagram) (ψ' : Chart),
      OriginalCharts n F H' χ ψ' ∧ ψ'.ω = η₂ ∧ χ.period = ψ'.period ∧
      ψ'.ω.width = χ.ω.width ∧ ψ'.ω.IsOrdinary := by
    rcases hη with rfl | rfl
    · exact ⟨H, ψ, h, rfl, hp, hwid, hmixψ⟩
    · refine ⟨SkewGluing.rotate H, ψ.rotate, originalCharts_rotate_second h, rfl, ?_, ?_, ?_⟩
      · change χ.period = ψ.ω.rotate.period; rw [MarkedInner.period_rotate]; exact hp
      · change ψ.ω.rotate.width = _; rw [MarkedInner.width_rotate]; exact hwid
      · change ¬ ψ.ω.rotate.case.IsMixed
        rw [MarkedInner.rotate_case]
        intro hm
        exact hmixψ (by
          cases hc : ψ.ω.case <;> simp_all [AttachCase.rotate, AttachCase.IsMixed])
  obtain ⟨DH, hDH, hroutψ, hs⟩ := ordinary_twoCopy_pair h' hp' hDdom hoχ hoψ'
  rw [hψ'] at hroutψ
  have hη₂l : η₂.IsLegal := by rw [← hψ']; exact h'.properH.2.2.2
  rw [hψ'] at hwid' hoψ'
  set ω₀ := χ.ω.translate s0 with hω₀
  set ω₁ := MarkedInner.mk (SkewGluing.normalize U) ω₀.W ω₀.v ω₀.case with hω₁
  have hs' : cellSchur (Comparison.twoCopy ω₀) = cellSchur (η₂.compose DH) := by
    rw [hω₀, cellSchur_twoCopy_translate, hψ'] at *
    exact hs
  have hr2 : cellSchur Comparison.row2 = hPos 2 := by rw [row2_eq_rowCells]; exact cellSchur_rowTwo'
  have inj := (schurInvolution_involutive : Function.Involutive schurInvolution).injective
  have hDHs : cellSchur DH = if η₂.case = .b then
      schurInvolution (if ω₀.case = .b then schurInvolution (hPos 2) else hPos 2)
      else (if ω₀.case = .b then schurInvolution (hPos 2) else hPos 2) := by
    unfold readoutOuter at hroutψ
    rw [hr2] at hroutψ
    have hc0 : ω₀.case = χ.ω.case := rfl
    rw [hc0]
    by_cases hb : η₂.case = .b <;> by_cases hb2 : χ.ω.case = .b <;>
      simp only [hb, hb2, if_true, if_false] at hroutψ ⊢
    · exact inj (by rw [hroutψ, schurInvolution_involutive])
    · exact inj (by rw [hroutψ, schurInvolution_involutive])
    · rw [← hroutψ]
    · exact hroutψ
  have hwpos' : 0 < ω₀.width := by rw [hω₀, MarkedInner.width_translate]; exact hwpos
  have hWne : ω₀.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hW
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    omega
  have hη₂w : η₂.width = χ.ω.width := hwid'
  have hη'W : (η₂.translate (-(sw U) - t')).W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hW
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    rw [MarkedInner.width_translate, hη₂w] at this
    omega
  exact ordinary_twoCopy_transfer (η := η₂) (η' := η₂.translate (-(sw U) - t')) hDH rfl
    (by
      rw [MarkedInner.translate_E, hU, translate_translate]
      change _ = SkewGluing.normalize U
      unfold SkewGluing.normalize
      congr 1; abel)
    hWne hη₂l hU0 hη'W
    (by rw [MarkedInner.width_translate, hη₂w, hω₁]; change _ = ω₀.width; rw [hω₀, MarkedInner.width_translate])
    rfl hs' hDHs

end SkewRibbonRecognition
