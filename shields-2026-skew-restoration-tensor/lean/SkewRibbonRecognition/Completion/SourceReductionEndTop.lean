-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionEndTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionEndTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionEndTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMarkedTop
import SkewRibbonRecognition.Completion.SourceReductionExtremeCramer
import SkewRibbonRecognition.Completion.SourceReductionStarMark

/-!
# The leading forms of the marked end factors

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): for the actual source `E` of an ordinary finer, the weight-zero part of the cleared row
at a marked native position `a` (respectively of the cleared column) is the weight-zero part of
`det N` times the coordinate `L_W` (respectively `R_W`) of the one-port row (respectively column)
at that position (`e_ellNum_top_marked`, `e_uNum_top_marked`); at the port of the row itself the
cleared row is `det N` and the coordinate is `1` (`e_ellNum_top_port`, `e_uNum_top_port`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section endTop

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram}

include hl hc hph hW in
theorem ordinary_B_ne_zero_Λ : jtDet hh (cutBp μ) (cutCp μ t) ≠ 0 := fun h => by
  have := ordinary_B_ne_zero hl hc hph hW
  rw [jtDet_hΛ_eq, h, map_zero] at this
  exact this rfl

include hl hc hph hW in
/-- **The leading form of the cleared row at a marked native position.** -/
theorem e_ellNum_top_marked (x : Fin (betaX V).card) (hXM : portXs V x ≤ span V)
    (a : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ))
      (2 * portXs V x)).card + a) :
    algebraMap Lambda (FractionRing Lambda)
        (ztop (pivW μ.period μ.width)  0
          (ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x (Sum.inl q))) =
      algebraMap Lambda (FractionRing Lambda)
          (ztop (pivW μ.period μ.width) 0
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) *
        markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) (Sum.inl a) := by
  obtain ⟨hr, -⟩ := period_span hl
  obtain ⟨hs0, hs, -, -, -, -⟩ := eHyps hl hc hph hW
  have d := ordinaryNativeData hl hc hph hW
  rw [markLW_native]
  exact ztop_onePortL d.hcp (ordinary_B_ne_zero_Λ hl hc hph hW) (by omega) d.hv0 d.hv d.hp d.hp'
    hs0 hs a (e_ellNum_marked hl hc hph hW x hXM a q hq)

include hl hc hph hW in
/-- **The leading form of the cleared column at a marked native position.** -/
theorem e_uNum_top_marked (y : Fin (betaX V).card) (hYM : portYs V y ≤ span V)
    (a : Fin (cutBp μ).card) (p : Fin (eIM μ V).card)
    (hp : (p : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ))
      (2 * portYs V y)).card + a) :
    algebraMap Lambda (FractionRing Lambda)
        (ztop (pivW μ.period μ.width) 0
          (uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y (Sum.inl p))) =
      algebraMap Lambda (FractionRing Lambda)
          (ztop (pivW μ.period μ.width) 0
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) *
        markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) (Sum.inl a) := by
  obtain ⟨hr, -⟩ := period_span hl
  obtain ⟨-, -, -, ht0, ht, -⟩ := eHyps hl hc hph hW
  have d := ordinaryNativeData hl hc hph hW
  rw [markRW_native]
  exact ztop_onePortU d.hcp (ordinary_B_ne_zero_Λ hl hc hph hW) (by omega) d.hv0 d.hv d.hp d.hp'
    ht0 ht a (e_uNum_marked hl hc hph hW y hYM a p hp)

include hl hc hph hW in
/-- **The leading form of the cleared row at its own port.** -/
theorem e_ellNum_top_port (x : Fin (betaX V).card) :
    algebraMap Lambda (FractionRing Lambda)
        (ztop (pivW μ.period μ.width) 0
          (ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x (Sum.inr x))) =
      algebraMap Lambda (FractionRing Lambda)
          (ztop (pivW μ.period μ.width) 0
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) *
        markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) (Sum.inr ()) := by
  rw [markLW_selected, mul_one]
  simp [ellNum]

include hl hc hph hW in
/-- **The leading form of the cleared column at its own port.** -/
theorem e_uNum_top_port (y : Fin (betaX V).card) :
    algebraMap Lambda (FractionRing Lambda)
        (ztop (pivW μ.period μ.width) 0
          (uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y (Sum.inr y))) =
      algebraMap Lambda (FractionRing Lambda)
          (ztop (pivW μ.period μ.width) 0
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) *
        markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) (Sum.inr ()) := by
  rw [markRW_selected, mul_one]
  simp [uNum]

end endTop

end SkewRibbonRecognition
