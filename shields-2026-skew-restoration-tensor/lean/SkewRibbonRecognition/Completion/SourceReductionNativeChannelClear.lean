-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannelClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannelClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannelClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSelectorBridge
import SkewRibbonRecognition.Completion.SourceReductionChannelScalar

/-!
# The native parts of the records of the actual source, as cleared selectors

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): for the source `E = V ∘_μ J`, the native part
`(η det 𝖳) · e_p E_N` of the left record and `(η det 𝖳) · E_N e_q` of the right record are the
images of the cleared selectors `selectorRow N p`, `selectorCol N q` of `N = nativeNΛ …`, times the
explicit scalar `η det 𝖳 / det N` (`eLeft_native_part`, `eRight_native_part`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeClear

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram}

/-- The native matrix of the source is the image of `nativeNΛ`. -/
theorem eNatN_eq :
    natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V) =
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).map
        (algebraMap Lambda (FractionRing Lambda)) := by
  ext i j; rfl

/-- The native determinant of the source is nonzero. -/
theorem eNatN_det_ne :
    (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V)).det ≠ 0 :=
  nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
    (eCM_card hl hc hph hW V) (eHB hl hc hph hW) (eHC hl hc hph hW)

/-- **Native-left part of the left record.**  Any scalar `c` times `e_p E_N` is `c / det N` times
the image of the cleared selector row. -/
theorem eLeft_native_part (c : FractionRing Lambda) (p : Fin (eIM μ V).card)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    (c • (rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
        borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V)) (Fin (betaX V).card))) () a =
      c / (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V)).det *
        algebraMap Lambda (FractionRing Lambda)
          (selectorRow (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) p a) := by
  have hne := eNatN_det_ne hl hc hph hW (V := V)
  have h := det_smul_rowSel_borderE (K := FractionRing Lambda)
    (κ := Fin (betaX V).card)
    (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) (by
      rw [← eNatN_eq hl hc hph hW]; exact hne) p a
  rw [← eNatN_eq hl hc hph hW] at h
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  rw [← h]
  field_simp

/-- **Native-right part of the right record.** -/
theorem eRight_native_part (c : FractionRing Lambda) (q : Fin (eIM μ V).card)
    (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    (c • (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V)) (Fin (betaX V).card) *
        colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl q))) b () =
      c / (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V)).det *
        algebraMap Lambda (FractionRing Lambda)
          (selectorCol (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) q b) := by
  have hne := eNatN_det_ne hl hc hph hW (V := V)
  have h := det_smul_borderE_colSel (K := FractionRing Lambda)
    (κ := Fin (betaX V).card)
    (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) (by
      rw [← eNatN_eq hl hc hph hW]; exact hne) q b
  rw [← eNatN_eq hl hc hph hW] at h
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  rw [← h]
  field_simp

end nativeClear

end SkewRibbonRecognition
