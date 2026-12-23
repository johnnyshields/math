-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeNativeClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeNativeClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeNativeClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeRightClear
import SkewRibbonRecognition.Completion.SourceReductionChannelPeel

/-!
# The native/native channel of the actual source, cleared to `Λ`

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the native/native term is the bilinear form of the two native seeds
against the raised kernel.  It clears to the double sum of a selector row and a selector column
(`e_native_native_clear`), the input of `e_mask_budget_native_native`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeNative

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The cleared native/native channel. -/
noncomputable def eNatNatX (Q : ℤ) (pp qq : Fin (eIM μ V).card) : Lambda :=
  ∑ a, ∑ b, selectorRow (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) pp a *
    nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
      (portYs V) a b *
    selectorCol (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) qq b

include hl hc hph hW hV in
/-- **The native/native channel, cleared.** -/
theorem e_native_native_clear (Q : ℤ) (pp qq : Fin (eIM μ V).card) :
    algebraMap Lambda (FractionRing Lambda) (eNatNatX hl hc hph hW (V := V) Q pp qq) =
      algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
        (eLn hl hc hph hW (V := V) pp * eRaised hl hc hph hW (V := V) Q *
          eRn hl hc hph hW (V := V) qq) () () := by
  classical
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  set Nl := nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) with hNl
  have hdn : f Nl.det ≠ 0 := by
    have := eNatN_det_ne hl hc hph hW (V := V)
    rw [eNatN_eq hl hc hph hW] at this
    have e : (Nl.map f).det = f Nl.det := (RingHom.map_det f Nl).symm
    rwa [e] at this
  have hdet : (Nl.map f).det = f Nl.det := (RingHom.map_det f Nl).symm
  have hNm : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) = Nl.map f := eNatN_eq hl hc hph hW
  have hKm : eRaised hl hc hph hW (V := V) Q =
      (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V)).map f := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> rfl
  have hcol : ∀ j, eRn hl hc hph hW (V := V) qq j () =
      (f Nl.det)⁻¹ * f (selectorCol Nl qq j) := by
    intro j
    have h := eRight_native_part hl hc hph hW (V := V) 1 qq j
    rw [one_smul] at h
    unfold eRn
    rw [h, one_div, hNm, hdet]
  have hrow : ∀ i, eLn hl hc hph hW (V := V) pp () i =
      (f Nl.det)⁻¹ * f (selectorRow Nl pp i) := by
    intro i
    have h := eLeft_native_part hl hc hph hW (V := V) 1 pp i
    rw [one_smul] at h
    unfold eLn
    rw [h, one_div, hNm, hdet]
  have hfin := sum_bilinear_matrix (eLn hl hc hph hW (V := V) pp)
    (eRaised hl hc hph hW (V := V) Q) (eRn hl hc hph hW (V := V) qq)
  rw [← hfin]
  unfold eNatNatX
  simp only [map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hrow a, hcol b, hKm]
  simp only [Matrix.map_apply]
  field_simp
  rw [hNl]
  ring

end nativeNative

end SkewRibbonRecognition
