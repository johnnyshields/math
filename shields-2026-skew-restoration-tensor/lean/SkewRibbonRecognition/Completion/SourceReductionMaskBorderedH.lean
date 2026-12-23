-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBorderedH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBorderedH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBorderedH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskChannels
import SkewRibbonRecognition.Completion.SourceReductionMaskBordered
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecordsH

/-!
# The restoration kernel of the actual source

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): for the actual source `E = V ∘_μ J` of an ordinary finer the bordered matrix `𝐌` is
`eBorderedH`; its restoration kernel for a raised matrix `K` is `eKernelH K = V₀ K U₀`, with entries
`ℓ_x K u_y`; and the main channel of `𝐌⁻¹ K 𝐌⁻¹` is the normalized kernel
`(η 𝖱)⁻¹ (V₀ K U₀) 𝖲⁻¹` conjugated by the coarse matrix `𝖳` (`e_main_channelH`), whose `(x, y)` entry is
`(η ρ_x)⁻¹ σ_y⁻¹ ℓ_x K u_y` (`eNormKernel_applyH`), the `ε (BC)^{x-y}` normalization of the paper.
`e_four_channelsH` splits `𝐌⁻¹ K 𝐌⁻¹` into the main, native-left, native-right and native/native
channels.  `eRaisedH Q` is the raised bordered matrix `(h_{Q + row - col})` in the complete
native-plus-port orders.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section bordered

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
  {V : Diagram} (hV : IsConnectedSkew V)

/-- The raised bordered matrix `K_Q = (h_{Q + row - col})` in the complete native-plus-port
orders. -/
noncomputable def eRaisedH (Q : ℤ) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  Matrix.of fun a b => hΛ (Q + eRows (μ := μ) (s := s) V a -
    eColsH (μ := μ) (s := s) (t := t) V hl hc hph b)

/-- The restoration kernel `V₀ K U₀` of the actual source: entry `(x, y)` is `ℓ_x K u_y`. -/
noncomputable def eKernelH (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    Matrix (Fin (betaX V).card) (Fin (betaX V).card) (FractionRing Lambda) :=
  restoreKernel (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_cardH hl hc hph V))
    (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
    (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V) (portXs V) s) K

/-- The normalized kernel `(η 𝖱)⁻¹ (V₀ K U₀) 𝖲⁻¹`. -/
noncomputable def eNormKernelH (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    Matrix (Fin (betaX V).card) (Fin (betaX V).card) (FractionRing Lambda) :=
  (eEta (μ := μ) (s := s) (t := t) •
      natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
    eKernelH hl hc hph (V := V) K *
    (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹

/-- **The normalization of the kernel entries.** -/
theorem eNormKernel_applyH (hη : eEta (μ := μ) (s := s) (t := t) ≠ 0) (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) (x y : Fin (betaX V).card) :
    eNormKernelH hl hc hph (V := V) K x y =
      (eEta (μ := μ) (s := s) (t := t) *
          nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V x))⁻¹ *
        eKernelH hl hc hph (V := V) K x y *
        (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V y))⁻¹ := by
  unfold eNormKernelH natR natS
  have h : (eEta (μ := μ) (s := s) (t := t) •
      diagonal fun a => nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V a)) =
      diagonal fun a => eEta (μ := μ) (s := s) (t := t) *
        nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V a) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  have hρ := fun a => nativeRho_ne_zero hΛ (eHBH hl hc hph) (eHCH hl hc hph) (portXs V a)
  have hσ := fun b => nativeSigma_ne_zero hΛ (eHBH hl hc hph) (eHCH hl hc hph) (portYs V b)
  rw [h, diagonal_inv_of_ne _ (fun a => mul_ne_zero hη (hρ a)), diagonal_inv_of_ne _ hσ,
    Matrix.mul_diagonal]
  simp [Matrix.diagonal_mul]

/-- **The four channels of the actual source.** -/
theorem e_four_channelsH (hM : IsUnit (eBorderedH hl hc hph V).det)
    (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    (eBorderedH hl hc hph V)⁻¹ * K * (eBorderedH hl hc hph V)⁻¹ =
      colsU0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
        (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
        (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
        eKernelH hl hc hph (V := V) K *
        (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
        rowsV0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
            (portXs V) s) +
      (nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V)) * K *
          colsU0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
          (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
              (portXs V) s)
            (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
          rowsV0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
              (portXs V) s) +
        colsU0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
          (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
              (portXs V) s)
            (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
          rowsV0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
              (portXs V) s) * K *
          nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V))) +
        nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V)) * K *
          nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_cardH hl hc hph V)) := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have hNdet : (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_cardH hl hc hph V)).det ≠ 0 :=
    nat_det_ne (ordinaryNativeDataH hl hc hph) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph)
  set N := natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_cardH hl hc hph V) with hNd
  set Q0 := natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t with hQd
  set P := natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
    (portXs V) s with hPd
  set H := natH hΛ μ.period (portXs V) (portYs V) s t with hHd
  have hN : IsUnit N.det := isUnit_iff_ne_zero.2 hNdet
  have hb : eBorderedH hl hc hph V = fromBlocks N Q0 P H := rfl
  have hM' := hM
  haveI := invertibleOfIsUnitDet _ hN
  rw [hb, Matrix.det_fromBlocks₁₁] at hM'
  have hS : IsUnit (schurC N Q0 P H).det := by
    have := isUnit_of_mul_isUnit_right hM'
    simpa [schurC, Matrix.invOf_eq_nonsing_inv] using this
  rw [hb]
  exact four_channels N Q0 P H hN hS K

include hV in
/-- **The main channel is the normalized kernel conjugated by the coarse matrix `𝖳`**:
`Z⁻¹ (V₀ K U₀) Z⁻¹ = 𝖲⁻¹ 𝖳⁻¹ [(η 𝖱)⁻¹ (V₀ K U₀) 𝖲⁻¹] 𝖳⁻¹ (η 𝖱)⁻¹`, `Z = η 𝖱 𝖳 𝖲`. -/
theorem e_main_channelH (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
        eKernelH hl hc hph (V := V) K *
      (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ =
      (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
        (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t)⁻¹ *
        eNormKernelH hl hc hph (V := V) K *
        (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t)⁻¹ *
        (eEta (μ := μ) (s := s) (t := t) •
          natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have key := nat_schur (ordinaryNativeDataH hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph) (eHAH hl hc hph)
  have hZ : schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t) =
      (eEta (μ := μ) (s := s) (t := t) •
          natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)) *
        natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t *
        natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V) := by
    rw [key, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hZ, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  unfold eNormKernelH
  simp only [Matrix.mul_assoc]

end bordered

end SkewRibbonRecognition
