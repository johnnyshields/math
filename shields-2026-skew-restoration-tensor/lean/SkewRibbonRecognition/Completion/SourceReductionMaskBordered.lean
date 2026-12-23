-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBordered.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBordered.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBordered.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskChannels
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# The restoration kernel of the actual source

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): for the actual source `E = V ∘_μ J` of an ordinary finer the bordered matrix `𝐌` is
`eBordered`; its restoration kernel for a raised matrix `K` is `eKernel K = V₀ K U₀`, with entries
`ℓ_x K u_y`; and the main channel of `𝐌⁻¹ K 𝐌⁻¹` is the normalized kernel
`(η 𝖱)⁻¹ (V₀ K U₀) 𝖲⁻¹` conjugated by the coarse matrix `𝖳` (`e_main_channel`), whose `(x, y)` entry is
`(η ρ_x)⁻¹ σ_y⁻¹ ℓ_x K u_y` (`eNormKernel_apply`), the `ε (BC)^{x-y}` normalization of the paper.
`e_four_channels` splits `𝐌⁻¹ K 𝐌⁻¹` into the main, native-left, native-right and native/native
channels.  `eRaised Q` is the raised bordered matrix `(h_{Q + row - col})` in the complete
native-plus-port orders.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section bordered

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The raised bordered matrix `K_Q = (h_{Q + row - col})` in the complete native-plus-port
orders. -/
noncomputable def eRaised (Q : ℤ) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  Matrix.of fun a b => hΛ (Q + eRows (μ := μ) (s := s) V a -
    eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b)

/-- The restoration kernel `V₀ K U₀` of the actual source: entry `(x, y)` is `ℓ_x K u_y`. -/
noncomputable def eKernel (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    Matrix (Fin (betaX V).card) (Fin (betaX V).card) (FractionRing Lambda) :=
  restoreKernel (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V))
    (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
    (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V) (portXs V) s) K

/-- The normalized kernel `(η 𝖱)⁻¹ (V₀ K U₀) 𝖲⁻¹`. -/
noncomputable def eNormKernel (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    Matrix (Fin (betaX V).card) (Fin (betaX V).card) (FractionRing Lambda) :=
  (eEta (μ := μ) (s := s) (t := t) •
      natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
    eKernel hl hc hph hW (V := V) K *
    (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹

/-- **The normalization of the kernel entries.** -/
theorem eNormKernel_apply (hη : eEta (μ := μ) (s := s) (t := t) ≠ 0) (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) (x y : Fin (betaX V).card) :
    eNormKernel hl hc hph hW (V := V) K x y =
      (eEta (μ := μ) (s := s) (t := t) *
          nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V x))⁻¹ *
        eKernel hl hc hph hW (V := V) K x y *
        (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V y))⁻¹ := by
  unfold eNormKernel natR natS
  have h : (eEta (μ := μ) (s := s) (t := t) •
      diagonal fun a => nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V a)) =
      diagonal fun a => eEta (μ := μ) (s := s) (t := t) *
        nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V a) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  have hρ := fun a => nativeRho_ne_zero hΛ (eHB hl hc hph hW) (eHC hl hc hph hW) (portXs V a)
  have hσ := fun b => nativeSigma_ne_zero hΛ (eHB hl hc hph hW) (eHC hl hc hph hW) (portYs V b)
  rw [h, diagonal_inv_of_ne _ (fun a => mul_ne_zero hη (hρ a)), diagonal_inv_of_ne _ hσ,
    Matrix.mul_diagonal]
  simp [Matrix.diagonal_mul]

/-- **The four channels of the actual source.** -/
theorem e_four_channels (hM : IsUnit (eBordered hl hc hph hW V).det)
    (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    (eBordered hl hc hph hW V)⁻¹ * K * (eBordered hl hc hph hW V)⁻¹ =
      colsU0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
        (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
        (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
        eKernel hl hc hph hW (V := V) K *
        (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
        rowsV0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
            (portXs V) s) +
      (nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V)) * K *
          colsU0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
          (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
              (portXs V) s)
            (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
          rowsV0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
              (portXs V) s) +
        colsU0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
          (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
              (portXs V) s)
            (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
          rowsV0 (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))
            (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
              (portXs V) s) * K *
          nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V))) +
        nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V)) * K *
          nativeInv (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
            (eCM_card hl hc hph hW V)) := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHyps hl hc hph hW
  have hNdet : (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V)).det ≠ 0 :=
    nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_card hl hc hph hW V) (eHB hl hc hph hW) (eHC hl hc hph hW)
  set N := natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) with hNd
  set Q0 := natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t with hQd
  set P := natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
    (portXs V) s with hPd
  set H := natH hΛ μ.period (portXs V) (portYs V) s t with hHd
  have hN : IsUnit N.det := isUnit_iff_ne_zero.2 hNdet
  have hb : eBordered hl hc hph hW V = fromBlocks N Q0 P H := rfl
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
theorem e_main_channel (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ *
        eKernel hl hc hph hW (V := V) K *
      (schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t))⁻¹ =
      (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
        (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t)⁻¹ *
        eNormKernel hl hc hph hW (V := V) K *
        (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t)⁻¹ *
        (eEta (μ := μ) (s := s) (t := t) •
          natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHyps hl hc hph hW
  have key := nat_schur (ordinaryNativeData hl hc hph hW) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_card hl hc hph hW V) (eHB hl hc hph hW) (eHC hl hc hph hW) (eHA hl hc hph hW)
  have hZ : schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
          (eCM_card hl hc hph hW V))
          (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
          (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
            (portXs V) s)
          (natH hΛ μ.period (portXs V) (portYs V) s t) =
      (eEta (μ := μ) (s := s) (t := t) •
          natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)) *
        natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t *
        natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V) := by
    rw [key, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hZ, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  unfold eNormKernel
  simp only [Matrix.mul_assoc]

end bordered

end SkewRibbonRecognition
