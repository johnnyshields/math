-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskNative
import SkewRibbonRecognition.Completion.SourceReductionMaskClear
import SkewRibbonRecognition.Completion.SourceReductionMaskBordered
import SkewRibbonRecognition.Completion.SourceReductionWeightOrd

/-!
# The kernel budget of the actual source

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): for the actual source `E = V ∘_μ J` of an ordinary finer with coarse span `M`, the
restoration kernel of the raised bordered matrix `K_Q`, `Q = r M + v - w`, `0 ≤ w ≤ v`, is the cleared
kernel divided by `(det N)²` (`eKernel_raised_eq`), and the cleared kernel has pivot weight at most
`2 M + 2 X_x - 2 Y_y`, the kernel budget `M + q` of the paper in doubled units
(`e_kernelNum_zdeg`).  The pairs `(row, column)` of the native lists and ports have nonnegative
available cost, so the paper's statement holds without the maximum.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section ordKernel

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The cleared restoration kernel of the actual source, over `Λ`. -/
noncomputable def eKernelNum (Q : ℤ) (x y : Fin (betaX V).card) : Lambda :=
  kernelNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
    (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
    (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
    (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det
    (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
      (portYs V)) x y

include hV in
/-- **The kernel budget of the actual source.** -/
theorem e_kernelNum_zdeg {w : ℤ} (hw0 : 0 ≤ w) (hwv : w ≤ μ.width) (x y : Fin (betaX V).card) :
    ZDeg (pivW μ.period μ.width)
      (2 * (span V : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ))
      (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHyps hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  exact native_kernelNum_zdeg (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
    (portYs V) hr hv0 hv hs0 hs ht0 ht hw0 hwv (span V)
    (chain_labels_bounds_gen hv0 hv hr hd.hp hd.hm (span V))
    (chain_labels_bounds_gen hv0 hv hr hd.hp' hd.hm' (span V))
    (fun a => portXs_le hV a) (fun b => portYs_le hV b)
    (chain_sum_pot_balance hd hr (span V) rfl (eCM_card hl hc hph hW V)) x y

include hV in
/-- **The restoration kernel is the cleared kernel over `(det N)²`.** -/
theorem eKernel_raised_eq (Q : ℤ) (x y : Fin (betaX V).card) :
    eKernel hl hc hph hW (V := V) (eRaised hl hc hph hW (V := V) Q) x y =
      (algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det)⁻¹ ^ 2 *
        algebraMap Lambda (FractionRing Lambda) (eKernelNum hl hc hph hW (V := V) Q x y) := by
  have hN : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) =
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).map
        (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  have hQ : natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t =
      (nativeQΛ μ.period t (eIM μ V) rfl (portYs V)).map
        (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  have hP : natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V) (portXs V) s =
      (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V)).map
        (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  have hK : eRaised hl hc hph hW (V := V) Q =
      (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V)).map (algebraMap Lambda (FractionRing Lambda)) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> rfl
  have hdn : algebraMap Lambda (FractionRing Lambda)
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ≠ 0 := by
    have := nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn) (span V)
      rfl (eCM_card hl hc hph hW V) (eHB hl hc hph hW) (eHC hl hc hph hW)
    rw [hN] at this
    intro h
    apply this
    rw [← h]
    exact (RingHom.map_det (algebraMap Lambda (FractionRing Lambda))
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))).symm
  unfold eKernel
  rw [hN, hQ, hP, hK]
  exact restoreKernel_map _ _ _ _ hdn x y

end ordKernel

end SkewRibbonRecognition
