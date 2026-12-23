-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionRowKernel
import SkewRibbonRecognition.Completion.SourceReductionMainClear
import SkewRibbonRecognition.Completion.SourceReductionNativeChannelClear
import SkewRibbonRecognition.Completion.SourceReductionChannelExpand

/-!
# The native-right channel of the actual source, cleared to `Λ`

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the native-right term of the four channels is the bilinear form of the
main left record `e_{y₀} (adj 𝖳) 𝖱⁻¹ V₀`, the raised kernel, and the native part `E_N e_q` of the
right record.  Its clearing is `Σ_x (BC)^{x} adj(G)(y₀, x) · S_x`, where `S_x` is the cleared double
sum of the port row `x` against the selector column `q` (`e_native_right_clear`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeRight

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The cleared double sum of the port row `x` against the selector column of the native vertex
`qq`. -/
noncomputable def eNatRightInner (Q : ℤ) (qq : Fin (eIM μ V).card) (x : Fin (betaX V).card) :
    Lambda :=
  ∑ a, ∑ b, ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
      (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x a *
    nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
      (portYs V) a b *
    selectorCol (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) qq b

/-- The cleared native-right channel. -/
noncomputable def eNatRightX (Q : ℤ) (y0 : Fin (betaX V).card) (qq : Fin (eIM μ V).card) : Lambda :=
  ∑ x, eRl μ t V x *
    (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
      (portXs V) (portYs V))) y0 x * eNatRightInner hl hc hph hW (V := V) Q qq x

include hl hc hph hW hV in
/-- **The native-right channel, cleared.** -/
theorem e_native_right_clear (Q : ℤ) (y0 : Fin (betaX V).card) (qq : Fin (eIM μ V).card) :
    algebraMap Lambda (FractionRing Lambda) (eNatRightX hl hc hph hW (V := V) Q y0 qq) =
      algebraMap Lambda (FractionRing Lambda)
          (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ^
            (Fintype.card (Fin (betaX V).card) - 1) *
        algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
        (((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) => if y = y0 then (1 : FractionRing Lambda) else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
                  (portXs V) s))) * eRaised hl hc hph hW (V := V) Q *
          (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card) *
            colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl qq))) () () := by
  classical
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  have hd := ordinaryNativeData hl hc hph hW
  have hB := eHB hl hc hph hW
  have hC := eHC hl hc hph hW
  set Nl := nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) with hNl
  set Pl := nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V) with hPl
  have hdn : f Nl.det ≠ 0 := by
    have := eNatN_det_ne hl hc hph hW (V := V)
    rw [eNatN_eq hl hc hph hW] at this
    have e : (Nl.map f).det = f Nl.det := (RingHom.map_det f Nl).symm
    rwa [e] at this
  have hAne : f (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ≠ 0 := by
    rw [← insG_hΛ_eq]; exact eHA hl hc hph hW
  have hdet : (Nl.map f).det = f Nl.det := (RingHom.map_det f Nl).symm
  set G := coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V)
  set A := insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 with hA
  have hR : ∀ i, ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹) i i =
      f (eRl μ t V i) := by
    intro i
    rw [natR_inv_explicit hd hΛ hB hC]
    simp only [diagonal_apply_eq, eRl, map_mul, map_pow, map_neg, map_one]
    have hBC : jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ) = f (eBC μ t) := by
      unfold eBC; rw [map_mul, jtDet_hΛ_eq, jtDet_hΛ_eq]
    rw [hBC]
  have hRoff : ∀ i j, i ≠ j →
      ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹) i j = 0 := by
    intro i j h
    rw [natR_inv_explicit hd hΛ hB hC, diagonal_apply_ne _ h]
  have hadj : adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
      (portYs V) s t) = ((f A)⁻¹) ^ (Fintype.card (Fin (betaX V).card) - 1) • (adjugate G).map f := by
    have h := RingHom.map_adjugate f G
    simp only [RingHom.mapMatrix_apply] at h
    rw [natT_eq, Matrix.adjugate_smul, ← h]
  have hNm : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) = Nl.map f := eNatN_eq hl hc hph hW
  have hPm : natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
      (portXs V) s = Pl.map f := by ext i j; rfl
  have hKm : eRaised hl hc hph hW (V := V) Q =
      (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V)).map f := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> rfl
  have hcol : ∀ j, (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card) *
            colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl qq)) j () =
      (f Nl.det)⁻¹ * f (selectorCol Nl qq j) := by
    intro j
    have h := eRight_native_part hl hc hph hW (V := V) 1 qq j
    rw [one_smul] at h
    rw [h, one_div, hNm, hdet]
  have hrow : ∀ i, ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
        if y = y0 then (1 : FractionRing Lambda) else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
                  (portXs V) s))) () i =
      ∑ x, ((f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) *
        f (eRl μ t V x * adjugate G y0 x)) * rowsV0 (Nl.map f) (Pl.map f) x i := by
    intro i
    rw [hNm, hPm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
        if y = y0 then (1 : FractionRing Lambda) else 0) *
        adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
          (portYs V) s t)) () j = (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) *
          f (adjugate G y0 j) := by
      rw [hadj]; simp [Matrix.mul_apply]
    have hv : ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
        borderV (Nl.map f) (Pl.map f)) j i = f (eRl μ t V j) * rowsV0 (Nl.map f) (Pl.map f) j i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [hR j]; rfl
      · intro k _ hk; rw [hRoff j k (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [he, hv, map_mul]
    ring
  have hfin := sum_bilinear_matrix
    ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
        if y = y0 then (1 : FractionRing Lambda) else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
                  (portXs V) s)))
    (eRaised hl hc hph hW (V := V) Q)
    (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card) *
            colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl qq))
  rw [← hfin]
  simp only [hrow, hcol, hKm]
  have hx : ∀ x, ∑ i, ∑ j, rowsV0 (Nl.map f) (Pl.map f) x i *
      (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V)).map f i j * ((f Nl.det)⁻¹ * f (selectorCol Nl qq j)) =
      (f Nl.det)⁻¹ ^ 2 * f (eNatRightInner hl hc hph hW (V := V) Q qq x) := fun x =>
    row_kernel_col_map Nl Pl _ (selectorCol Nl qq) hdn x
  have hsw : ∀ (w : Fin (betaX V).card → FractionRing Lambda),
      ∑ i, ∑ j, (∑ x, w x * rowsV0 (Nl.map f) (Pl.map f) x i) *
        (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
          (portYs V)).map f i j * ((f Nl.det)⁻¹ * f (selectorCol Nl qq j)) =
      ∑ x, w x * ((f Nl.det)⁻¹ ^ 2 * f (eNatRightInner hl hc hph hW (V := V) Q qq x)) := by
    intro w
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hx x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsw (fun x => (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) *
    f (eRl μ t V x * adjugate G y0 x))]
  unfold eNatRightX
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcancel : f A ^ (Fintype.card (Fin (betaX V).card) - 1) *
      (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hAne, one_pow]
  have hdc : f Nl.det ^ 2 * (f Nl.det)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hdn, one_pow]
  simp only [map_mul]
  calc _ = (f A ^ (Fintype.card (Fin (betaX V).card) - 1) *
      (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1)) * (f Nl.det ^ 2 * (f Nl.det)⁻¹ ^ 2) *
      (f (eRl μ t V x) * f (adjugate G y0 x) * f (eNatRightInner hl hc hph hW (V := V) Q qq x)) :=
        by rw [hcancel, hdc]; ring
    _ = _ := by ring


end nativeRight

end SkewRibbonRecognition
