-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeLeftClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeLeftClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeLeftClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionRowKernel
import SkewRibbonRecognition.Completion.SourceReductionNativeRightClear

/-!
# The native-left channel of the actual source, cleared to `Λ`

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the native-left term of the four channels is the bilinear form of the
native part `e_p E_N` of the left record, the raised kernel, and the main right record
`U₀ 𝖲⁻¹ (adj 𝖳) e_{x₀}`.  Its clearing is `Σ_y (BC)^{M - y} adj(G)(y, x₀) · S_y`, where `S_y` is
the cleared double sum of the selector row `p` against the port column `y`
(`e_native_left_clear`), up to `(BC)^M`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeLeft

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The cleared double sum of the selector row of the native vertex `p` against the port column
`y`. -/
noncomputable def eNatLeftInner (Q : ℤ) (p : Fin (eIM μ V).card) (y : Fin (betaX V).card) :
    Lambda :=
  ∑ a, ∑ b, selectorRow (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) p a *
    nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
      (portYs V) a b *
    uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
      (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y b

/-- The cleared native-left channel. -/
noncomputable def eNatLeftX (Q : ℤ) (x0 : Fin (betaX V).card) (p : Fin (eIM μ V).card) : Lambda :=
  ∑ y, eSl μ t V y *
    (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
      (portXs V) (portYs V))) y x0 * eNatLeftInner hl hc hph hW (V := V) Q p y

include hl hc hph hW hV in
/-- **The native-left channel, cleared.** -/
theorem e_native_left_clear (Q : ℤ) (x0 : Fin (betaX V).card) (p : Fin (eIM μ V).card) :
    algebraMap Lambda (FractionRing Lambda) (eNatLeftX hl hc hph hW (V := V) Q x0 p) =
      algebraMap Lambda (FractionRing Lambda)
          (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ^
            (Fintype.card (Fin (betaX V).card) - 1) *
        algebraMap Lambda (FractionRing Lambda) (eBC μ t) ^ (span V) *
        algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
        (((rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
            borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card)) *
          eRaised hl hc hph hW (V := V) Q *
          (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
              (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then (1 : FractionRing Lambda) else 0))))) () () := by
  classical
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  have hd := ordinaryNativeData hl hc hph hW
  have hB := eHB hl hc hph hW
  have hC := eHC hl hc hph hW
  set Nl := nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) with hNl
  set Ql := nativeQΛ μ.period t (eIM μ V) rfl (portYs V) with hQl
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
  have hBC : jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ) = f (eBC μ t) := by
    unfold eBC; rw [map_mul, jtDet_hΛ_eq, jtDet_hΛ_eq]
  have hBCne : f (eBC μ t) ≠ 0 := by rw [← hBC]; exact mul_ne_zero hB hC
  have hS : ∀ y, ((natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹) y y =
      (f (eBC μ t))⁻¹ ^ (span V) * f (eSl μ t V y) := by
    intro y
    rw [natS_inv_explicit hd hΛ hB hC]
    have hy := portYs_le hV y
    simp only [diagonal_apply_eq, eSl, map_mul, map_pow, map_neg, map_one]
    rw [pow_sub₀ _ hBCne hy, inv_pow, hBC]
    field_simp
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hBCne)]
  have hSoff : ∀ i j, i ≠ j →
      ((natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹) i j = 0 := by
    intro i j h
    rw [natS_inv_explicit hd hΛ hB hC, diagonal_apply_ne _ h]
  have hadj : adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
      (portYs V) s t) = ((f A)⁻¹) ^ (Fintype.card (Fin (betaX V).card) - 1) • (adjugate G).map f := by
    have h := RingHom.map_adjugate f G
    simp only [RingHom.mapMatrix_apply] at h
    rw [natT_eq, Matrix.adjugate_smul, ← h]
  have hNm : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) = Nl.map f := eNatN_eq hl hc hph hW
  have hQm : natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t = Ql.map f := by
    ext i j; rfl
  have hKm : eRaised hl hc hph hW (V := V) Q =
      (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V)).map f := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> rfl
  have hrowL : ∀ a, ((rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
            borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card))) () a =
      (f Nl.det)⁻¹ * f (selectorRow Nl p a) := by
    intro a
    have h := eLeft_native_part hl hc hph hW (V := V) 1 p a
    rw [one_smul] at h
    rw [h, one_div, hNm, hdet]
  have hcolR : ∀ b, (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V)
              rfl (eCM_card hl hc hph hW V))
              (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then (1 : FractionRing Lambda) else 0))) b () =
      ∑ y, ((f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) *
          ((f (eBC μ t))⁻¹ ^ (span V) * f (eSl μ t V y * adjugate G y x0))) *
        colsU0 (Nl.map f) (Ql.map f) b y := by
    intro b
    rw [hNm, hQm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then (1 : FractionRing Lambda) else 0)) y () =
        (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) * f (adjugate G y x0) := by
      rw [hadj]; simp [Matrix.mul_apply]
    have hv : (borderU (Nl.map f) (Ql.map f) *
        (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹) b y =
        colsU0 (Nl.map f) (Ql.map f) b y * ((f (eBC μ t))⁻¹ ^ (span V) * f (eSl μ t V y)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [hS y]; rfl
      · intro k _ hk; rw [hSoff k y hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hv, he, map_mul]
    ring
  have hfin := sum_bilinear_matrix
    ((rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
            borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card)))
    (eRaised hl hc hph hW (V := V) Q)
    (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
              (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then (1 : FractionRing Lambda) else 0)))
  rw [← hfin]
  simp only [hrowL, hcolR, hKm]
  have hy : ∀ y, ∑ a, ∑ b, ((f Nl.det)⁻¹ * f (selectorRow Nl p a)) *
      (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V)).map f a b * colsU0 (Nl.map f) (Ql.map f) b y =
      (f Nl.det)⁻¹ ^ 2 * f (eNatLeftInner hl hc hph hW (V := V) Q p y) := fun y =>
    row_col_kernel_map Nl Ql _ (selectorRow Nl p) hdn y
  have hsw : ∀ (w : Fin (betaX V).card → FractionRing Lambda),
      ∑ a, ∑ b, ((f Nl.det)⁻¹ * f (selectorRow Nl p a)) *
        (nativeKΛ μ.period s t Q (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
          (portYs V)).map f a b * (∑ y, w y * colsU0 (Nl.map f) (Ql.map f) b y) =
      ∑ y, w y * ((f Nl.det)⁻¹ ^ 2 * f (eNatLeftInner hl hc hph hW (V := V) Q p y)) := by
    intro w
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hy y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsw (fun y => (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) *
    ((f (eBC μ t))⁻¹ ^ (span V) * f (eSl μ t V y * adjugate G y x0)))]
  unfold eNatLeftX
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcancel : f A ^ (Fintype.card (Fin (betaX V).card) - 1) *
      (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hAne, one_pow]
  have hdc : f Nl.det ^ 2 * (f Nl.det)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hdn, one_pow]
  have hbc : f (eBC μ t) ^ (span V) * (f (eBC μ t))⁻¹ ^ (span V) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hBCne, one_pow]
  simp only [map_mul]
  calc _ = (f A ^ (Fintype.card (Fin (betaX V).card) - 1) *
      (f A)⁻¹ ^ (Fintype.card (Fin (betaX V).card) - 1)) *
      (f (eBC μ t) ^ (span V) * (f (eBC μ t))⁻¹ ^ (span V)) *
      (f Nl.det ^ 2 * (f Nl.det)⁻¹ ^ 2) *
      (f (eSl μ t V y) * f (adjugate G y x0) *
        f (eNatLeftInner hl hc hph hW (V := V) Q p y)) := by rw [hcancel, hdc, hbc]; ring
    _ = _ := by ring


end nativeLeft

end SkewRibbonRecognition
