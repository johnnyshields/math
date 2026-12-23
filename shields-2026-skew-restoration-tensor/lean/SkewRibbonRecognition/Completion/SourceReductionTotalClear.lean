-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTotalClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTotalClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTotalClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTotalClearField
import SkewRibbonRecognition.Completion.SourceReductionNativeNativeClear
import SkewRibbonRecognition.Completion.SourceReductionNativeLeftClear
import SkewRibbonRecognition.Completion.SourceReductionDetTJet
import SkewRibbonRecognition.Completion.SourceReductionMainTop
import SkewRibbonRecognition.Completion.SourceReductionMainChannelFinal
import SkewRibbonRecognition.Completion.SourceReductionMarkedTop

/-!
# The common clearing multiplier

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the four cleared channels `eMainX`, `eNatRightX`, `eNatLeftX`,
`eNatNatX` share the denominator `B² (det N)² A^{2(m-1)}`, and multiplying the global scalar
by it lands in the image of `Λ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section totalClear

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- The cleared main channel against the scalar-free main record forms. -/
theorem e_main_scalarFree (Q : ℤ) (y0 x0 : Fin (betaX V).card) :
    algebraMap Lambda (FractionRing Lambda) (eMainX hl hc hph hW V Q y0 x0) =
      algebraMap Lambda (FractionRing Lambda) (eBC μ t) ^ (span V) *
        algebraMap Lambda (FractionRing Lambda)
          (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ^
            (2 * (Fintype.card (Fin (betaX V).card) - 1)) *
        algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
        (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
          eRm1 hl hc hph hW (V := V) x0) () () := by
  have h1 := e_main_clear hl hc hph hW hV Q y0 x0
  have h2 := eKernel_raised_entry hl hc hph hW hV Q y0 x0
  have h3 := main_channel_generic
    (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V))
    (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V) (portXs V) s)
    (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
    (eRaised hl hc hph hW (V := V) Q)
    (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
      (portYs V) s t))
    (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹
    (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹
    (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
      (portYs V) s t)) y0 x0 1 1
  have hL : (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
      eRm1 hl hc hph hW (V := V) x0) () () =
      (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t) *
          (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
          eKernel hl hc hph hW (V := V) (eRaised hl hc hph hW (V := V) Q) *
          (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
          adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t)) y0 x0 := by
    have := congrFun (congrFun h3 ()) ()
    rw [Matrix.of_apply, one_mul, one_mul] at this
    exact this
  rw [hL, h2]
  have hN := eNatN_det_ne hl hc hph hW (V := V)
  have hN' : algebraMap Lambda (FractionRing Lambda)
      (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ≠ 0 := by
    have := hN
    rw [eNatN_eq hl hc hph hW] at this
    have e : ((nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).map
        (algebraMap Lambda (FractionRing Lambda))).det =
        algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det :=
      (RingHom.map_det _ _).symm
    rwa [e] at this
  refine Eq.trans h1 ?_
  field_simp

/-- The cleared combination of the four channels: `ε' ū l̄ X_mm + ε ū D X_mR + ε' ε l̄ D X_Lm +
D² X_LR`, with `ū`, `l̄` the numerators of the two one-port coordinates and `D` the coarse
determinant. -/
noncomputable def eTotalX (Q : ℤ) (i0 : Fin (cutBp μ).card) (q' : Fin (cutBp μ).card)
    (y0 x0 : Fin (betaX V).card) (p q : Fin (eIM μ V).card) : Lambda :=
  (-1) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) *
      onePortUNum (ordinaryNativeData hl hc hph hW).hcp t i0 *
      onePortLNum (ordinaryNativeData hl hc hph hW).hcp s q' *
      eMainX hl hc hph hW V Q y0 x0 +
    (-1) ^ (((cutBp μ).filter (· < s)).card + ((cutCp μ t).filter (· < t)).card) *
      onePortUNum (ordinaryNativeData hl hc hph hW).hcp t i0 *
      (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
        (portYs V)).det * eNatRightX hl hc hph hW (V := V) Q y0 q +
    (-1) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) *
      (-1) ^ (((cutBp μ).filter (· < s)).card + ((cutCp μ t).filter (· < t)).card) *
      onePortLNum (ordinaryNativeData hl hc hph hW).hcp s q' *
      (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
        (portYs V)).det * eNatLeftX hl hc hph hW (V := V) Q x0 p +
    (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
        (portYs V)).det ^ 2 * eNatNatX hl hc hph hW (V := V) Q p q

set_option maxHeartbeats 1600000 in
-- the final assembly elaborates several large matrix expressions
include hl hc hph hW hV in
/-- **The common clearing multiplier.**  `B² (det N)² A^{2(m-1)}` times the global scalar is
`K₀²` times the image of `eTotalX`. -/
theorem e_total_clear (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hqflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (ha : eRows (μ := μ) (s := s) V (Sum.inl q) = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inl p) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (cutBp μ) (cutCp μ t) ^ 2 *
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
          insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ^
            (2 * (Fintype.card (Fin (betaX V).card) - 1))) *
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
    eK0 hl hc hph hW (V := V) ^ 2 * algebraMap Lambda (FractionRing Lambda)
      (eTotalX hl hc hph hW (V := V) Q i0 q' y0 x0 p q) := by
  classical
  rw [e_globalScalar_peeled hl hc hph hW hV Q y0 hy0 i0 p hp hflag x0 hx0 q' q hq hqflag ha hb]
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  have hd := ordinaryNativeData hl hc hph hW
  have hBF : jtDet hΛ (cutBp μ) (cutCp μ t) ≠ 0 := eHB hl hc hph hW
  have hCF : jtDet hΛ (cutBm μ) (cutCm μ) ≠ 0 := eHC hl hc hph hW
  have hAF : insG hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ≠ 0 :=
    eHA hl hc hph hW
  have hBeq : f (jtDet hh (cutBp μ) (cutCp μ t)) = jtDet hΛ (cutBp μ) (cutCp μ t) :=
    (jtDet_hΛ_eq _ _).symm
  have hAeq : f (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) =
      insG hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 :=
    (insG_hΛ_eq _ _ _ _ _ _ _ _).symm
  have hBΛ : jtDet hh (cutBp μ) (cutCp μ t) ≠ 0 := by
    intro h; apply hBF; rw [← hBeq, h, map_zero]
  have hBC : f (eBC μ t) = jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ) := by
    unfold eBC; rw [map_mul, jtDet_hΛ_eq, jtDet_hΛ_eq]
  have hN := eNatN_det_ne hl hc hph hW (V := V)
  have hN' : f (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ≠ 0 := by
    have := hN
    rw [eNatN_eq hl hc hph hW] at this
    have e : ((nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).map f).det =
        f (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det :=
      (RingHom.map_det _ _).symm
    rwa [e] at this
  have hcard : 0 < Fintype.card (Fin (betaX V).card) := by simpa using Fin.pos y0
  have hUc := onePortU_clear (ordinaryNativeData hl hc hph hW).hcp hBΛ t i0
  have hLc := onePortL_clear (ordinaryNativeData hl hc hph hW).hcp hBΛ s q'
  have hσ : nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0 = 1 := by
    simp [nativeSigma]
  have hρ : (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ =
      (-1) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) * f (eBC μ t) ^ (span V) := by
    unfold nativeRho
    rw [hBC, mul_inv, inv_pow, inv_inv]
    congr 1
    rw [← inv_pow]; simp
  -- the four scalar-free forms
  have hmm := e_main_scalarFree hl hc hph hW hV Q y0 x0
  have hmR := e_native_right_clear hl hc hph hW hV Q y0 q
  have hLm := e_native_left_clear hl hc hph hW hV Q x0 p
  have hLR := e_native_native_clear hl hc hph hW hV (V := V) Q p q
  have hAΛ : insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ≠ 0 := by
    intro h; apply hAF; rw [← hAeq, h, map_zero]
  have hEta := eEta_detT_clear (m := Fin (betaX V).card) μ.period (cutBp μ) (cutBm μ)
    (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V) hAΛ hBF
  set a := insG hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 with ha_def
  set B := jtDet hΛ (cutBp μ) (cutCp μ t) with hB_def
  set N := f (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det with hN_def
  set m1 := Fintype.card (Fin (betaX V).card) - 1 with hm1
  have hcm : Fintype.card (Fin (betaX V).card) = m1 + 1 := by omega
  have hgs : f (eBC μ t) ^ span V ≠ 0 := by
    rw [hBC]; exact pow_ne_zero _ (mul_ne_zero hBF hCF)
  rw [hAeq] at hmm hmR hLm
  have hεsq : ((-1 : FractionRing Lambda) ^ (((cutBp μ).filter (· < s)).card +
      ((cutCp μ t).filter (· < t)).card)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hUc' : B * onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 =
      f (onePortUNum (ordinaryNativeData hl hc hph hW).hcp t i0) := by rw [← hBeq]; exact hUc
  have hLc' : B * onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' =
      f (onePortLNum (ordinaryNativeData hl hc hph hW).hcp s q') := by rw [← hBeq]; exact hLc
  have hcU' : onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
      (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ =
      f (onePortUNum (ordinaryNativeData hl hc hph hW).hcp t i0) / B := by
    rw [hσ, inv_one, mul_one, eq_div_iff hBF]; linear_combination hUc'
  have hcL' : onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
      (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ =
      (-1 : FractionRing Lambda) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) *
        f (eBC μ t) ^ span V * f (onePortLNum (ordinaryNativeData hl hc hph hW).hcp s q') / B := by
    rw [hρ, eq_div_iff hBF]
    linear_combination ((-1 : FractionRing Lambda) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) *
        f (eBC μ t) ^ span V) * hLc'
  have hmR' : f (eNatRightX hl hc hph hW (V := V) Q y0 q) = a ^ m1 * N ^ 2 *
      (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
        eRn hl hc hph hW (V := V) q) () () := hmR
  have hLm' : f (eNatLeftX hl hc hph hW (V := V) Q x0 p) = a ^ m1 * f (eBC μ t) ^ span V * N ^ 2 *
      (eLn hl hc hph hW (V := V) p * eRaised hl hc hph hW (V := V) Q *
        eRm1 hl hc hph hW (V := V) x0) () () := hLm
  have hLR' : f (eNatNatX hl hc hph hW (V := V) Q p q) = N ^ 2 *
      (eLn hl hc hph hW (V := V) p * eRaised hl hc hph hW (V := V) Q *
        eRn hl hc hph hW (V := V) q) () () := hLR
  have hmm' : f (eMainX hl hc hph hW V Q y0 x0) = f (eBC μ t) ^ span V * a ^ (2 * m1) * N ^ 2 *
      (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
        eRm1 hl hc hph hW (V := V) x0) () () := hmm
  have hEta' : (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ)
      (cutCp μ t) (cutCm μ) (portXs V) (portYs V) s t).det) * (a ^ m1 * B) =
      (-1 : FractionRing Lambda) ^ (((cutBp μ).filter (· < s)).card +
        ((cutCp μ t).filter (· < t)).card) *
      f (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
        (portYs V)).det := by
    rw [hAeq, hcm, pow_succ] at hEta
    exact mul_left_cancel₀ hAF (by linear_combination hEta)
  generalize hLmm : (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
        eRm1 hl hc hph hW (V := V) x0) () () = Lmm at *
  generalize hLmR : (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
        eRn hl hc hph hW (V := V) q) () () = LmR at *
  generalize hLLm : (eLn hl hc hph hW (V := V) p * eRaised hl hc hph hW (V := V) Q *
        eRm1 hl hc hph hW (V := V) x0) () () = LLm at *
  generalize hLLR : (eLn hl hc hph hW (V := V) p * eRaised hl hc hph hW (V := V) Q *
        eRn hl hc hph hW (V := V) q) () () = LLR at *
  have key := total_clear_field B N a (f (eBC μ t) ^ span V) _ _ _
    (f (onePortUNum (ordinaryNativeData hl hc hph hW).hcp t i0))
    (f (onePortLNum (ordinaryNativeData hl hc hph hW).hcp s q')) Lmm LmR LLm LLR
    (f (eMainX hl hc hph hW V Q y0 x0)) (f (eNatRightX hl hc hph hW (V := V) Q y0 q))
    (f (eNatLeftX hl hc hph hW (V := V) Q x0 p)) (f (eNatNatX hl hc hph hW (V := V) Q p q))
    (f (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
      (portYs V)).det)
    ((-1 : FractionRing Lambda) ^ (((cutBp μ).filter (· < s)).card +
      ((cutCp μ t).filter (· < t)).card))
    ((-1 : FractionRing Lambda) ^ (span V * ((cutBp μ).card + (cutBm μ).card))) m1
    hBF hN' hAF hgs hεsq hcU' hcL'
    (by rw [eq_div_iff (by simp [hN', hgs, hAF])]; linear_combination (-1) * hmm')
    (by rw [eq_div_iff (by simp [hN', hAF])]; linear_combination (-1) * hmR')
    (by rw [eq_div_iff (by simp [hN', hAF, hgs])]; linear_combination (-1) * hLm')
    (by rw [eq_div_iff (by simp [hN'])]; linear_combination (-1) * hLR')
    (by rw [eq_div_iff (by simp [hAF, hBF])]; exact hEta')
  simp only [eTotalX, map_add, map_mul, map_pow, map_neg, map_one, hBeq, hAeq]
  linear_combination eK0 hl hc hph hW (V := V) ^ 2 * key

end totalClear

end SkewRibbonRecognition
