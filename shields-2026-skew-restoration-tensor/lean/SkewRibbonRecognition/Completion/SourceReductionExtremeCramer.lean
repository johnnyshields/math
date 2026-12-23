-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeCramer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeCramer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeCramer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskOrd
import SkewRibbonRecognition.Completion.SourceReductionPortInv
import SkewRibbonRecognition.Completion.SourceReductionPortInvQ
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# The marked-block Cramer cofactors of the actual source

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Its critical paths stay in marked blocks, so their local inverse denominators are powers
of the `A`-unit `B`."  For a port `x` with `xs x = X` and the native position `q = a_X + a`, the
cleared row entry is exactly `det N` times the one-port coordinate,
`ellNum x q = det N · ℓ_W(a)` (`e_ellNum_marked`), and likewise the cleared column entry is
`uNum y p = det N · u_W(a)` (`e_uNum_marked`); both are read off `nat_P_inv_block` and
`nat_inv_Q0_block`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section cramer

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

omit hV in
include hl hc hph hW in
/-- **The cleared row at a marked native position.** -/
theorem e_ellNum_marked (x : Fin (betaX V).card) (hXM : portXs V x ≤ span V)
    (a : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ))
      (2 * portXs V x)).card + a) :
    algebraMap Lambda (FractionRing Lambda)
        (ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
          (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x (Sum.inl q)) =
      algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det *
        onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s a := by
  obtain ⟨hs0, hs, -, -, -, -⟩ := eHyps hl hc hph hW
  have hinv := nat_P_inv_block (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn)
    hXM rfl (eCM_card hl hc hph hW V) (eHB hl hc hph hW) (eHC hl hc hph hW) (portXs V) s hs a q
    hq x rfl
  set N := nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) with hNdef
  set P := nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V) with hPdef
  have hN : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) = N.map (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  have hP : natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V) (portXs V)
      s = P.map (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  rw [hN, hP] at hinv
  have hdn : (N.map (algebraMap Lambda (FractionRing Lambda))).det ≠ 0 := by
    rw [← hN]; exact nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ
      (fun _ hn => hΛ_of_neg hn) (span V) rfl (eCM_card hl hc hph hW V) (eHB hl hc hph hW)
      (eHC hl hc hph hW)
  have hu : IsUnit (N.map (algebraMap Lambda (FractionRing Lambda))).det := isUnit_iff_ne_zero.2 hdn
  set N' := N.map (algebraMap Lambda (FractionRing Lambda))
  set P' := P.map (algebraMap Lambda (FractionRing Lambda))
  have hmul : (P' * N'⁻¹) * N' = P' := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hadj : P' * N'.adjugate = N'.det • (P' * N'⁻¹) := by
    calc P' * N'.adjugate = ((P' * N'⁻¹) * N') * N'.adjugate := by rw [hmul]
      _ = (P' * N'⁻¹) * (N' * N'.adjugate) := by rw [Matrix.mul_assoc]
      _ = N'.det • (P' * N'⁻¹) := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hent := congrFun (congrFun hadj x) q
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hent
  have hdet : N'.det = algebraMap Lambda (FractionRing Lambda) N.det :=
    (RingHom.map_det (algebraMap Lambda (FractionRing Lambda)) N).symm
  unfold ellNum
  simp only [Sum.elim_inl, map_neg, map_sum, map_mul]
  have hadj' : ∀ c, algebraMap Lambda (FractionRing Lambda) (N.adjugate c q) =
      N'.adjugate c q := fun c => by
    have := (RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda)) N)
    exact (congrFun (congrFun this c) q).symm ▸ rfl
  have e2 : ∑ c, algebraMap Lambda (FractionRing Lambda) (P x c) *
      algebraMap Lambda (FractionRing Lambda) (N.adjugate c q) =
      ∑ c, P' x c * N'.adjugate c q := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hadj' c]; rfl
  simp only [Matrix.mul_apply] at hinv
  rw [e2, hent, hinv, ← hdet]
  ring

omit hV in
include hl hc hph hW in
/-- **The cleared column at a marked native position.** -/
theorem e_uNum_marked (y : Fin (betaX V).card) (hYM : portYs V y ≤ span V)
    (a : Fin (cutBp μ).card) (p : Fin (eIM μ V).card)
    (hp : (p : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ))
      (2 * portYs V y)).card + a) :
    algebraMap Lambda (FractionRing Lambda)
        (uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
          (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y (Sum.inl p)) =
      algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det *
        onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t a := by
  obtain ⟨hs0, hs, -, ht0, ht, -⟩ := eHyps hl hc hph hW
  have hinv := nat_inv_Q0_block (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn)
    hYM rfl (eCM_card hl hc hph hW V) (eHB hl hc hph hW) (eHC hl hc hph hW) (portYs V) t ht0 a p
    hp y rfl
  set N := nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) with hNdef
  set Q := nativeQΛ μ.period t (eIM μ V) rfl (portYs V) with hQdef
  have hN : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) = N.map (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  have hQ : natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t =
      Q.map (algebraMap Lambda (FractionRing Lambda)) := by
    ext i j; rfl
  rw [hN, hQ] at hinv
  have hdn : (N.map (algebraMap Lambda (FractionRing Lambda))).det ≠ 0 := by
    rw [← hN]; exact nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ
      (fun _ hn => hΛ_of_neg hn) (span V) rfl (eCM_card hl hc hph hW V) (eHB hl hc hph hW)
      (eHC hl hc hph hW)
  have hu : IsUnit (N.map (algebraMap Lambda (FractionRing Lambda))).det := isUnit_iff_ne_zero.2 hdn
  set N' := N.map (algebraMap Lambda (FractionRing Lambda))
  set Q' := Q.map (algebraMap Lambda (FractionRing Lambda))
  have hmul : N' * (N'⁻¹ * Q') = Q' := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hadj : N'.adjugate * Q' = N'.det • (N'⁻¹ * Q') := by
    calc N'.adjugate * Q' = N'.adjugate * (N' * (N'⁻¹ * Q')) := by rw [hmul]
      _ = (N'.adjugate * N') * (N'⁻¹ * Q') := by rw [Matrix.mul_assoc]
      _ = N'.det • (N'⁻¹ * Q') := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hent := congrFun (congrFun hadj p) y
  simp only [Matrix.smul_apply, smul_eq_mul] at hent
  have hdet : N'.det = algebraMap Lambda (FractionRing Lambda) N.det :=
    (RingHom.map_det (algebraMap Lambda (FractionRing Lambda)) N).symm
  have hadj' : ∀ c, algebraMap Lambda (FractionRing Lambda) (N.adjugate p c) =
      N'.adjugate p c := fun c => by
    have := (RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda)) N)
    exact (congrFun (congrFun this p) c).symm ▸ rfl
  unfold uNum
  simp only [Sum.elim_inl, map_neg, map_sum, map_mul]
  have e2 : ∑ c, algebraMap Lambda (FractionRing Lambda) (N.adjugate p c) *
      algebraMap Lambda (FractionRing Lambda) (Q c y) =
      (N'.adjugate * Q') p y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hadj' c]; rfl
  rw [e2, hent, hinv, ← hdet]
  ring

end cramer

end SkewRibbonRecognition
