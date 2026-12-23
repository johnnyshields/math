-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/CommonScalar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/CommonScalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/CommonScalar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.EndpointClear
import SkewRibbonRecognition.Completion.SelfEmptyPsi
import SkewRibbonRecognition.Comparison.LandingFirstRespWeight

/-!
# Common Scalar

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The common span, row count, signed port area, and scalar normalization.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewGluing Comparison Endpoints

/-- The two ascending port lists encode the area as a signed sum. -/
theorem principal_port_area {V : Diagram} (hV : IsConnectedSkew V) :
    (∑ x, (portXs V x : ℤ)) - ∑ y, (portYs V y : ℤ) =
      areaOf (betaDiagramOf (cellProfile V).2) := by
  have hX := Fintype.sum_equiv (portEquiv V) (fun x => (portXs V x : ℤ))
    (cellProfile V).2.xi (portXs_eq_xi hV)
  have hY := Fintype.sum_equiv (portEquiv V) (fun y => (portYs V y : ℤ))
    (cellProfile V).2.zeta (portYs_eq_zeta hV)
  rw [hX, hY, areaOf, Finset.sum_neg_distrib]
  rfl

/-- The port count and the signed sum, not the individual sums, agree in a Schur class. -/
theorem principal_coarse_invariants {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') (hs : (cellProfile V).2.schur = (cellProfile V').2.schur) :
    (betaX V).card = (betaX V').card ∧
      (∑ x, (portXs V x : ℤ)) - ∑ y, (portYs V y : ℤ) =
      (∑ x, (portXs V' x : ℤ)) - ∑ y, (portYs V' y : ℤ) := by
  constructor
  · rw [card_betaX_succ, card_betaX_succ, Endpoints.rows_eq_of_schur_eq hs]
  · rw [principal_port_area hV, principal_port_area hV', areaOf_eq' hs]

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t) (hW : μ.W.Nonempty)

include hl hc hph hW in
/-- The determinant multiplier for the two diagonal factors depends on the
signed difference of the port sums. -/
theorem principalSelK0_eq_of_sub_eq (M m SX SY SX' SY' : ℕ)
    (h : (SX : ℤ) - SY = (SX' : ℤ) - SY') :
    principalSelK0 μ s t M m SX SY = principalSelK0 μ s t M m SX' SY' := by
  let K := FractionRing Lambda
  let b : K := jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ)
  let c : ℕ := (cutBp μ).card + (cutBm μ).card
  let u : K := (-1)^c * b⁻¹
  have hb : b ≠ 0 := mul_ne_zero (eHB hl hc hph hW) (eHC hl hc hph hW)
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (inv_ne_zero hb)
  have hc' : (cutCp μ t).card + (cutCm μ).card = c := by
    change _ = (cutBp μ).card + (cutBm μ).card
    rw [(ordinaryNativeData hl hc hph hW).hcp, (ordinaryNativeData hl hc hph hW).hcm]
  have hu' : ((-1 : K)^c * b) = u⁻¹ := by
    rw [show u = (-1 : K)^c * b⁻¹ from rfl, mul_inv, inv_inv, ← inv_pow, inv_neg, inv_one]
  have hp (x y : ℕ) : ((-1 : K) ^ (x * c) * b⁻¹ ^ x) *
      ((-1 : K) ^ (y * c) * b ^ y) = u ^ ((x : ℤ) - (y : ℤ)) := by
    rw [Nat.mul_comm x c, Nat.mul_comm y c, pow_mul, pow_mul, ← mul_pow, ← mul_pow, hu']
    change u ^ x * u⁻¹ ^ y = _
    rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast, inv_pow]
    rfl
  unfold principalSelK0
  rw [hc']
  change _ * (((-1 : K) ^ (SX * c) * b⁻¹ ^ SX) * ((-1 : K) ^ (SY * c) * b ^ SY)) =
    _ * (((-1 : K) ^ (SX' * c) * b⁻¹ ^ SX') * ((-1 : K) ^ (SY' * c) * b ^ SY'))
  rw [hp, hp, h]

set_option maxHeartbeats 1600000 in
/-- The normalization of the two actual sources is common for a fixed mark. -/
theorem principal_eK0_eq {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (hs : (cellProfile V).2.schur = (cellProfile V').2.schur) (hM : span V = span V') :
    eK0 hl hc hph hW (V := V) = eK0 hl hc hph hW (V := V') := by
  obtain ⟨hm, ha⟩ := principal_coarse_invariants hV hV' hs
  rw [eK0_closed, eK0_closed]
  have he (SX SY : ℕ) : principalSelK0 μ s t (span V) (betaX V).card SX SY =
      principalSelK0 μ s t (span V') (betaX V').card SX SY := by rw [hM, hm]
  rw [he]
  apply principalSelK0_eq_of_sub_eq hl hc hph hW
  push_cast
  exact ha

/-- Write the clearance common to both sources as a function of the mark,
the coarse span, the row count, and the number of native endpoints. -/
theorem principal_clear_factor {V : Diagram} (e : ℕ) :
    algebraMap Lambda (FractionRing Lambda)
      (jtDet hh (cutBp μ) (cutCp μ t) ^ e *
        (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
        insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ^
          (2 * (Fintype.card (Fin (betaX V).card) - 1))) =
    jtDet hΛ (cutBp μ) (cutCp μ t) ^ e *
      principalSelMult μ s t (span V) (betaX V).card := by
  simp only [map_mul, map_pow, Fintype.card_fin]
  rw [e_algebraMap_natDet hl hc hph hW, eNatN_det_closed hl hc hph hW]
  simp only [principalSelMult, jtDet_hΛ_eq]
  ring

/-- Cancel the common clearing multiplier by comparing the global scalars,
then cancel the nonzero common prefactor on the cleared side. -/
theorem principal_cancel_cleared {V V' : Diagram} (hV : IsConnectedSkew V)
    (hV' : IsConnectedSkew V') (hs : (cellProfile V).2.schur = (cellProfile V').2.schur)
    (hM : span V = span V') {Q : ℤ}
    (hG : diagramGlobalScalar (μ.compose V) Q = diagramGlobalScalar (μ.compose V') Q)
    (b : FractionRing Lambda) (X X' : Lambda)
    (hX : b * principalSelMult μ s t (span V) (betaX V).card *
          algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0 hl hc hph hW (V := V) ^ 2 * algebraMap Lambda (FractionRing Lambda) X)
    (hX' : b * principalSelMult μ s t (span V') (betaX V').card *
          algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V') Q) =
      eK0 hl hc hph hW (V := V') ^ 2 * algebraMap Lambda (FractionRing Lambda) X') :
    X = X' := by
  obtain ⟨hm, _⟩ := principal_coarse_invariants hV hV' hs
  rw [← hG, ← hM, ← hm, ← principal_eK0_eq hl hc hph hW hV hV' hs hM] at hX'
  exact IsFractionRing.injective Lambda (FractionRing Lambda)
    (mul_left_cancel₀ (pow_ne_zero 2 (eK0_ne_zero hl hc hph hW hV)) (hX.symm.trans hX'))

theorem principal_selected_clear {V : Diagram} (hV : IsConnectedSkew V) (hs : s = μ.width)
    (ht : t = 0) (Q : ℤ) (y0 : Fin (betaX V).card) (hy : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx : portXs V x0 = span V) :
    principalSelMult μ s t (span V) (betaX V).card *
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
    eK0 hl hc hph hW (V := V) ^ 2 *
      algebraMap Lambda (FractionRing Lambda)
        ((-1) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) *
          eMainX hl hc hph hW V Q y0 x0) := by
  have h := e_total_clear_sel hl hc hph hW hV hs ht Q y0 hy x0 hx
  have e := principal_clear_factor hl hc hph hW (V := V) 0
  rw [pow_zero, one_mul, pow_zero, one_mul] at e
  rw [e] at h
  simpa only [map_mul, map_pow, map_neg, map_one, mul_assoc] using h

end SkewRibbonRecognition
