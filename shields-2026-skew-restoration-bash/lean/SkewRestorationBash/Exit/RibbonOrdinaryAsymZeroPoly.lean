/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowDichotomy

/-!
# A window with zero corner is a polynomial matrix in the top raw

TODO-COPIED from the zero-corner branch of `bandResidueDichotomy`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)
local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 1600000 in
/-- A window of a read diagram with zero corner is the image of a polynomial matrix over the
lower field. -/
theorem band_poly_of_zero_corner {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hz : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) :
    ∃ Zp : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X],
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
        Zp.map (noTailTopEval ω.width) := by
  have het : (noTailTopEval ω.width).comp (Polynomial.C :
      markedCapLowerField ω.width →+* (markedCapLowerField ω.width)[X]) =
      noTailLowerEmbedding ω.width := by
    ext x
    change positiveRawEmbedding (markedCapRawEval ω.width (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters ω.width) x)
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this; omega
  have h0b : 0 * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by omega
  have hcutL : HasPhysicalSquareCutBefore H (j * ω.period.toNat) := cH.1 j hj hjM.le
  have hcutR : HasPhysicalSquareCutBefore H (j * ω.period.toNat + (ω.width + 1)) := by
    rw [← Nat.add_assoc]; exact cH.2 j hjM
  have hcut0 : HasPhysicalSquareCutBefore H 0 := by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcut0' : HasPhysicalSquareCutBefore H (0 * ω.period.toNat + (ω.width + 1)) := by
    rw [Nat.zero_mul, Nat.zero_add]; exact hcap
  have hcut0'' : HasPhysicalSquareCutBefore H (0 * ω.period.toNat) := by
    rw [Nat.zero_mul]; exact hcut0
  obtain ⟨hg, s, r, c, V, hAV, hVA, hrR, hcC, hQj, hrv, hcv⟩ :=
    link_window_data' H hTop hjb hcutL hcutR
  obtain ⟨hg0, s0, r0, c0, V0, hAV0, hVA0, hrR0, hcC0, hQ0⟩ :=
    link_window_data H hTop h0b hcut0'' hcut0'
  -- the two windows as conjugated embedded inverses
  set R := oneTailOriginalRead H hH hNH false with hR
  have e : ∀ jj (hb : jj * ω.period.toNat + (ω.width + 1) ≤ N + 1),
      oneTailBand R ω.period.toNat ω.width jj =
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have hbandj : oneTailBand R ω.period.toNat ω.width j =
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg) (embeddedNegativeInverse r c V) :=
    (e j hjb).trans hQj
  have hband0 : oneTailBand R ω.period.toNat ω.width 0 =
      normalizedInverse (toeplitzGaugeUnit (ω.width + 1) hg) (embeddedNegativeInverse r0 c0 V0) :=
    (e 0 h0b).trans hQ0
  -- the regular cap gauge
  let Acap := OneTailActualCap.ofCut H ω.width hcap
  let gh : (PowerSeries (markedCapLowerField ω.width)[X])ˣ :=
    liveCapPolynomialGauge (livePhysicalLowerLetters ω.width) Acap.lowerInverse Acap.no_zero
  let Gh : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width)[X])ˣ :=
    Units.map (powerSeriesToeplitz ω.width).toMonoidHom gh
  have hgh0 : PowerSeries.constantCoeff (gh : PowerSeries (markedCapLowerField ω.width)[X]) = 1 := by
    have h := congrArg PowerSeries.constantCoeff gh.val_inv
    rw [map_mul] at h
    have h2 : PowerSeries.constantCoeff gh.inv = 1 := by
      change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
      simp [PowerSeries.constantCoeff_invOfUnit]
    rw [h2, mul_one] at h
    simpa using h
  -- the window gauge is the image of the regular gauge
  have hGg : toeplitzGaugeUnit (ω.width + 1) hg =
      Units.map (noTailTopEval ω.width).mapMatrix.toMonoidHom Gh := by
    have hT := congrArg (fun G : (Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys)ˣ =>
      (G : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys))
      (ordinary_one_tail_original_gauge Acap hcap)
    apply Units.ext
    apply Matrix.ext
    intro i k
    change Shields.toeplitzLower (wholeCreationCoefficients (cellProfile H).2 hTop) (ω.width + 1) i k =
      noTailTopEval ω.width (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k)
    have hT' := congrFun (congrFun hT i) k
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (directedMarkedCap H ω.width : PowerSeries Kphys)) (ω.width + 1) i k =
      markedCapRawEval ω.width (Shields.toeplitzLower (fun n => PowerSeries.coeff n
        (gh : PowerSeries (markedCapLowerField ω.width)[X])) (ω.width + 1) i k) at hT'
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply] at hT' ⊢
    by_cases hik : k.val ≤ i.val
    · rw [ite_eq_left hik] at hT' ⊢
      rw [Polynomial.coeff_coe] at hT'
      have hle : i.val - k.val ≤ ω.width := (Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
      have hlt : ω.width < N + 1 := by omega
      rw [ordinary_no_tail_gauge_coeff_cut (⟨H, hTop⟩ : NoTailRead N) hlt hcap _ hle]
      exact congrArg positiveRawEmbedding hT'
    · rw [ite_eq_right hik]
      rw [ite_eq_right hik, map_zero]
  have hzero : ∀ top bot, r top = Fin.last ω.width → c bot = 0 → V bot top = 0 := by
    intro top bot htop hbot
    have h := congrFun (congrFun hbandj 0) (Fin.last ω.width)
    rw [normalizedInverse_corner hg ω.width] at h
    have h2 := embed_apply_flags r c V bot top
    rw [hbot, htop] at h2
    have h3 : embeddedNegativeInverse r c V 0 (Fin.last ω.width) = 0 := h.symm.trans hz
    rw [h2] at h3
    exact neg_eq_zero.mp h3
  obtain ⟨Vp, hVp⟩ := polyInverse_of_corner_zero r c V hAV hzero
  have hbandp : oneTailBand R ω.period.toNat ω.width j =
      (normalizedInverse Gh (embeddedNegativeInverse r c Vp)).map (noTailTopEval ω.width) := by
    rw [hbandj, hGg, ← hVp, ← embed_map_ring, normalizedInverse_map_ring]

  exact ⟨_, hbandp⟩

end SkewRestorationBash
