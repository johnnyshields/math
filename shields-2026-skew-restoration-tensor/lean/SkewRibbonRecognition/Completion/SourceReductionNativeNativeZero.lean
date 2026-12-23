-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeNativeZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeNativeZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeNativeZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeNativeClear
import SkewRibbonRecognition.Completion.SourceReductionNativeChannelsE
import SkewRibbonRecognition.Completion.SourceReductionTagTop
import SkewRibbonRecognition.Completion.SourceReductionMainJet
import SkewRibbonRecognition.Completion.SourceReductionPotFlag
import SkewRibbonRecognition.Completion.SourceReductionBlockPos

/-!
# The native/native channel has vanishing compensated derivative

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): for the native row of potential `0` against the native column of
potential `2 span`, the derivative of the cleared double sum has negative weight bound, hence
is zero, and the whole native/native term contributes nothing to the leading form.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeNativeZero

theorem zdeg_neg_eq_zero {σ K : Type*} [CommRing K] {w : σ → ℕ} {k : ℤ} (hk : k < 0)
    {p : MvPolynomial σ K} (hp : ZDeg w k p) : p = 0 := by
  by_contra h
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h
  have := hp d (MvPolynomial.mem_support_iff.mpr hd)
  have h0 : (0 : ℤ) ≤ (Finsupp.weight w d : ℤ) := by positivity
  omega

section bilinearZ

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ}
  {πr πc : κ → ℤ}

/-- **The tag derivative of a bilinear form is bounded at the direct-restoration weight.** -/
theorem dh_bilinear_form_zdeg (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc)
    {rv cv : ι ⊕ κ → Lambda} {β β' : ℤ} (hr : RowVec G rv β) (hc : ColVec G cv β') :
    ZDeg (pivW r v) (c0 + β - β' - lam) (dh tg (∑ a, ∑ b, rv a * Kr a b * cv b)) := by
  rw [map_sum]
  refine ZDeg.sum _ _ fun a _ => ?_
  rw [map_sum]
  refine ZDeg.sum _ _ fun b _ => ?_
  have hl := hr.bound a
  have hu := hc.bound b
  have hdl := hr.dstrict a
  have hdu := hc.dstrict b
  have key : dh tg (rv a * Kr a b * cv b) =
      rv a * Kr a b * dh tg (cv b) + rv a * dh tg (Kr a b) * cv b +
      dh tg (rv a) * Kr a b * cv b := by
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [key]
  refine ZDeg.add (ZDeg.add ?_ ?_) ?_
  · exact ZDeg.mono (by omega) ((hl.mul (G.hK a b)).mul hdu)
  · exact ZDeg.mono (by omega) ((hl.mul (G.dK a b)).mul hu)
  · exact ZDeg.mono (by omega) ((hdl.mul (G.hK a b)).mul hu)

/-- **The bilinear form itself is bounded at the direct-restoration weight.** -/
theorem bilinear_form_zdeg (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc)
    {rv cv : ι ⊕ κ → Lambda} {β β' : ℤ} (hr : RowVec G rv β) (hc : ColVec G cv β') :
    ZDeg (pivW r v) (c0 + β - β') (∑ a, ∑ b, rv a * Kr a b * cv b) := by
  refine ZDeg.sum _ _ fun a _ => ZDeg.sum _ _ fun b _ => ?_
  exact ZDeg.mono (by omega) (((hr.bound a).mul (G.hK a b)).mul (hc.bound b))

end bilinearZ

section eNatNatZero

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **The derivative of the cleared native/native channel vanishes** at the extreme flag
pair. -/
theorem e_natnat_dh_zero [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) {pp qq : Fin (eIM μ V).card}
    (hp : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) = 0)
    (hq : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) = 2 * span V) :
    dh n (eNatNatX hl hc hph hW (V := V) (μ.period * span V + μ.width - w) pp qq) = 0 := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  obtain ⟨G, -, -, -⟩ := native_channel_bundle hdat hr (span V) rfl (eCM_card hl hc hph hW V)
    hs0 hs ht0 ht hw0 hwv (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn
  have hZ := dh_bilinear_form_zdeg G (selectorRow_rowVec G (by rw [hp]; rfl))
    (selectorCol_colVec G (by rw [hq]; omega))
  refine zdeg_neg_eq_zero (w := pivW μ.period μ.width) (k := 2 * (span V : ℤ) + 0 - 2 * span V - 2 * L0) (by omega) ?_
  unfold eNatNatX
  rw [hp, hq] at hZ
  exact hZ

include hl hc hph hW in
/-- **The native row `i₀` of the first block has potential `0`.** -/
theorem e_pot_first_block (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card)
    (hp : (p : ℕ) = i0) :
    pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl p) = 0 := by
  have hdat := ordinaryNativeData hl hc hph hW
  have h := native_emb_block (d := hdat) (X := 0) (M := span V) (Nat.zero_le _) rfl p i0
    (by simp [chainUnion, hp])
  have h2 : (eIM μ V).orderEmbOfFin rfl p = (cutBp μ).orderEmbOfFin rfl i0 := by
    simpa using h
  rw [h2]
  exact pot_bp (d := hdat) (ord_bounds hl hc hph hW).1 _ (Finset.orderEmbOfFin_mem _ _ _)

include hl hc hph hW in
/-- **The native row at the right flag has potential `2 span`.** -/
theorem e_pot_right_flag (q : Fin (eIM μ V).card)
    (hqflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width) :
    pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl q) = 2 * (span V : ℤ) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  rw [hqflag]
  exact pot_flag hr hv0 hv _

include hl hc hph hW hV in
/-- **The cleared native/native channel has weight at most `0`** at the extreme flag pair. -/
theorem e_natnat_zdeg [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) {pp qq : Fin (eIM μ V).card}
    (hp : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) = 0)
    (hq : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) = 2 * span V) :
    ZDeg (pivW μ.period μ.width) 0
      (eNatNatX hl hc hph hW (V := V) (μ.period * span V + μ.width - w) pp qq) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  obtain ⟨G, -, -, -⟩ := native_channel_bundle hdat hr (span V) rfl (eCM_card hl hc hph hW V)
    hs0 hs ht0 ht hw0 hwv (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn
  have hZ := bilinear_form_zdeg G (selectorRow_rowVec G (by rw [hp]; rfl))
    (selectorCol_colVec G (by rw [hq]; omega))
  rw [hp, hq] at hZ
  unfold eNatNatX
  exact ZDeg.mono (by omega) hZ

set_option maxHeartbeats 800000 in
-- the jets of the coarse determinant and the substitution elaborate large terms
include hl hc hph hW hV in
/-- **The native/native term contributes nothing to the leading form.** -/
theorem e_natnat_term_ztop_zero [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ k : Fin (span V), WDeg (wPiv (M := span V)) (wPiv k) (q k))
    (hqt : ∀ k : Fin (span V), ZDeg (wPiv (M := span V)) ((wPiv k : ℤ) - 2 * L0 - 2) (dD n (q k)))
    (hnpiv : ∀ j : Fin (span V), pivIdx μ.period μ.width j ≠ n)
    {pp qq : Fin (eIM μ V).card}
    (hp : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) = 0)
    (hq : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) = 2 * span V)
    (K0 : ℕ) (hK0 : (K0 : ℤ) = 2 * ((∑ a, 2 * (portXs V a : ℤ)) -
      (∑ b, 2 * (portYs V b : ℤ))) - 2 * L0) :
    ztop (wPiv (M := span V)) (K0 : ℤ)
      (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
        ((coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
            (portYs V)).det ^ 2 *
          eNatNatX hl hc hph hW (V := V) (μ.period * span V + μ.width - w) pp qq))) = 0 := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHyps hl hc hph hW
  have hd := ordinaryNativeData hl hc hph hW
  have hM : ∀ a b, Jet (pivW μ.period μ.width) (dh n)
      (2 * (portXs V a : ℤ) - 2 * (portYs V b : ℤ)) (2 * L0 + 2)
      (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
        (portXs V) (portYs V) a b) := fun a b =>
    coarseGm_jet hd hs0 hs hsp ht0 ht htp (portXs V) (portYs V) hL
      (e := 2 * (μ.width : ℤ) - w) (by omega) n (by rw [hn]; ring) a b
  have hD := Jet.det _ (fun a => 2 * (portXs V a : ℤ)) (fun b => 2 * (portYs V b : ℤ)) hM
  have hX := e_natnat_zdeg hl hc hph hW hV hw0 hwv hL n hn hp hq
  have hdX := e_natnat_dh_zero hl hc hph hW hV hw0 hwv hL n hn hp hq
  set D := (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V)
    (portYs V)).det with hDdef
  set X := eNatNatX hl hc hph hW (V := V) (μ.period * span V + μ.width - w) pp qq with hXdef
  have hpz : ZDeg (pivW μ.period μ.width)
      ((∑ a, 2 * (portXs V a : ℤ) - ∑ b, 2 * (portYs V b : ℤ)) +
        (∑ a, 2 * (portXs V a : ℤ) - ∑ b, 2 * (portYs V b : ℤ)) + 0) (D ^ 2 * X) := by
    rw [pow_two]; exact (hD.1.mul hD.1).mul hX
  have hdp : dh n (D ^ 2 * X) = (dh n D * D + D * dh n D) * X := by
    rw [Derivation.leibniz, pow_two, Derivation.leibniz, hdX]
    simp only [smul_eq_mul, mul_zero]; ring
  have hdz : ZDeg (pivW μ.period μ.width) ((K0 : ℤ) - 1) (dh n (D ^ 2 * X)) := by
    rw [hdp]
    have h1 : ZDeg (pivW μ.period μ.width) ((K0 : ℤ) - 1 - 0) (dh n D * D) :=
      ZDeg.mono (by omega) (hD.2.mul hD.1)
    have h2 : ZDeg (pivW μ.period μ.width) ((K0 : ℤ) - 1 - 0) (D * dh n D) :=
      ZDeg.mono (by omega) (hD.1.mul hD.2)
    exact ZDeg.mono (by omega) ((h1.add h2).mul hX)
  rw [dD_substΨ_split n hnpiv q (D ^ 2 * X), ztop_add]
  rw [ztop_eq_zero_of_zdeg_lt (pivotTerms_zdeg hr hv0 hv n L0 q hqw hqt hpz) (by omega), add_zero]
  exact ztop_eq_zero_of_zdeg_lt
    (subst_zdeg hr hv0 hv q hqw hdz) (by omega)

end eNatNatZero

end nativeNativeZero

end SkewRibbonRecognition
