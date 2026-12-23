-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptySourceMixedAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptySourceMixedAssembly.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptySourceMixedAssembly.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptyReadoutHallTail
import SkewPeriodComparison.ProbeGaugeTransport

/-!
# The empty ordinary source against a smaller mixed source

For `prop:empty-source-mixed`, an actual lower-area mixed child lands in the
literal source inner. The parent comparison uses the geometric horizontal
representative when needed, but leakage is proved for the original supplied
empty reading, at every prime-power cutoff.
-/

namespace SkewPeriodComparison.EmptySourceMixedAssembly

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open EmptySourceMixed EmptyReadoutHallTail OrdinaryTransfer

noncomputable section

private theorem gluing_compose (ω : MarkedInner) (D : Diagram) :
    (toCornerMark ω).toGluing.compose D = ω.compose D :=
  ((toCornerMark ω).toGluing_compose D).trans (toCornerMark_compose ω D)

private theorem gluing_schur {E : Diagram} (hE : IsConnectedSkew E) :
    cellSchur E = GluingCore.cellSchur E :=
  (cellSchur_eq_corner hE).trans (CornerGluing.cellSchur_eq_gluing E hE.1)

private def horizontalMark (ω : MarkedInner) : MarkedInner := emptyMarkH ω.E

private def horizontalOuter (ω : MarkedInner) (D : Diagram) : Diagram :=
  ProbeGaugeTransport.gaugeOuter (decide (ω.case = .b)) D

private theorem readout_inner_connected {ω : MarkedInner} (hω : ω.IsReadoutLegal) :
    IsConnectedSkew ω.E := by
  rcases hω with h | ⟨h, _⟩
  · exact h.1.1
  · exact h

private theorem horizontal_empty {ω : MarkedInner} (hω : ω.IsReadoutLegal) :
    (horizontalMark ω).IsLegalEmpty := ⟨emptyMarkH_isLegal (readout_inner_connected hω), rfl⟩

private theorem horizontalMark_eq {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W = ∅) :
    ω = horizontalMark ω := by
  rcases hω.1.2 with h | h
  · exact MarkedInner.eq_emptyMarkH h
  · exact (h.1.ne_empty hW).elim

private theorem horizontal_period {ω : MarkedInner} (hω : ω.IsReadoutLegal) (hW : ω.W = ∅) :
    (horizontalMark ω).period = ω.period := by
  rcases hω with h | ⟨_, hv⟩
  · exact (congrArg MarkedInner.period (horizontalMark_eq h hW)).symm
  · rw [hv, SkewMarkedFactor.empty_period_eq]
    rfl

private theorem horizontal_placement {ω : MarkedInner} (hω : ω.IsReadoutLegal) (hW : ω.W = ∅)
    {D : Diagram} (hD : D.Nonempty) :
    (horizontalMark ω).compose (horizontalOuter ω D) = ω.compose D := by
  rcases hω with h | ⟨_, hv⟩
  · have he := horizontalMark_eq h hW
    have hc : ω.case = .a := congrArg MarkedInner.case he
    have hD' : horizontalOuter ω D = D := by
      simp [horizontalOuter, ProbeGaugeTransport.gaugeOuter, hc]
    rw [hD', ← he]
  · have houter : horizontalOuter ω D = antitranspose D := by
      have hc : ω.case = .b := congrArg MarkedInner.case hv
      simp [horizontalOuter, ProbeGaugeTransport.gaugeOuter, hc]
    rw [houter, hv]
    change (emptyMarkH ω.E).compose (antitranspose D) = (emptyMarkV ω.E).compose D
    have ha : (antitranspose D).Nonempty := antitranspose_nonempty_iff.mpr hD
    simpa only [antitranspose_antitranspose] using compose_emptyMarks_antitranspose ha ω.E

private theorem horizontal_width_chart {ω : MarkedInner} {D : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) :
    (Chart.mk (horizontalOuter ω D) (horizontalMark ω)).IsProperLegal := by
  refine ⟨ProbeGaugeTransport.gaugeOuter_connected _ hω.1, ?_, hω.2.2.1,
    (horizontal_empty hω.2.2.2).1⟩
  change 2 ≤ (horizontalOuter ω D).card
  exact (ProbeGaugeTransport.gaugeOuter_card _ D).symm ▸ hω.2.1

/-- The geometric source chart used to extract the inherited child.
It is literal: the parent is unchanged in both empty gauges. -/
def horizontalSourceChart (ω : MarkedInner) (D : Diagram) : GluingCore.Chart :=
  GluingCore.Chart.mk (horizontalOuter ω D) (toCornerMark (horizontalMark ω)).toGluing

private theorem horizontal_core_parent {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsReadoutLegal) (hW : ω.W = ∅) (hD : D.Nonempty) :
    (horizontalSourceChart ω D).parent = ω.compose D := by
  change (toCornerMark (horizontalMark ω)).toGluing.compose (horizontalOuter ω D) = _
  rw [gluing_compose, horizontal_placement hω hW hD]

/-- Every prime power on the reversed clock yields leakage for the given
ordinary reading, the one whose outer and modified map were supplied. -/
theorem empty_source_reversed_leakage {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅)
    {q a b d ℓ e : ℕ} (hland : HasMixedChartAt ω.E q)
    (hp : ω.period.toNat = a * d) (hq : q = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b)
    (hℓ : ℓ.Prime) (he : 1 ≤ e) (hL : ℓ ^ e ∣ a) (j : ℕ+)
    (hj : cutoff b (ℓ ^ e) ≤ (j : ℕ)) :
    pDeriv ((a / ℓ ^ e) * q) (compositionMap ω (pPoly j)) ≠ 0 :=
  empty_source_leaks_of_hall_tail hland (empty_readout_hall_tail hω ho hW q)
    hp hq hb hba hd hcop hℓ he hL j hj

private theorem readout_period_pos {ω : MarkedInner} (hω : ω.IsReadoutLegal) (hW : ω.W = ∅) :
    0 < ω.period := by
  rw [← horizontal_period hω hW]
  exact (horizontal_empty hω).1.period_pos

private theorem empty_vertical_map (E : Diagram) (hE : IsConnectedSkew E) :
    compositionMap (emptyMarkV E) = (compositionMap (emptyMarkH E)).comp schurInvolution := by
  have he := empty_vertical_series_product hE
  -- The algebra equality follows on the complete generators from the inverse series.
  let Φ := (compositionMap (emptyMarkH E)).toRingHom
  have hElementary : PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkH E)) *
      PowerSeries.map (Φ.comp schurInvolution.toRingHom) hSeries = 1 := by
    have hm := congrArg (PowerSeries.map Φ) eSeries_mul_hSeries
    rw [map_mul, map_one] at hm
    have he' : PowerSeries.map (Φ.comp schurInvolution.toRingHom) hSeries =
        PowerSeries.rescale (-1) (PowerSeries.map Φ eSeries) := by
      apply PowerSeries.ext
      intro n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        hSeries, eSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      change Φ (schurInvolution (hPos n)) = _
      rw [schurInvolution_hPos]
      simp [Φ]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    change PowerSeries.rescale (-1) (PowerSeries.map Φ hSeries) *
      PowerSeries.map (Φ.comp schurInvolution.toRingHom) hSeries = 1
    rw [he', ← map_mul, mul_comm (PowerSeries.map Φ hSeries), hm, map_one]
  have hf : emptyRowSeries (emptyMarkV E) =
      PowerSeries.map (Φ.comp schurInvolution.toRingHom) hSeries := by
    calc
      _ = emptyRowSeries (emptyMarkV E) *
          (PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkH E)) *
            PowerSeries.map (Φ.comp schurInvolution.toRingHom) hSeries) := by rw [hElementary, mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm (emptyRowSeries (emptyMarkV E)), he, one_mul]
  apply MvPolynomial.algHom_ext
  intro j
  have hh := congrArg (PowerSeries.coeff (j : ℕ)) hf
  rw [emptyRowSeries, PowerSeries.coeff_map, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk] at hh
  rw [hPos_pnat] at hh
  exact hh

private theorem empty_readout_covariance {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) {k : ℕ} (hk : 0 < k) (f : Lambda) :
    pDeriv (k * ω.period.toNat) (compositionMap ω f) =
      ooSigma ω * ooChi ω ^ k * compositionMap ω (pDeriv k f) := by
  rcases hω with hl | ⟨hE, he⟩
  · exact oo_hall_covariance hl ho hk f
  · rw [he]
    let H := emptyMarkH ω.E
    let V := emptyMarkV ω.E
    have hχ : ooChi V = -ooChi H := by
      have hξ : xi V = xi H := by
        change pDeriv (emptyMarkV ω.E).period.toNat (cellSchur ω.E) =
          pDeriv (emptyMarkH ω.E).period.toNat (cellSchur ω.E)
        rw [SkewMarkedFactor.empty_period_eq]
      have hσV : ooSigma V = -1 := rfl
      have hσH : ooSigma H = 1 := rfl
      simp only [ooChi, hσV, hσH, hξ, neg_one_mul, one_mul]
    have hσV : ooSigma V = -1 := rfl
    have hσH : ooSigma H = 1 := rfl
    have hoH : H.IsOrdinary := by simp [H, emptyMarkH, MarkedInner.IsOrdinary, AttachCase.IsMixed]
    change pDeriv (k * V.period.toNat) (compositionMap V f) =
      ooSigma V * ooChi V ^ k * compositionMap V (pDeriv k f)
    have hper : V.period = H.period := SkewMarkedFactor.empty_period_eq _
    rw [hper, show compositionMap V = (compositionMap H).comp schurInvolution from
      empty_vertical_map ω.E hE]
    simp only [AlgHom.comp_apply]
    rw [oo_hall_covariance (emptyMarkH_isLegal hE) hoH hk, pDeriv_schurInvolution hk,
      hσH, hσV, hχ]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [map_mul, map_pow, map_neg, map_one, Nat.succ_sub_one, pow_succ, neg_mul]
    ring

/-- Period covariance transfers Hall annihilation of a homogeneous modified
image to each active power-sum image in the supplied ordinary readout. -/
theorem active_of_readout {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) {s n : ℕ} (hs : 0 < s) {Q : Lambda}
    (hQ : Q.IsWeightedHomogeneous degWeight n)
    (hχ : pDeriv s (ooChi ω) = 0) (hΦ : pDeriv s (compositionMap ω Q) = 0)
    (j : ℕ+) (hj : j ∈ (powerSumEquiv.symm Q).vars) :
    pDeriv s (compositionMap ω (pPoly j)) = 0 := by
  have hp : 0 < ω.period.toNat := SkewMarkedFactor.readout_period_pos hω
  have hσ₀ : ooSigma ω ≠ 0 := by unfold ooSigma; split <;> simp
  have hn : ooChi ω ≠ 0 := mul_ne_zero hσ₀ (xi_ne_zero hω ho)
  have hσ : pDeriv s (ooSigma ω) = 0 := by unfold ooSigma; split <;> simp
  have step (k : ℕ+) (f : Lambda) (hf : pDeriv s (compositionMap ω f) = 0) :
      pDeriv s (compositionMap ω (pDeriv k f)) = 0 := by
    have he := congrArg (pDeriv s) (empty_readout_covariance hω ho k.pos f)
    change pDeriv s (pDeriv ((k : ℕ) * ω.period.toNat) (compositionMap ω f)) =
      pDeriv s (ooSigma ω * ooChi ω ^ (k : ℕ) * compositionMap ω (pDeriv k f)) at he
    rw [pDeriv_commute hs (Nat.mul_pos k.pos hp), hf, map_zero, Derivation.leibniz,
      derivation_eq_zero_mul hσ (derivation_eq_zero_pow hχ _)] at he
    simp only [smul_eq_mul, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hσ₀ (pow_ne_zero _ hn))
  have stock (l : List ℕ+) (f : Lambda) (hf : pDeriv s (compositionMap ω f) = 0) :
      pDeriv s (compositionMap ω (pDerivWord (l.map fun k : ℕ+ => (k : ℕ)) f)) = 0 := by
    induction l generalizing f with
    | nil => exact hf
    | cons k l ih =>
      rw [List.map_cons, KernelAux.pDerivWord_cons]
      exact ih _ (step k f hf)
  let Φ : Lambda →ₐ[ℚ] Lambda := (compositionMap ω).comp powerSumEquiv.toAlgHom
  have hstock (l : List ℕ+) : pDeriv s (Φ (coordinateWord l (powerSumEquiv.symm Q))) = 0 := by
    change pDeriv s (compositionMap ω (powerSumEquiv (coordinateWord l (powerSumEquiv.symm Q)))) = 0
    rw [← pDerivWord_powerSumEquiv, powerSumEquiv.apply_symm_apply]
    exact stock l Q hΦ
  have he := active_generators_fixed (pDeriv s) Φ (homogeneous_powerSumEquiv_symm hQ) hstock j hj
  change pDeriv s (compositionMap ω (powerSumEquiv (MvPolynomial.X j))) = 0 at he
  rwa [powerSumEquiv_X] at he

/-- The supplied mark's normalization for a connected outer, including
the actual vertical empty reading. -/
theorem supplied_normalization {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    {D : Diagram} (hD : IsConnectedSkew D) :
    compositionMap ω (cellSchur D) = fullNormalizer ω D * cellSchur (ω.compose D) := by
  rcases hω with hl | ⟨hE, he⟩
  · exact compositionMap_cellSchur hl hD
  · have hVOrd : (emptyMarkV ω.E).IsOrdinary := by
      simp [emptyMarkV, MarkedInner.IsOrdinary, AttachCase.IsMixed]
    rw [he, empty_vertical_map _ hE, AlgHom.comp_apply, ← cellSchur_antitranspose,
      compositionMap_cellSchur (emptyMarkH_isLegal hE) (isConnectedSkew_antitranspose hD)]
    have ha := antitranspose_nonempty_iff.mpr hD.2.1
    have hcomp := compose_emptyMarks_antitranspose ha ω.E
    rw [antitranspose_antitranspose] at hcomp
    rw [hcomp]
    unfold fullNormalizer normalizationFactor
    rw [signExponent_ordinary hVOrd, signExponent_ordinary
      (show (emptyMarkH ω.E).IsOrdinary by simp [emptyMarkH, MarkedInner.IsOrdinary, AttachCase.IsMixed])]
    have hZ : normalizerDiagonal (emptyMarkV ω.E) = normalizerDiagonal (emptyMarkH ω.E) := by
      unfold normalizerDiagonal hatMiddleFin
      rw [EsDiff.middle_empty (ω := emptyMarkV ω.E) rfl,
        EsDiff.middle_empty (ω := emptyMarkH ω.E) rfl]
      rfl
    simp only [normalizerRow, normalizerColumn, show (emptyMarkH ω.E).W = ∅ from rfl,
      show (emptyMarkV ω.E).W = ∅ from rfl, EsDiff.hatMarkFin_empty, cellSchur_empty, one_pow,
      one_mul, hZ, card_antitranspose, span_antitranspose, pow_zero]

private theorem readout_chi_fixed {ω : MarkedInner} (hω : ω.IsReadoutLegal) (hW : ω.W = ∅)
    {s : ℕ} (hs : 0 < s) (hE : pDeriv s (cellSchur ω.E) = 0) : pDeriv s (ooChi ω) = 0 := by
  have hp : 0 < ω.period.toNat := by have := readout_period_pos hω hW; omega
  have hx : pDeriv s (xi ω) = 0 := by rw [xi, pDeriv_commute hs hp, hE, map_zero]
  have hσ : pDeriv s (ooSigma ω) = 0 := by unfold ooSigma; split <;> simp
  exact derivation_eq_zero_mul hσ hx

private theorem parent_mode_killed {ω : MarkedInner} (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    (hW : ω.W = ∅) {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 0 < s)
    (hE : pDeriv s (cellSchur ω.E) = 0) (hPar : pDeriv s (cellSchur (ω.compose D)) = 0)
    (j : ℕ+) (hj : (j : ℕ) = span D) : pDeriv s (compositionMap ω (pPoly j)) = 0 := by
  have hχ := readout_chi_fixed hω hW hs hE
  have hp : 0 < ω.period.toNat := by have := readout_period_pos hω hW; omega
  have hx : pDeriv s (xi ω) = 0 := by rw [xi, pDeriv_commute hs hp, hE, map_zero]
  have hA : normalizerRow ω = 1 := by rw [normalizerRow, hW, cellSchur_empty]
  have hB : normalizerColumn ω = 1 := by
    rw [normalizerColumn, EsDiff.hatMarkFin_empty hW, cellSchur_empty]
  have hZ : pDeriv s (normalizerDiagonal ω) = 0 := by
    have hsign : pDeriv s (edgeSign ω 1 : Lambda) = 0 := by simp
    rw [xi_factor_normalizers hω ho, hA, hB, mul_one, mul_one] at hx
    simp only [Derivation.leibniz, hsign, smul_eq_mul, mul_zero, add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left (edgeSign_ne_zero ω 1)
  have hN : pDeriv s (fullNormalizer ω D) = 0 := by
    unfold fullNormalizer normalizationFactor
    rw [hA, hB, one_pow, one_pow, one_mul, one_mul]
    exact derivation_eq_zero_mul (by simp) (derivation_eq_zero_pow hZ _)
  have hΦ : pDeriv s (compositionMap ω (cellSchur D)) = 0 := by
    rw [supplied_normalization hω hD, Derivation.leibniz, hN, hPar]
    simp
  exact active_of_readout hω ho hs (isWeightedHomogeneous_cellSchur hD.1)
    hχ hΦ j (outer_span_active hD hj)

/-- A harmonic above the ordinary period kills the active span mode of an
empty supplied readout whenever it kills the parent. No mixed chart on the
ordinary inner is needed: the inner itself has span equal to the period. -/
theorem parent_mode_killed_of_large_harmonic {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) {D : Diagram} (hD : IsConnectedSkew D)
    {s : ℕ} (hs : ω.period.toNat < s) (hPar : pDeriv s (cellSchur (ω.compose D)) = 0)
    (j : ℕ+) (hj : (j : ℕ) = span D) : pDeriv s (compositionMap ω (pPoly j)) = 0 := by
  have h := (horizontal_empty hω).span_eq
  change (span ω.E : ℤ) = (horizontalMark ω).period at h
  rw [horizontal_period hω hW] at h
  have hsp : span ω.E = ω.period.toNat := by
    exact (congrArg Int.toNat h)
  exact parent_mode_killed hω ho hW hD (Nat.zero_lt_of_lt hs)
    (pDeriv_cellSchur_eq_zero_of_span_lt (hsp ▸ hs)) hPar j hj

/-- The landed-chart contradiction keeps the supplied outer as the active
mode's source. The horizontal geometric representative is used only for
the span grid, not for the ordinary Hall map. -/
theorem empty_source_mixed_of_actual_landing {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hW : ω.W = ∅) (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hland : HasMixedChartAt ω.E η.period.toNat)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  have hread := hω.2.2.2
  have hef := horizontal_empty hread
  have hgeo := horizontal_width_chart hω
  have hplacement := horizontal_placement hread hW hω.1.2.1
  have hp' : (horizontalMark ω).period.toNat = a * d := by
    rw [horizontal_period hread hW, hp]
  have hPar' : cellSchur ((horizontalMark ω).compose (horizontalOuter ω D)) =
      cellSchur (η.compose C) := (congrArg cellSchur hplacement).trans hPar
  obtain ⟨K, hK, hDspan, -⟩ := empty_source_outer_grid hef hη.2.2.2
    hgeo.1 hη.1 hV hgeo.2.1 hPar' hinner hb hd hcop hp' hq
  have hspan : span D = 1 + b * K := (ProbeGaugeTransport.gaugeOuter_span _ D).symm.trans hDspan
  let ℓ := a.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  have hL : ℓ ^ 1 ∣ a := by simpa only [pow_one] using Nat.minFac_dvd a
  let k := a / ℓ ^ 1
  let s := k * η.period.toNat
  have hk : 0 < k := (reversed_clock hb hba hd hcop hℓ (e := 1) le_rfl hL).2.1
  have hs : 0 < s := Nat.mul_pos hk (by rw [hq]; exact Nat.mul_pos hb hd)
  have hqS : η.period.toNat ∣ s := dvd_mul_left _ _
  have hzero := mixed_period_derivative_zero hη.2.2.2.readoutLegal hm hη.1 hk
  change pDeriv s (cellSchur (η.compose C)) = 0 at hzero
  rw [← hPar] at hzero
  have hE := landed_mixed_hall_zero hland hs hqS
  let j : ℕ+ := ⟨span D, Finset.card_pos.mpr (hω.1.2.1.image content)⟩
  have hj : cutoff b (ℓ ^ 1) ≤ (j : ℕ) := by
    change cutoff b (ℓ ^ 1) ≤ span D
    rw [hspan]
    exact cutoff_le_outer_span hK
  exact (empty_source_reversed_leakage hread ho hW hland hp hq hb hba hd hcop hℓ le_rfl hL j hj)
    (parent_mode_killed hread ho hW hω.1 hs hE hzero j rfl)

/-- The lower-area landing closes the empty-source contradiction once the
strict beta comparison has supplied its actual inherited component. -/
theorem empty_source_mixed_of_lower_readout {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hW : ω.W = ∅) (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hmin : (GluingCore.Chart.mk C (toCornerMark η).toGluing).IsSourceMinimal
      ((toCornerMark η).toGluing.compose C))
    (hnl : ¬ GluingCore.LineInner (toCornerMark η).toGluing)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hVspan : 2 ≤ span V) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hLower : LowerLanding (ω.compose D).card)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  have hplace := horizontal_placement hω.2.2.2 hW hω.1.2.1
  have hPar' := (congrArg cellSchur hplace).trans hPar
  have hLower' : LowerLanding ((horizontalMark ω).compose (horizontalOuter ω D)).card := by
    rw [hplace]
    exact hLower
  have hland := land_inherited_mixed_chart (horizontal_width_chart hω) hη hm hmin hnl
    hPar' hVmem hVspan hinner hLower'
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  exact empty_source_mixed_of_actual_landing hω hη hW ho hm hV hPar hinner hland hp hq hb hba hd hcop

set_option maxHeartbeats 1000000 in
/-- The strict nondividing discrete-source comparison is impossible in either
supplied empty reading. The two source-minimality inputs are in the geometric
chart API; restoration and rooted key invariance are needed only below the
area of the supplied parent. -/
theorem empty_source_mixed_readout {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hW : ω.W = ∅) (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hminω : (horizontalSourceChart ω D).IsSourceMinimal (horizontalSourceChart ω D).parent)
    (hminη : (GluingCore.Chart.mk C (toCornerMark η).toGluing).IsSourceMinimal
      ((toCornerMark η).toGluing.compose C))
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hLower : LowerLanding (ω.compose D).card) : False := by
  have hread := hω.2.2.2
  have hgeo := horizontal_width_chart hω
  have hplace := horizontal_placement hread hW hω.1.2.1
  have hωC : IsConnectedSkew (ω.compose D) := by
    rw [← hplace]
    exact hgeo.2.2.2.isConnectedSkew_compose hgeo.1
  have hηC := hη.2.2.2.isConnectedSkew_compose hη.1
  have hnl : ¬ GluingCore.LineInner (toCornerMark η).toGluing :=
    fun h => not_mixed_of_line hη.2.2.2 hη.2.2.1 h hm
  have hPar' : GluingCore.cellSchur (horizontalSourceChart ω D).parent =
      GluingCore.cellSchur ((toCornerMark η).toGluing.compose C) := by
    rw [horizontal_core_parent hread hW hω.1.2.1, gluing_compose]
    exact (gluing_schur hωC).symm.trans (hPar.trans (gluing_schur hηC))
  have hltCore : (GluingCore.Chart.mk C (toCornerMark η).toGluing).period <
      (horizontalSourceChart ω D).period := by
    change η.period < (horizontalMark ω).period
    rwa [horizontal_period hread hW]
  have hdis' : CornerGluing.HasDiscreteInterior (horizontalSourceChart ω D).D :=
    ProbeGaugeTransport.gauge_discrete _ hdis
  have ht' : (CornerGluing.diagramInterior (horizontalSourceChart ω D).D).Nonempty := by
    apply Finset.card_pos.mp
    rw [show (horizontalSourceChart ω D).D = horizontalOuter ω D from rfl,
      show (CornerGluing.diagramInterior (horizontalOuter ω D)).card =
        (CornerGluing.diagramInterior D).card from ProbeGaugeTransport.gauge_interior_card _ D]
    exact Finset.card_pos.mpr ht
  obtain ⟨V, hVmem, hV, hVeq, -, hbranch⟩ :=
    GluingCore.beta_reduction hminω hminη hPar' hltCore hnl hdis' ht'
  have hE := readout_inner_connected hread
  have hVspan : 2 ≤ span V := by
    by_contra! h
    have hpos : 0 < span V := Finset.card_pos.mpr (hV.2.1.image content)
    have hs : GluingCore.span V = 1 := by change span V = 1; omega
    have heq := (hbranch.1 hs).1
    change GluingCore.cellSchur ω.E = GluingCore.cellSchur η.E at heq
    exact hβ ((gluing_schur hE).trans (heq.trans (gluing_schur hη.2.2.2.1.1).symm))
  have hinner : cellSchur (η.compose V) = cellSchur ω.E := by
    change GluingCore.cellSchur ω.E =
      GluingCore.cellSchur ((toCornerMark η).toGluing.compose V) at hVeq
    rw [gluing_compose] at hVeq
    exact (gluing_schur (hη.2.2.2.isConnectedSkew_compose hV)).trans
      (hVeq.symm.trans (gluing_schur hE).symm)
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg (readout_period_pos hread hW).le
  have hq₀ := hη.2.2.2.period_toNat_cast
  have hqpos : 0 < η.period.toNat := by
    have hp : 0 < η.period := hη.2.2.2.period_pos
    omega
  have hlt' : η.period.toNat < ω.period.toNat := by omega
  have hnd' : ¬ η.period.toNat ∣ ω.period.toNat := fun h =>
    hnd (by simpa only [hp₀, hq₀] using Int.natCast_dvd_natCast.mpr h)
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := gcd_data hqpos hlt' hnd'
  exact empty_source_mixed_of_lower_readout hω hη hW ho hm hminη hnl hPar hVmem
    hVspan hinner hLower hp hq (by omega) hba hd hcop

end
end SkewPeriodComparison.EmptySourceMixedAssembly
