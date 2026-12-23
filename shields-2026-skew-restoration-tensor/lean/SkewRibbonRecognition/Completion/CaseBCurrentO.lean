-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBCurrentO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBCurrentO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBCurrentO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBBaseline
import SkewRibbonRecognition.Completion.CaseBListing
import SkewRibbonRecognition.Completion.CaseBOpposite
import SkewRibbonRecognition.Completion.CaseBFirstGrade

/-!
# The graded keyed current of the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current` and `ph:gradient`, for
the opposite field of the antitranspose `L.anti`: a finer of case `(b)` with the coarse factors
`V`, `V'` unchanged.  The coarse rows of the source `μ ∘ V` are the rows of `V†`
(`caseB_coarse_rows`), so the keyed array, the first grade and the current are taken over the
coarse pair `(V†, V'†)`.  Source: `landing_keyed_current_ok`, `landingWaveCurrents_of_first` of
`Completion/LineDeckWaveCur.lean`, with the case-(a) phase pair `(s, t)` read as `(t, s)` and
`ordinary_source_listing` replaced by `ordinary_source_listingB`.  The phase `v - t` is not used.

* `LandingWaveCurrentsO`: the effective current on every wave chart, at the keyed array of a
  profile pair.
* `landing_keyed_current_okBO`, `landingWaveCurrents_of_firstBO`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

theorem caseB_t_not_mem_betaX {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ}
    (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) : t ∉ betaX μ.E := fun h => by
  have := ((mem_betaX_iff_Xw hl.1.1 t).mp h).2.2
  have h2 := (ordinaryB_slots hl hc hph hW).2.1
  omega

section Main

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 4000000 in
open Polynomial in
/-- **The graded keyed current on the two-wave chart of arbitrary kinds**, from the support
conditions of the two waves.  At the first grade `μ` of the keyed difference, for every inverse
of the two-wave denominator,
`∑_{j,k} ev(ΔA^{[μ]})(j+1, k) (W K_Q U)_{jk} = 0`. -/
theorem landing_keyed_current_okBO {t s r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ}
    {Q β τ : ℕ} (Hb : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ) (κ κ' : Bool) (e e' : ℕ)
    (hok : WaveOK L.M r v t s B₀ C₀ κ e) (hok' : WaveOK L.M r v t s B₀ C₀ κ' e')
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k = 0)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L t s : F[X]) : F⟦X⟧) κ κ' e e' = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (landingEv L t (gradeDiff μ (cellProfile (antitranspose L.V)).2
        (cellProfile (antitranspose L.V')).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      actualCompress (wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' * Ginv)
        L.M r v t s B₀ C₀ (fun j => j.val + 1) (fun k => k.val) Q j k = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  classical
  have hc := Hb.hc
  have hph := Hb.hph
  have hr := Hb.hr
  have hv := Hb.hv
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hW := Hb.hW
  obtain ⟨hs1', hsv', ht0', htv'⟩ := ordinaryB_phases L.legal hc hph hW
  have hs1 : (0 : ℤ) ≤ t := by omega
  have hsv : t ≤ L.μ.width := by omega
  have ht0 : (0 : ℤ) ≤ s := by omega
  have htv : s ≤ L.μ.width := by omega
  have hr1 := (period_span L.legal).1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hN := span_landing (L := L)
  have hvr : v < r := by omega
  have hsvn : t ≤ v := by omega
  have htvn : s ≤ v := by omega
  have hr0 : 0 < r := by omega
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrspan : (r : ℤ) ≤ span L.μ.E := by omega
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  have hAV : IsConnectedSkew (antitranspose L.V) := oppPair_connected hV
  have hAV' : IsConnectedSkew (antitranspose L.V') := oppPair_connected hV'
  have hMA : span (antitranspose L.V) = L.M := by rw [oppPair_span]; rfl
  have hMA' : span (antitranspose L.V') = L.M := by rw [oppPair_span]; exact hM'
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinaryB_flags_of_lists L.legal hc hph hW hr hv B₀ C₀ Hb.hρ Hb.hκ
  have hsX : ((t : ℕ) : ℤ) ∉ betaX L.μ.E := caseB_t_not_mem_betaX L.legal hc hph hW
  have hrsX : ((r + t : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact caseB_rt_mem_betaX L.legal hc hph hW
  obtain ⟨hinj, eR, eC, hER, hEC⟩ := ordinary_source_listingB hc hph hW hr hv B₀ C₀ Hb.hBinj Hb.hCinj
    Hb.hBset Hb.hCset Hb.hlo hV rfl
  obtain ⟨hinj', eR', eC', hER', hEC'⟩ := ordinary_source_listingB hc hph hW hr hv B₀ C₀ Hb.hBinj
    Hb.hCinj Hb.hBset Hb.hCset Hb.hlo hV' hM'
  set V := (cellProfile (antitranspose L.V)).2
  set V' := (cellProfile (antitranspose L.V')).2
  have hs : V.schur = V'.schur := by
    have := oppPair_schur L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hAV, cellSchur_of_isConnectedSkew hAV'] at this
  have hsEU : (cellProfile L.E).2.schur = (cellProfile L.U).2.schur := by
    have := cellSchur_compose_eq L.legal hV hV' L.schur_eq
    rwa [cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV),
      cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV')] at this
  have hT : raisedTrace (cellProfile L.E).2 Q = raisedTrace (cellProfile L.U).2 Q := by
    have := Hb.hcurE
    unfold CurrentEq diagramRaisedTrace at this
    rwa [← Hb.hQ] at this
  -- the point
  set H := epsHK (L := L) L.M r t t s κ κ' e e' Ginv with hHdef
  set G := epsGK (L := L) t s κ κ' e e' with hGdef
  set P := epsPK (L := L) L.M r t κ κ' e e' with hPdef
  set ev := landingEv L t
  have hev := landingEv_injective L t
  have hmul : G * H = P := epsK_mul L.M r t t s κ κ' e e' Ginv hGinv
  have hmapC := map_constantCoeff_epsHK (L := L) L.M r t t s κ κ' e e' Ginv
  obtain ⟨hDu₀, hD₀⟩ := ordinaryB_fixed_units hc hph hW t L.M r v hr hv B₀ C₀ Hb.hBinj Hb.hCinj
    Hb.hρ Hb.hκ Hb.hlo
  set φ : (WaveRing F)⟦X⟧ →+* F := waveEv.comp PowerSeries.constantCoeff with hφdef
  have hmapGK := map_waveEv_GKinv ((landingBaseG L t s : F[X]) : F⟦X⟧)
    (landingBaseGinv (L := L) t s) (landingBaseGinv_mul (L := L) t s) κ κ' e e' Ginv hGinv
  have hφH : PowerSeries.map φ H = ((landingNeutralP L : F[X]) : F⟦X⟧) *
      landingBaseGinv (L := L) t s := by
    have h1 : PowerSeries.map φ H = PowerSeries.map waveEv (PowerSeries.map
        PowerSeries.constantCoeff H) := by
      refine PowerSeries.ext fun n => ?_
      simp [PowerSeries.coeff_map, φ]
    rw [h1, hmapC, map_mul, map_waveEv_wavePK, hmapGK]
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    have hD₀' := hD₀
    rw [← hφH, actualFixed_map, show ((actualFixed H L.M r v B₀ C₀).map φ).det =
      φ (actualFixed H L.M r v B₀ C₀).det from (RingHom.map_det φ _).symm] at hD₀'
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_isUnit_waveEv hD₀')
  have h0 : PowerSeries.coeff 0 H ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 0) hφH
    rw [PowerSeries.coeff_map, h, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul] at h1
    have hG := congrArg PowerSeries.constantCoeff (landingBaseGinv_mul (L := L) t s)
    rw [map_mul, map_one] at hG
    have hP0 : PowerSeries.constantCoeff ((landingNeutralP L : F[X]) : F⟦X⟧) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, coeff_landingNeutralP_low L (by omega)
        (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega)]
      exact landingX_ne_zero _
    exact hP0 (by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact h2
      · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one)
  have hcoarseV : ∀ (D : Diagram), IsConnectedSkew D → ∀ k₀ k,
      shiftCoeff G (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + s)
        = if k = k₀ then 1 else 0 := fun D hD k₀ k => by
    simp only [G, epsGK]
    rw [shiftCoeff_map, shiftCoeff_waveGK _ κ κ' e e' _ _
      (fun hκ hle => (hok.2 hκ).1 _ _ hle) (fun hκ hle => (hok'.2 hκ).1 _ _ hle),
      neutral_hcoarse t s r v hmix hr hv hvr htvn hrt _ (natZeta_injective _) k₀ k]
    split_ifs <;> simp
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' G ≠ 0 → natZeta (cellProfile D).2 k₀ * r + m' ≤ L.M * r + v →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + s)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' hn hle => by
    have hlt := natZeta_lt hD k₀
    rw [hDM] at hlt
    by_cases hme : κ = false ∧ m' = e
    · obtain ⟨hκ0, rfl⟩ := hme
      obtain ⟨q, hq⟩ := (hok.2 hκ0).2 _ hlt hle
      exact ⟨.inr q, hq⟩
    by_cases hme' : κ' = false ∧ m' = e'
    · obtain ⟨hκ0, rfl⟩ := hme'
      obtain ⟨q, hq⟩ := (hok'.2 hκ0).2 _ hlt hle
      exact ⟨.inr q, hq⟩
    · refine neutral_hY t s r v L.M hmix hr hv hvr B₀ C₀ Hb.hlo hCY hCY1 _
        (fun l => hDM ▸ natZeta_lt hD l) k₀ m' (fun h0 => hn ?_)
      simp only [G, epsGK, PowerSeries.coeff_map, coeff_waveGK, Polynomial.coeff_coe] at h0 ⊢
      rw [h0, if_neg hme, if_neg hme']
      simp
  have hBr : ∀ b, B₀ b < r := hB
  have hfixV : ∀ (D : Diagram), ∀ k₀ (q : FixIdx L.M v B₀),
      natZeta (cellProfile D).2 k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - natZeta (cellProfile D).2 k₀ * r) P = 0 := by
    intro D k₀ q hq
    set y := natZeta (cellProfile D).2 k₀
    have hb := hBr q.1.2
    have hge : y ≤ q.1.1.val := by
      by_contra hh
      have : (q.1.1.val + 1) * r ≤ y * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; omega
    obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = y + d := ⟨q.1.1.val - y, by omega⟩
    have he : q.1.1.val * r + B₀ q.1.2 - y * r = d * r + B₀ q.1.2 := by
      rw [hd, add_mul]; omega
    rw [hPdef, coeff_epsPK, neutral_hnull r v L.M hr hv hvr B₀ hBr hBX hBX1 _ k₀ q hq,
      if_neg (fun h => (hok.1 h.1).1 y q hq h.2), if_neg (fun h => (hok'.1 h.1).1 y q hq h.2), he,
      coeff_returnedShift_block L hr0 (by omega) L.M d _ hb (hsB _)]
    simp
  have hlet : ∀ x y : ℕ, y ≤ x → x ≤ L.M →
      PowerSeries.coeff ((x - y) * r + t) P = gradedEval ev (coherentLetter ((x : ℤ) - y)) := by
    intro x y hyx hxM
    obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    rw [show y + d - y = d by omega, show ((y + d : ℕ) : ℤ) - y = d by push_cast; ring,
      hPdef, coeff_epsPK,
      if_neg (fun h => (hok.1 h.1).2 d h.2.symm), if_neg (fun h => (hok'.1 h.1).2 d h.2.symm)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [zero_mul, zero_add, coeff_landingNeutralP_low L (by omega) hsX,
        coeff_returnedShift_of_not L.M r t _ fun j hj h => by
          have := (Finset.mem_Icc.mp hj).1
          have : 0 < j * r := Nat.mul_pos (by omega) hr0
          omega]
      simp only [Nat.cast_zero, coherentLetter, lt_self_iff_false, dite_false, dite_true,
        gradedEval_C, ev, landingEv_rho, map_zero, add_zero, mul_zero]
    · have hP0 : (landingNeutralP L).coeff (d * r + t) = 0 := by
        refine coeff_landingNeutralP_eq_zero _ ?_ (by omega) (by omega)
        rcases Nat.lt_or_ge d 2 with h2 | h2
        · left
          rw [show d = 1 by omega, one_mul]
          exact hrsX
        · right
          have : 2 * r ≤ d * r := Nat.mul_le_mul_right r h2
          have : ((2 * r : ℕ) : ℤ) ≤ ((d * r : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at this ⊢
          omega
      rw [hP0, show d * r + t = t + d * r by ring,
        coeff_returnedShift_at L.M r t _ hr0 (Finset.mem_Icc.mpr ⟨hd, by omega⟩)]
      have hd0 : ¬ ((d : ℤ) < 0) := by omega
      have hd1 : ¬ ((d : ℤ) = 0) := by omega
      simp only [coherentLetter, hd0, hd1, dite_false, map_mul, gradedEval_X, gradedEval_C, ev,
        map_zero, zero_add, add_zero]
      congr 3
      exact (landingEv_x L t ⟨d, hd⟩).symm
  have hRc : ∀ (D : Diagram), IsConnectedSkew D → span D = L.M →
      ∀ i, natXi (cellProfile D).2 i * r + t ≤ L.M * r + v := fun D hD hDM i => by
    have h1 := natXi_le hD i
    rw [hDM] at h1
    have := Nat.mul_le_mul_right r h1
    omega
  have hrow : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ x ∈ betaX D,
      ∃ j : Fin L.M, ((j.val + 1 : ℕ) : ℤ) = x := fun D hD hDM x hx => by
    obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hD x).mp hx
    exact ⟨⟨x.toNat - 1, by omega⟩, by simp only; omega⟩
  have hcol : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ y ∈ betaY D,
      ∃ k : Fin L.M, ((k.val : ℕ) : ℤ) = y := fun D hD hDM y hy => by
    obtain ⟨h1, h2, -⟩ := (mem_betaY_iff_Yw hD y).mp hy
    exact ⟨⟨y.toNat, by omega⟩, by simp only; omega⟩
  exact grade_keyed_current_clip ev (wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' * Ginv)
    H G P hmul h0 hmapC
    V V' hs (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v t s B₀ C₀ (by omega)
    (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V) (natXi_eq V')
    (natZeta_eq V') (fun i => (natXi_le hAV i).trans hMA.le) (fun i => (natXi_le hAV' i).trans hMA'.le) eR eC hER hEC eR' eC' hER' hEC'
    hinj hinj' (hcoarseV (antitranspose L.V) hAV) (hcoarseV (antitranspose L.V') hAV') (L.M * r + v) (hRc (antitranspose L.V) hAV hMA)
    (hRc (antitranspose L.V') hAV' hMA') (fun p => fix_row_le L.M r v B₀ hB p) (hYV (antitranspose L.V) hAV hMA) (hYV (antitranspose L.V') hAV' hMA')
    (hfixV (antitranspose L.V)) (hfixV (antitranspose L.V')) hlet hD (gradedEval_det_ne_zero ev hev V)
    (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
    (fun i => by
      obtain ⟨j, hj⟩ := hrow (antitranspose L.V) hAV hMA _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hcol (antitranspose L.V) hAV hMA _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hrow (antitranspose L.V') hAV' hMA' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V' i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hcol (antitranspose L.V') hAV' hMA' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V' l).symm⟩)
    μ (fun g hg j k => hlow g hg _ _)

end Main

end SkewRibbonRecognition.Comparison
