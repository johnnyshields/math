-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBWaveOrientO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBWaveOrientO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBWaveOrientO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBArrayO
import SkewRibbonRecognition.Comparison.LandingEmptyWaveNum
import SkewRibbonRecognition.Comparison.LandingEmptyWaveDen

/-!
# The wave orientations of the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses` and `ph:gradient`
(equations `ph:ordinary-baseline`, `ph:ordinary-gradient`) for the opposite field of a finer of case
`(b)` over the coarse pair `(V†, V'†)`.  Source: `landing_wave_numerator_orientation_noδ`
(`Comparison/LandingEmptyWaveNum.lean`) and `landing_wave_denominator_orientation_noδ`
(`Comparison/LandingEmptyWaveDen.lean`), with the case-(a) phase pair `(s, t)` read as `(t, s)`,
`ordinary_source_listing` replaced by `ordinary_source_listingB` and the coarse profiles
`(cellProfile L.V).2`, `(cellProfile L.V').2` by `oppP_caseB L`, `oppP_caseB' L`.  The phase `v - t` is not used.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

section Whole

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 2000000 in
open Polynomial in
/-- **The numerator cutoff equation for one coarse orientation.**  The hypotheses of
`landing_full_baseline`, a cutoff `1 ≤ a ≤ M` and an outside numerator input `p`. -/
theorem landing_wave_numerator_orientation_noδBO (o : OriginalMark L) (hcurE : CurrentEq L) (hc : L.μ.case = .b)
    {t s : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase s ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (β τ : ℕ) (hβ : β < r) (hQβ : Q + β = (L.M + τ) * r + t) (hsβ : t ≠ β)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hjx1 : ∀ j, 1 ≤ jx j) (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky)
    (hkyM : ∀ k, ky k + 1 ≤ L.M) (hjxV : ∀ x ∈ betaX (antitranspose L.V), ∃ j, (jx j : ℤ) = x)
    (hkyV : ∀ y ∈ betaY (antitranspose L.V), ∃ k, (ky k : ℤ) = y) (hjxV' : ∀ x ∈ betaX (antitranspose L.V'), ∃ j, (jx j : ℤ) = x)
    (hkyV' : ∀ y ∈ betaY (antitranspose L.V'), ∃ k, (ky k : ℤ) = y) :
    ∑ j, ∑ k, evalOne (landingEv L t) (absAdj (oppP_caseB L) (jx j) (ky k) -
        absAdj (oppP_caseB' L) (jx j) (ky k)) *
      ((if a ≤ ky k then
          coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFP (landingBaseAlphabet L t s) r t L.δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p.val.toNat) else 0)
        + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
          (if L.M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (L.M + τ) ≤ jx j then
            (if L.M - a ≤ jx j - (ℓ + ky k - (L.M + τ)) then
              partialField (landingPC L p) (PowerSeries.coeff
                (jx j - (ℓ + ky k - (L.M + τ)) - (L.M - a))
                (rowRecordAt (landingBaseAlphabet L t s) r t (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  classical
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hph' := hph
  have hW := hW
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
    ordinaryB_flags_of_lists L.legal hc hph hW hr hv B₀ C₀ hρ hκ
  have hsX : ((t : ℕ) : ℤ) ∉ betaX L.μ.E := caseB_t_not_mem_betaX L.legal hc hph hW
  have hrsX : ((r + t : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact caseB_rt_mem_betaX L.legal hc hph hW
  -- the sources
  obtain ⟨hinj, eR, eC, hER, hEC⟩ := ordinary_source_listingB hc hph hW hr hv B₀ C₀ hBinj hCinj
    hBset hCset hlo hV rfl
  obtain ⟨hinj', eR', eC', hER', hEC'⟩ := ordinary_source_listingB hc hph hW hr hv B₀ C₀ hBinj
    hCinj hBset hCset hlo hV' hM'
  set V := oppP_caseB L with hVdef
  set V' := oppP_caseB' L with hV'def
  have hs : V.schur = V'.schur := by
    have := oppPair_schur L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hAV, cellSchur_of_isConnectedSkew hAV'] at this
  have hsEU : (cellProfile L.E).2.schur = (cellProfile L.U).2.schur := by
    have := cellSchur_compose_eq L.legal hV hV' L.schur_eq
    rwa [cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV),
      cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV')] at this
  have hT : raisedTrace (cellProfile L.E).2 Q = raisedTrace (cellProfile L.U).2 Q := by
    have := hcurE
    unfold CurrentEq diagramRaisedTrace at this
    rwa [← hQ] at this
  -- the whole chart
  set Pn : (F)[X] := landingNeutralP L with hPn
  set P : (F)[X] := landingBaseP L t with hPdef
  set G : (F)[X] := landingBaseG L t s with hGdef
  set Ginv := landingBaseGinv (L := L) t s with hGinvdef
  set rs : (F)[X] := returnedShift L.M r t (landingR L) with hrsdef
  have hrtoNat : L.μ.period.toNat = r := by omega
  have hPeq : P = Pn + rs := by
    have := landingBaseP_eq_neutral L t hmix
    rwa [hrtoNat] at this
  have hGi : Ginv * (G : F⟦X⟧) = 1 := landingBaseGinv_mul (L := L) t s
  set H : F⟦X⟧ := (P : F⟦X⟧) * Ginv with hHdef
  have hGP : (G : F⟦X⟧) * H = (P : F⟦X⟧) := by
    rw [hHdef, mul_left_comm, mul_comm (G : F⟦X⟧), hGi, mul_one]
  have hPeq' : (P : F⟦X⟧) = (Pn : F⟦X⟧) + (rs : F⟦X⟧) := by rw [hPeq, Polynomial.coe_add]
  have hPc : ∀ n, PowerSeries.coeff n (P : F⟦X⟧) =
      (landingNeutralP L).coeff n + (returnedShift L.M r t (landingR L)).coeff n := fun n => by
    rw [hPeq', map_add, Polynomial.coeff_coe, Polynomial.coeff_coe]
  -- the fixed units
  obtain ⟨hDu₀, hD₀⟩ := ordinaryB_fixed_units hc hph hW t L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  set Hn : F⟦X⟧ := (Pn : F⟦X⟧) * Ginv with hHndef
  have hHH : ∀ n, n < r → PowerSeries.coeff n H = PowerSeries.coeff n Hn := fun n hn => by
    have : H = Hn + (rs : F⟦X⟧) * Ginv := by rw [hHdef, hHndef, hPeq', add_mul]
    rw [this, map_add, coeff_mul_lt_of_coeff_lt (rs : F⟦X⟧) Ginv (N := t + r) (n := n)
      (fun i hi => by rw [hrsdef]; exact coeff_returnedShift_lt L.M r t _ hi) (by omega), add_zero]
  have hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := fixedBlock_isUnit_congr H Hn r B₀ C₀ hB hHH hDu₀
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    rw [actualFixed_det_congr H Hn L.M r v B₀ C₀ hB hHH]; exact hD₀
  -- the neutral facts at an arbitrary candidate list
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have hfixP : ∀ (y : ℕ) (q : FixIdx L.M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - y * r) (P : F⟦X⟧) = 0 := by
    intro y q hq
    have hb := hB q.1.2
    have hge : y ≤ q.1.1.val := by
      by_contra hh
      have : (q.1.1.val + 1) * r ≤ y * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; omega
    obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = y + d := ⟨q.1.1.val - y, by omega⟩
    have he : q.1.1.val * r + B₀ q.1.2 - y * r = d * r + B₀ q.1.2 := by
      rw [hd, add_mul]; omega
    rw [hPc, neutral_hnull r v L.M hr hv hvr B₀ hB hBX hBX1 (fun _ : Unit => y) () q hq, he,
      coeff_returnedShift_block L hr0 (by omega) L.M d _ hb (hsB _), add_zero]
  have hletd : ∀ d : ℕ, d ≤ L.M →
      PowerSeries.coeff (d * r + t) (P : F⟦X⟧) =
        evalOne (landingEv L t) (coherentLetter (d : ℤ)) := by
    intro d hdM
    rw [hPc]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [zero_mul, zero_add, coeff_landingNeutralP_low L (by omega) hsX,
        coeff_returnedShift_of_not L.M r t _ fun j hj h => by
          have := (Finset.mem_Icc.mp hj).1
          have : 0 < j * r := Nat.mul_pos (by omega) hr0
          omega]
      simp only [Nat.cast_zero, coherentLetter, lt_self_iff_false, dite_false, dite_true,
        evalOne_C, landingEv_rho, add_zero]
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
        coeff_returnedShift_at L.M r t _ hr0 (Finset.mem_Icc.mpr ⟨hd, hdM⟩), zero_add]
      have hd0 : ¬ ((d : ℤ) < 0) := by omega
      have hd1 : ¬ ((d : ℤ) = 0) := by omega
      simp only [coherentLetter, hd0, hd1, dite_false, map_mul, evalOne_X, evalOne_C, one_mul]
      exact (landingEv_x L t ⟨d, hd⟩).symm
  have hlet : ∀ x y : ℕ, y ≤ x → x ≤ L.M → PowerSeries.coeff ((x - y) * r + t) (P : F⟦X⟧) =
      evalOne (landingEv L t) (coherentLetter ((x : ℤ) - y)) := by
    intro x y hyx hxM
    have := hletd (x - y) (by omega)
    rw [show (((x - y : ℕ)) : ℤ) = (x : ℤ) - y by omega] at this
    exact this
  have hcoarseV : ∀ (D : Diagram), IsConnectedSkew D → ∀ k₀ k,
      shiftCoeff (G : F⟦X⟧) (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + s)
        = if k = k₀ then 1 else 0 := fun D _ k₀ k =>
    neutral_hcoarse t s r v hmix hr hv hvr htvn hrt _ (natZeta_injective _) k₀ k
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' (G : F⟦X⟧) ≠ 0 →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + s)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' h =>
    neutral_hY t s r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 _
      (fun l => hDM ▸ natZeta_lt hD l) k₀ m' (by rwa [Polynomial.coeff_coe] at h)
  have hS : evalOne (landingEv L t) (coherentMatrix V).det ≠ 0 :=
    evalOne_det_ne_zero (landingEv L t) (landingEv_injective L t) V
  have h0 : PowerSeries.coeff 0 H ≠ 0 := by
    intro h
    have hG := congrArg PowerSeries.constantCoeff hGi
    rw [map_mul, map_one] at hG
    have hrs0 : (returnedShift L.M r t (landingR L)).coeff 0 = 0 := by
      have := coeff_returnedShift_lt L.M r t (landingR L) (n := 0) (by omega)
      rwa [Polynomial.coeff_coe] at this
    have hP0 : PowerSeries.constantCoeff (P : F⟦X⟧) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPc,
        coeff_landingNeutralP_low L (s := 0) (by omega)
          (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega),
        hrs0, add_zero]
      exact landingX_ne_zero _
    have h1 : PowerSeries.coeff 0 H =
        PowerSeries.constantCoeff (P : F⟦X⟧) * PowerSeries.constantCoeff Ginv := by
      rw [hHdef, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [h1] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact hP0 h2
    · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one
  -- the wave chart
  have hsr : t < r := by omega
  have hk := outIn_kindInputB o hph hW hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inl p)
  simp only [KindInput, inKind, inPos, Sum.elim_inl, ite_true] at hk
  obtain ⟨hi0, hi2, hwrap⟩ := hk
  set e := (L.M - a) * r + p.val.toNat with he
  set P0 : F⟦X⟧ := (P : F⟦X⟧) with hP0def
  set Pw : (WaveRing F)⟦X⟧ := waveP P0 e e with hPw
  set Gw : (WaveRing F)⟦X⟧ := waveLift (G : F⟦X⟧) with hGw
  set Giw : (WaveRing F)⟦X⟧ := waveLift Ginv with hGiw
  have hinv : Giw * Gw = 1 := by
    rw [hGiw, hGw]; unfold waveLift; rw [← map_mul, hGi, map_one]
  have hGPw : Gw * (Pw * Giw) = Pw := by
    rw [mul_comm Pw, ← mul_assoc, mul_comm Gw, hinv, one_mul]
  have hmap : PowerSeries.map waveEv (Pw * Giw) = H := by
    rw [map_mul, hPw, map_waveEv_waveP, hGiw, map_waveEv_waveLift]
  have hoffU : ∀ (y : ℕ) (q : FixIdx L.M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      q.1.1.val * r + B₀ q.1.2 - y * r ≠ e := fun y q hq =>
    neutral_hoff r v L.M a hr hv hvr B₀ hB hBX hBX1 (fun _ : Unit => y) () p q hq
  have hfixW : ∀ (y : ℕ) (q : FixIdx L.M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - y * r) Pw = 0 := by
    intro y q hq
    rw [hPw, coeff_waveP, hfixP y q hq, if_neg (hoffU y q hq), if_neg (hoffU y q hq), map_zero]
    simp
  have hcoarseW : ∀ (D : Diagram), IsConnectedSkew D → ∀ k₀ k,
      shiftCoeff Gw (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + s)
        = if k = k₀ then 1 else 0 := fun D hD' k₀ k => by
    rw [hGw, shiftCoeff_waveLift, hcoarseV D hD' k₀ k]
    split_ifs <;> simp
  have hYW : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' Gw ≠ 0 →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + s)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD' hDM k₀ m' h =>
    hYV D hD' hDM k₀ m' fun h0' => h (by rw [hGw, coeff_waveLift, h0', map_zero])
  have hletW : ∀ x y : ℕ, y ≤ x → x ≤ L.M → PowerSeries.coeff ((x - y) * r + t) Pw
      = waveC (evalOne (landingEv L t) (coherentLetter ((x : ℤ) - y))) := by
    intro x y hyx hxM
    have hne : (x - y) * r + t ≠ e := fun hh =>
      wave_ne_returned L hr hv hsvn hvr hrsX p (L.M - a) (x - y) hh.symm
    rw [hPw, coeff_waveP, if_neg hne, if_neg hne, hlet x y hyx hxM]
    simp
  have h0W : PowerSeries.coeff 0 (Pw * Giw) ≠ 0 := by
    intro hh
    apply h0
    have := congrArg waveEv hh
    rw [map_zero, ← PowerSeries.coeff_map, hmap] at this
    exact this
  have hDW : IsUnit (actualFixed (Pw * Giw) L.M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ L.M r v B₀ C₀ (by rwa [hmap])
  have hcurW := wave_field_current (Pw * Giw) Gw Pw hGPw h0W (evalOne (landingEv L t)) V V' hs
    (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v t s B₀ C₀ (by omega)
    (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V) (natXi_eq V')
    (natZeta_eq V') (fun i => (natXi_le hAV i).trans hMA.le) (fun i => (natXi_le hAV' i).trans hMA'.le) eR eC hER hEC eR' eC' hER' hEC'
    hinj hinj' (hcoarseW (antitranspose L.V) hAV) (hcoarseW (antitranspose L.V') hAV') (hYW (antitranspose L.V) hAV hMA) (hYW (antitranspose L.V') hAV' hMA')
    (fun k₀ q hq => hfixW _ q hq) (fun k₀ q hq => hfixW _ q hq) hletW hDW hS jx ky hjx hky
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V' i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V' l).symm⟩)
  have hal : landingBaseAlphabet L t s = alphabet H := landingBaseAlphabet_eq L t s
  rw [hal]
  have hvN : L.μ.width < span L.μ.E := by omega
  exact base_wave_orientation P0 (G : F⟦X⟧) Ginv hGi (landingR L) L.M r v t s B₀ C₀ hB hC hsvn hvr
    hlo hBinj hsB jx ky hjxM hjx1 hkyM Q L.δ hQM a p.val.toNat ha haM hi0 hi2 hwrap
    (colVal_injective L.M r v s B₀ C₀ hC (by omega) hCt hCinj ky hky)
    (fun k₀ k => neutral_hcoarse t s r v hmix hr hv hvr htvn hrt ky hky k₀ k)
    (fun k₀ n' hn => neutral_hY t s r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hkyM k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => hfixP _ q hq) (fun k₀ q hq => hoffU _ q hq) β τ
    (fun k₀ q => by
      rw [hPeq']
      exact raised_returned (Pn : F⟦X⟧) (landingR L) L.M r v t B₀ hr0 hB Q β τ (ky k₀) hβ hQβ
        (fun q' hq' => by
          rw [Polynomial.coeff_coe]
          exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr B₀
            (landing_hraise L o r v hr hv B₀ hB hBX) ky hkyM k₀ q' hq') q)
    hDu hD
    (fun j k => evalOne (landingEv L t) (absAdj (oppP_caseB L) (jx j) (ky k) -
        absAdj (oppP_caseB' L) (jx j) (ky k)))
    (partialField (landingPC L p))
    (fun n => by
      rw [hP0def, hPdef, Polynomial.coeff_coe]
      exact landingOutDer_baseP t p n)
    (fun n => by
      rw [hGdef, Polynomial.coeff_coe]
      exact landingOutDer_baseG t s p n)
    hcurW


set_option maxHeartbeats 2000000 in
open Polynomial in
/-- **The denominator cutoff equation for one coarse orientation.**  The hypotheses of
`landing_wave_numerator_orientation` with a denominator input `g`, and the effective current
`hcur` of the denominator wave chart `(P, G + T z^{(M - a) r + g})` over the wave ring. -/
theorem landing_wave_denominator_orientation_noδBO (o : OriginalMark L) (hc : L.μ.case = .b)
    {t s : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase s ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (β τ : ℕ) (hβ : β < r) (hQβ : Q + β = (L.M + τ) * r + t) (hsβ : t ≠ β)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx1 : ∀ j, 1 ≤ jx j)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky) (hkyM : ∀ k, ky k + 1 ≤ L.M)
    (hcur : ∀ Ginv : PowerSeries (WaveRing F),
      Ginv * waveG ((landingBaseG L t s : F[X]) : F⟦X⟧) ((L.M - a) * r + g.val.toNat) = 1 →
      ∑ j, ∑ k, waveC (evalOne (landingEv L t) (absAdj (oppP_caseB L) (jx j) (ky k) -
          absAdj (oppP_caseB' L) (jx j) (ky k))) *
        actualCompress (waveLift ((landingBaseP L t : F[X]) : F⟦X⟧) * Ginv) L.M r v t s B₀ C₀
          jx ky Q j k = 0) :
    ∑ j, ∑ k, evalOne (landingEv L t) (absAdj (oppP_caseB L) (jx j) (ky k) -
        absAdj (oppP_caseB' L) (jx j) (ky k)) *
      ((if a ≤ ky k then
          coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (landingBaseAlphabet L t s) r t L.δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) g.val.toNat) else 0)
        + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
          (if L.M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (L.M + τ) ≤ jx j then
            (if L.M - a ≤ jx j - (ℓ + ky k - (L.M + τ)) then
              partialField (landingGC L g) (PowerSeries.coeff
                (jx j - (ℓ + ky k - (L.M + τ)) - (L.M - a))
                (rowRecordAt (landingBaseAlphabet L t s) r t (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  classical
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hph' := hph
  have hW := hW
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
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinaryB_flags_of_lists L.legal hc hph hW hr hv B₀ C₀ hρ hκ
  have hrsX : ((r + t : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact caseB_rt_mem_betaX L.legal hc hph hW
  -- the whole chart
  set Pn : (F)[X] := landingNeutralP L with hPn
  set P : (F)[X] := landingBaseP L t with hPdef
  set G : (F)[X] := landingBaseG L t s with hGdef
  set Ginv := landingBaseGinv (L := L) t s with hGinvdef
  set rs : (F)[X] := returnedShift L.M r t (landingR L) with hrsdef
  have hrtoNat : L.μ.period.toNat = r := by omega
  have hPeq : P = Pn + rs := by
    have := landingBaseP_eq_neutral L t hmix
    rwa [hrtoNat] at this
  have hGi : Ginv * (G : F⟦X⟧) = 1 := landingBaseGinv_mul (L := L) t s
  set H : F⟦X⟧ := (P : F⟦X⟧) * Ginv with hHdef
  have hPeq' : (P : F⟦X⟧) = (Pn : F⟦X⟧) + (rs : F⟦X⟧) := by rw [hPeq, Polynomial.coe_add]
  have hPc : ∀ n, PowerSeries.coeff n (P : F⟦X⟧) =
      (landingNeutralP L).coeff n + (returnedShift L.M r t (landingR L)).coeff n := fun n => by
    rw [hPeq', map_add, Polynomial.coeff_coe, Polynomial.coeff_coe]
  -- the fixed units
  obtain ⟨hDu₀, hD₀⟩ := ordinaryB_fixed_units hc hph hW t L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  set Hn : F⟦X⟧ := (Pn : F⟦X⟧) * Ginv with hHndef
  have hHH : ∀ n, n < r → PowerSeries.coeff n H = PowerSeries.coeff n Hn := fun n hn => by
    have : H = Hn + (rs : F⟦X⟧) * Ginv := by rw [hHdef, hHndef, hPeq', add_mul]
    rw [this, map_add, coeff_mul_lt_of_coeff_lt (rs : F⟦X⟧) Ginv (N := t + r) (n := n)
      (fun i hi => by rw [hrsdef]; exact coeff_returnedShift_lt L.M r t _ hi) (by omega), add_zero]
  have hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := fixedBlock_isUnit_congr H Hn r B₀ C₀ hB hHH hDu₀
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    rw [actualFixed_det_congr H Hn L.M r v B₀ C₀ hB hHH]; exact hD₀
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have hfixP : ∀ (y : ℕ) (q : FixIdx L.M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - y * r) (P : F⟦X⟧) = 0 := by
    intro y q hq
    have hb := hB q.1.2
    have hge : y ≤ q.1.1.val := by
      by_contra hh
      have : (q.1.1.val + 1) * r ≤ y * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; omega
    obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = y + d := ⟨q.1.1.val - y, by omega⟩
    have he : q.1.1.val * r + B₀ q.1.2 - y * r = d * r + B₀ q.1.2 := by
      rw [hd, add_mul]; omega
    rw [hPc, neutral_hnull r v L.M hr hv hvr B₀ hB hBX hBX1 (fun _ : Unit => y) () q hq, he,
      coeff_returnedShift_block L hr0 (by omega) L.M d _ hb (hsB _), add_zero]
  -- the wave input
  have hk := outIn_kindInputB o hph hW hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inr g)
  simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false] at hk
  obtain ⟨hj0, hjv, hjc⟩ := hk
  have hal : landingBaseAlphabet L t s = alphabet H := landingBaseAlphabet_eq L t s
  rw [hal]
  have hP0d : ∀ n, partialField (landingGC L g) (PowerSeries.coeff n (P : F⟦X⟧)) = 0 := fun n => by
    rw [Polynomial.coeff_coe]
    exact der_coeff_landingBaseP t (landingGC L g) (fun k h => by simp [landingGC] at h)
      (fun p h => by simp [landingGC, landingPC] at h) (fun m h => by simp [landingGC] at h) n
  have hG0d : ∀ n, partialField (landingGC L g) (PowerSeries.coeff n (G : F⟦X⟧))
      = if n = g.val.toNat then 1 else 0 := fun n => by
    rw [Polynomial.coeff_coe, hGdef]
    have := inDer_baseG t s hmix (.inr g) n
    simpa [inPos, inKind, inCoord] using this
  obtain ⟨Giw, hGiw⟩ := exists_waveG_inv (G : F⟦X⟧) Ginv hGi ((L.M - a) * r + g.val.toNat)
  have hcurW := hcur Giw hGiw
  exact base_wave_den_orientation (P : F⟦X⟧) (G : F⟦X⟧) Ginv hGi (landingR L) L.M r v t s B₀ C₀
    hB hC hsvn hvr (by omega) hCt hlo hBinj jx ky hjxM hkyM Q L.δ hQM a g.val.toNat haM hj0 hjv
    hjc (colVal_injective L.M r v s B₀ C₀ hC (by omega) hCt hCinj ky hky)
    (fun k₀ k => neutral_hcoarse t s r v hmix hr hv hvr htvn hrt ky hky k₀ k)
    (fun k₀ n' hn => neutral_hY t s r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hkyM k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => hfixP _ q hq) β τ
    (fun k₀ q => by
      rw [hPeq']
      exact raised_returned (Pn : F⟦X⟧) (landingR L) L.M r v t B₀ hr0 hB Q β τ (ky k₀) hβ hQβ
        (fun q' hq' => by
          rw [Polynomial.coeff_coe]
          exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr B₀
            (landing_hraise L o r v hr hv B₀ hB hBX) ky hkyM k₀ q' hq') q)
    hDu hD
    (fun j k => evalOne (landingEv L t) (absAdj (oppP_caseB L) (jx j) (ky k) -
        absAdj (oppP_caseB' L) (jx j) (ky k)))
    (partialField (landingGC L g)) hP0d hG0d Giw hGiw hcurW

end Whole

end SkewRibbonRecognition.Comparison
