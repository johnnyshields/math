-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBDenCurrentO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBDenCurrentO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBDenCurrentO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBWaveRangeO
import SkewRibbonRecognition.Comparison.ClippedWaveLanding

/-!
# The denominator wave current of the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current` for the opposite field
over the coarse pair `(V†, V'†)`.  Source: `landing_den_wave_current` and `denWaveCurrent_of_empty`
(`Comparison/ClippedWaveLanding.lean`), with the case-(a) phase pair `(s, t)` read as `(t, s)`,
`ordinary_source_listing` replaced by `ordinary_source_listingB` and the coarse profiles by
`oppP_caseB L`, `oppP_caseB' L`.  The phase `v - t` is not used.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

section Whole

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 2000000 in
open Polynomial in
/-- **The effective current of the denominator wave chart.** -/
theorem landing_den_wave_currentBO (o : OriginalMark L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .b)
    {t s : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase s ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky)
    (hkyM : ∀ k, ky k + 1 ≤ L.M) (hjxV : ∀ x ∈ betaX (antitranspose L.V), ∃ j, (jx j : ℤ) = x)
    (hkyV : ∀ y ∈ betaY (antitranspose L.V), ∃ k, (ky k : ℤ) = y) (hjxV' : ∀ x ∈ betaX (antitranspose L.V'), ∃ j, (jx j : ℤ) = x)
    (hkyV' : ∀ y ∈ betaY (antitranspose L.V'), ∃ k, (ky k : ℤ) = y)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveG ((landingBaseG L t s : F[X]) : F⟦X⟧) ((L.M - a) * r + g.val.toNat) = 1) :
    ∑ j, ∑ k, waveC (evalOne (landingEv L t) (absAdj (oppP_caseB L) (jx j) (ky k) -
        absAdj (oppP_caseB' L) (jx j) (ky k))) *
      actualCompress (waveLift ((landingBaseP L t : F[X]) : F⟦X⟧) * Ginv) L.M r v t s B₀ C₀
        jx ky Q j k = 0 := by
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
  set Ginv₀ := landingBaseGinv (L := L) t s with hGinvdef
  set rs : (F)[X] := returnedShift L.M r t (landingR L) with hrsdef
  have hrtoNat : L.μ.period.toNat = r := by omega
  have hPeq : P = Pn + rs := by
    have := landingBaseP_eq_neutral L t hmix
    rwa [hrtoNat] at this
  have hGi : Ginv₀ * (G : F⟦X⟧) = 1 := landingBaseGinv_mul (L := L) t s
  set H : F⟦X⟧ := (P : F⟦X⟧) * Ginv₀ with hHdef
  have hGP : (G : F⟦X⟧) * H = (P : F⟦X⟧) := by
    rw [hHdef, mul_left_comm, mul_comm (G : F⟦X⟧), hGi, mul_one]
  have hPeq' : (P : F⟦X⟧) = (Pn : F⟦X⟧) + (rs : F⟦X⟧) := by rw [hPeq, Polynomial.coe_add]
  have hPc : ∀ n, PowerSeries.coeff n (P : F⟦X⟧) =
      (landingNeutralP L).coeff n + (returnedShift L.M r t (landingR L)).coeff n := fun n => by
    rw [hPeq', map_add, Polynomial.coeff_coe, Polynomial.coeff_coe]
  -- the fixed units
  obtain ⟨hDu₀, hD₀⟩ := ordinaryB_fixed_units hc hph hW t L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  set Hn : F⟦X⟧ := (Pn : F⟦X⟧) * Ginv₀ with hHndef
  have hHH : ∀ n, n < r → PowerSeries.coeff n H = PowerSeries.coeff n Hn := fun n hn => by
    have : H = Hn + (rs : F⟦X⟧) * Ginv₀ := by rw [hHdef, hHndef, hPeq', add_mul]
    rw [this, map_add, coeff_mul_lt_of_coeff_lt (rs : F⟦X⟧) Ginv₀ (N := t + r) (n := n)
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
        PowerSeries.constantCoeff (P : F⟦X⟧) * PowerSeries.constantCoeff Ginv₀ := by
      rw [hHdef, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [h1] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact hP0 h2
    · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one
  -- the wave input
  have hk := outIn_kindInputB o hph hW hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inr g)
  simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false] at hk
  obtain ⟨hj0, hjv, hjc⟩ := hk
  set e := (L.M - a) * r + g.val.toNat with he
  have hmapG := map_waveEv_inv (G : F⟦X⟧) Ginv₀ hGi e Ginv hGinv
  set Hw : (WaveRing F)⟦X⟧ := waveLift (P : F⟦X⟧) * Ginv with hHw
  have hmap : PowerSeries.map waveEv Hw = H := by
    rw [hHw, map_mul, map_waveEv_waveLift, hmapG]
  have hDw : IsUnit (actualFixed Hw L.M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ L.M r v B₀ C₀ (by rwa [hmap])
  have hGw : waveG (G : F⟦X⟧) e * Hw = waveLift (P : F⟦X⟧) := by
    rw [hHw, mul_left_comm, mul_comm (waveG (G : F⟦X⟧) e), hGinv, mul_one]
  have h0w : PowerSeries.coeff 0 Hw ≠ 0 := by
    intro h
    apply h0
    have := congrArg (PowerSeries.coeff 0) hmap
    rwa [PowerSeries.coeff_map, h, map_zero, eq_comm] at this
  have hRc : ∀ (D : Diagram), IsConnectedSkew D → span D = L.M →
      ∀ i, natXi (cellProfile D).2 i * r + t ≤ L.M * r + v := fun D hD hDM i => by
    have h1 := natXi_le hD i
    rw [hDM] at h1
    have := Nat.mul_le_mul_right r h1
    omega
  have hYw : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' (waveG (G : F⟦X⟧) e) ≠ 0 →
      natZeta (cellProfile D).2 k₀ * r + m' ≤ L.M * r + v →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + s)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' hn hle => by
    by_cases hme : m' = e
    · subst hme
      obtain ⟨q, hq⟩ := den_wave_column L.M r v a g.val.toNat B₀ C₀ hlo haM hjv hjc
        (natZeta (cellProfile D).2 k₀) (hDM ▸ natZeta_lt hD k₀) hle
      exact ⟨.inr q, hq⟩
    · rw [coeff_waveG, ite_eq_right_iff.mpr (fun h => absurd h hme), add_zero] at hn
      exact hYV D hD hDM k₀ m' (fun h' => hn (by rw [h', map_zero]))
  have hfixw : ∀ (q : FixIdx L.M v B₀) (y : ℕ), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - y * r) (waveLift (P : F⟦X⟧)) = 0 :=
    fun q y hq => by rw [coeff_waveLift, hfixP y q hq, map_zero]
  have hletw : ∀ x y : ℕ, y ≤ x → x ≤ L.M →
      PowerSeries.coeff ((x - y) * r + t) (waveLift (P : F⟦X⟧))
        = waveC (evalOne (landingEv L t) (coherentLetter ((x : ℤ) - y))) := fun x y hyx hxM => by
    rw [coeff_waveLift, hlet x y hyx hxM]
  have hcoarseW : ∀ (D : Diagram), IsConnectedSkew D → ∀ k₀ k,
      shiftCoeff (waveG (G : F⟦X⟧) e) (natZeta (cellProfile D).2 k₀ * r)
        (natZeta (cellProfile D).2 k * r + s) = if k = k₀ then 1 else 0 := fun D hD k₀ k =>
    waveG_shiftCoeff_coarse (G : F⟦X⟧) L.M r v s a C₀ hC (by omega) hCt g.val.toNat hjc _
      (hcoarseV D hD) k₀ k
  have hW := wave_field_current_clip Hw (waveG (G : F⟦X⟧) e) (waveLift (P : F⟦X⟧)) hGw h0w
    (evalOne (landingEv L t)) V V' hs
    (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v t s B₀ C₀ (by omega)
    (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V) (natXi_eq V')
    (natZeta_eq V') (fun i => (natXi_le hAV i).trans hMA.le) (fun i => (natXi_le hAV' i).trans hMA'.le) eR eC hER hEC eR' eC' hER' hEC'
    hinj hinj' (hcoarseW (antitranspose L.V) hAV) (hcoarseW (antitranspose L.V') hAV') (L.M * r + v) (hRc (antitranspose L.V) hAV hMA)
    (hRc (antitranspose L.V') hAV' hMA') (fun p => fix_row_le L.M r v B₀ hB p) (hYw (antitranspose L.V) hAV hMA) (hYw (antitranspose L.V') hAV' hMA')
    (fun _ q hq => hfixw q _ hq) (fun _ q hq => hfixw q _ hq) hletw hDw hS jx ky hjx hky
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
  exact hW

end Whole

section Range

/-- **`DenWaveCurrent`, derived.**  The effective current of the denominator wave chart at the full
ranges `1 ≤ j ≤ M`, `0 ≤ k < M`, for every cutoff `a ≤ M` and every outside denominator column.
The sign of `δ` is not used, so this covers the empty finer. -/
theorem denWaveCurrent_of_emptyBO (L : LandingData) {t s r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M) :
    DenWaveCurrentO L t s r v B₀ C₀ Q g a := by
  intro Ginv hGinv
  have hb := profile_flag_bounds (cellProfile (antitranspose L.V)).2 L.M (oppPair_data L).2.2.1
  have hb' := profile_flag_bounds (cellProfile (antitranspose L.V')).2 L.M (oppPair_data L).2.2.2.1
  exact landing_den_wave_currentBO (L := L) H.o H.hcurE H.hc H.hph H.hW H.hr H.hv B₀ C₀ H.hBinj H.hCinj
    H.hρ H.hκ H.hBset H.hCset H.hlo Q H.hQ g a haM
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega)
    (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb.1 i
      exact ⟨⟨((cellProfile (antitranspose L.V)).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb.2 i
      exact ⟨⟨((cellProfile (antitranspose L.V)).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb'.1 i
      exact ⟨⟨((cellProfile (antitranspose L.V')).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb'.2 i
      exact ⟨⟨((cellProfile (antitranspose L.V')).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    Ginv hGinv

end Range

end SkewRibbonRecognition.Comparison
