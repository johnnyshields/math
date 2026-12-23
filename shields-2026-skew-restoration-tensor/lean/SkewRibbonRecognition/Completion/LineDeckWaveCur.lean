-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckWaveCur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckWaveCur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckWaveCur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckGradeClip
import SkewRibbonRecognition.Cofaces.LandingCurrent
import SkewRibbonRecognition.Comparison.ClippedWaveLanding
import SkewRibbonRecognition.Comparison.KindWaves
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock

/-!
# The graded keyed current on the wave chart of two waves of arbitrary kinds

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current`, `ph:gradient`:
the effective current on the chart with two formal waves, each a numerator wave or a denominator
wave, at the first grade of the keyed difference.

* `coeff_wavePK`, `coeff_waveGK`, `shiftCoeff_waveGK`: the coefficients of the two-wave chart.
* `epsPK`, `epsGK`, `epsHK`: the scaled chart over the grading variable and `epsK_mul`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

section Coeff

variable {F : Type*} [CommRing F] [Algebra ℚ F]

theorem coeff_wavePK (P₀ : F⟦X⟧) (κ κ' : Bool) (e e' n : ℕ) :
    coeff n (wavePK P₀ κ κ' e e') = waveC (coeff n P₀)
      + (if κ = true ∧ n = e then MvPowerSeries.X 0 else 0)
      + (if κ' = true ∧ n = e' then MvPowerSeries.X 1 else 0) := by
  unfold wavePK
  rw [map_add, map_add, coeff_waveLift, coeff_waveMono, coeff_waveMono]
  cases κ <;> cases κ' <;> by_cases h1 : n = e <;> by_cases h2 : n = e' <;> simp [h1, h2]

theorem coeff_waveGK (G₀ : F⟦X⟧) (κ κ' : Bool) (e e' n : ℕ) :
    coeff n (waveGK G₀ κ κ' e e') = waveC (coeff n G₀)
      + (if κ = false ∧ n = e then MvPowerSeries.X 0 else 0)
      + (if κ' = false ∧ n = e' then MvPowerSeries.X 1 else 0) := by
  unfold waveGK
  rw [map_add, map_add, coeff_waveLift, coeff_waveMono, coeff_waveMono]
  cases κ <;> cases κ' <;> by_cases h1 : n = e <;> by_cases h2 : n = e' <;> simp [h1, h2]

theorem shiftCoeff_waveGK (G₀ : F⟦X⟧) (κ κ' : Bool) (e e' c y : ℕ)
    (h1 : κ = false → c ≤ y → y - c ≠ e) (h2 : κ' = false → c ≤ y → y - c ≠ e') :
    shiftCoeff (waveGK G₀ κ κ' e e') c y = waveC (shiftCoeff G₀ c y) := by
  unfold shiftCoeff
  by_cases hc : c ≤ y
  · simp only [hc, if_true]
    rw [coeff_waveGK, if_neg (fun h => h1 h.1 hc h.2), if_neg (fun h => h2 h.1 hc h.2),
      add_zero, add_zero]
  · simp [hc]

end Coeff

section Eps

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

/-- The scaled numerator of the two-wave chart of arbitrary kinds. -/
noncomputable def epsPK (M r s : ℕ) (κ κ' : Bool) (e e' : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C
      (wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e') +
    PowerSeries.C PowerSeries.X * PowerSeries.map PowerSeries.C (waveLift (landingRetS M r s))

/-- The denominator of the two-wave chart of arbitrary kinds, constant in the grading variable. -/
noncomputable def epsGK (s₀ t : ℕ) (κ κ' : Bool) (e e' : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C
    (waveGK ((landingBaseG L s₀ t : Polynomial F) : F⟦X⟧) κ κ' e e')

/-- The scaled two-wave series `H_ε = P_ε / G`. -/
noncomputable def epsHK (M r s s₀ t : ℕ) (κ κ' : Bool) (e e' : ℕ) (Ginv : (WaveRing F)⟦X⟧) :
    ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C
      (wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e' * Ginv) +
    PowerSeries.C PowerSeries.X *
      PowerSeries.map PowerSeries.C (waveLift (landingRetS M r s) * Ginv)

theorem epsK_mul (M r s s₀ t : ℕ) (κ κ' : Bool) (e e' : ℕ) (Ginv : (WaveRing F)⟦X⟧)
    (hGinv : Ginv * waveGK ((landingBaseG L s₀ t : Polynomial F) : F⟦X⟧) κ κ' e e' = 1) :
    epsGK (L := L) s₀ t κ κ' e e' * epsHK M r s s₀ t κ κ' e e' Ginv = epsPK M r s κ κ' e e' := by
  unfold epsGK epsHK epsPK
  set φ := PowerSeries.map (PowerSeries.C (R := WaveRing F))
  have h1 : φ (waveGK ((landingBaseG L s₀ t : Polynomial F) : F⟦X⟧) κ κ' e e') * φ Ginv = 1 := by
    rw [← map_mul, mul_comm, hGinv, map_one]
  rw [map_mul, map_mul]
  linear_combination (φ (wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e') +
    PowerSeries.C PowerSeries.X * φ (waveLift (landingRetS M r s))) * h1

theorem map_constantCoeff_epsHK (M r s s₀ t : ℕ) (κ κ' : Bool) (e e' : ℕ)
    (Ginv : (WaveRing F)⟦X⟧) :
    PowerSeries.map PowerSeries.constantCoeff (epsHK (L := L) M r s s₀ t κ κ' e e' Ginv)
      = wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e' * Ginv := by
  have hid : ∀ f : (WaveRing F)⟦X⟧,
      PowerSeries.map PowerSeries.constantCoeff (PowerSeries.map PowerSeries.C f) = f := by
    intro f
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp
  unfold epsHK
  rw [map_add, hid, map_mul, hid]
  simp

theorem coeff_epsPK (M r s : ℕ) (κ κ' : Bool) (e e' n : ℕ) :
    coeff n (epsPK (L := L) M r s κ κ' e e') =
      PowerSeries.C (waveC ((landingNeutralP L).coeff n)
        + (if κ = true ∧ n = e then MvPowerSeries.X 0 else 0)
        + (if κ' = true ∧ n = e' then MvPowerSeries.X 1 else 0)) +
      PowerSeries.X * PowerSeries.C (waveC ((returnedShift M r s (landingR L)).coeff n)) := by
  unfold epsPK landingRetS
  rw [map_add, PowerSeries.coeff_map, coeff_wavePK, Polynomial.coeff_coe, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, coeff_waveLift, Polynomial.coeff_coe]

end Eps

section Ok

variable {L : LandingData}

/-- **The support conditions of one formal wave of kind `κ` at the position `e`.**  A numerator
wave never meets a fixed row of a shifted record nor a returned position `d r + s`; a denominator
wave never meets a coarse column of a shifted record, and below its cutoff its column is an
actual source column. -/
def WaveOK {k' : ℕ} (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (κ : Bool) (e : ℕ) : Prop :=
  (κ = true → (∀ (y : ℕ) (q : FixIdx M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      q.1.1.val * r + B₀ q.1.2 - y * r ≠ e) ∧ ∀ d : ℕ, e ≠ d * r + s) ∧
  (κ = false → (∀ y y' : ℕ, y * r ≤ y' * r + t → y' * r + t - y * r ≠ e) ∧
    ∀ y : ℕ, y + 1 ≤ M → y * r + e ≤ M * r + v →
      ∃ q : FixIdx M v B₀, q.1.1.val * r + C₀ q.1.2 = y * r + e)

/-- A denominator wave never meets a coarse column of a shifted record. -/
theorem den_off_coarse {k' : ℕ} (M r v t a g : ℕ) (C₀ : Fin k' → ℕ)
    (hC : ∀ c, C₀ c < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t)
    (hjc : ∃ c, g = C₀ c ∨ (g = r + C₀ c ∧ C₀ c ≤ v)) (y y' : ℕ) (h1 : y * r ≤ y' * r + t) :
    y' * r + t - y * r ≠ (M - a) * r + g := by
  obtain ⟨c₀, hc₀⟩ := hjc
  intro hx
  have hkk : y ≤ y' := by
    by_contra hc
    have := Nat.mul_le_mul_right r (show y' + 1 ≤ y by omega)
    rw [add_mul, one_mul] at this
    omega
  have hmul : y * r ≤ y' * r := Nat.mul_le_mul_right r hkk
  have hmod : (y' * r + t - y * r) % r = t := by
    have : y' * r + t - y * r = (y' - y) * r + t := by
      rw [Nat.sub_mul]; omega
    rw [this, Nat.mul_add_mod_of_lt ht]
  have hmod' : ((M - a) * r + g) % r = C₀ c₀ := by
    rcases hc₀ with hc | ⟨hc, _⟩
    · rw [hc, Nat.mul_add_mod_of_lt (hC c₀)]
    · rw [hc, ← add_assoc, show (M - a) * r + r = (M - a + 1) * r by ring,
        Nat.mul_add_mod_of_lt (hC c₀)]
  rw [hx, hmod'] at hmod
  exact hCt c₀ hmod

/-- **Every outside input carries its support conditions.** -/
theorem waveOK_of_input (o : OriginalMark L) {s t : ℕ} (hph : L.μ.HasPhases s t)
    (hc : L.μ.case = .a) {r v : ℕ} (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (a : ℕ) (haM : a ≤ L.M) (i : OutIn L) :
    WaveOK L.M r v s t B₀ C₀ (inKind L i) ((L.M - a) * r + inPos L i) := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hs1, hsv, ht0, htv⟩ := hasPhases_bounds hph
  have hr1 := (period_span L.legal).1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hvr : v < r := by omega
  have hsvn : s ≤ v := by omega
  have hr0 : 0 < r := by omega
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinary_flags_of_lists L.legal hph hc hr hv B₀ C₀ hρ hκ
  have hrsX : ((r + s : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact ordinary_rs_mem_betaX L.legal hph hc
  rcases i with p | g
  · refine ⟨fun _ => ⟨fun y q hq => ?_, fun d => ?_⟩, fun h => by simp [inKind] at h⟩
    · exact neutral_hoff (m := ℕ) r v L.M a hr hv hvr B₀ hB hBX hBX1 id y p q hq
    · exact wave_ne_returned L hr hv hsvn hvr hrsX p (L.M - a) d
  · have hk := outIn_kindInput o hph hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inr g)
    simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false] at hk
    obtain ⟨hj0, hjv, hjc⟩ := hk
    refine ⟨fun h => by simp [inKind] at h, fun _ => ⟨fun y y' h1 => ?_, fun y hy hle => ?_⟩⟩
    · exact den_off_coarse L.M r v t a g.val.toNat C₀ hC (by omega) hCt hjc y y' h1
    · exact den_wave_column L.M r v a g.val.toNat B₀ C₀ hlo haM hjv hjc y hy hle

end Ok

section Main

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 4000000 in
open Polynomial in
/-- **The graded keyed current on the two-wave chart of arbitrary kinds**, from the support
conditions of the two waves.  At the first grade `μ` of the keyed difference, for every inverse
of the two-wave denominator,
`∑_{j,k} ev(ΔA^{[μ]})(j+1, k) (W K_Q U)_{jk} = 0`. -/
theorem landing_keyed_current_ok {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ}
    {Q β τ : ℕ} (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (κ κ' : Bool) (e e' : ℕ)
    (hok : WaveOK L.M r v s t B₀ C₀ κ e) (hok' : WaveOK L.M r v s t B₀ C₀ κ' e')
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : F[X]) : F⟦X⟧) κ κ' e e' = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (landingEv L s (gradeDiff μ (cellProfile L.V).2
        (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      actualCompress (wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' * Ginv)
        L.M r v s t B₀ C₀ (fun j => j.val + 1) (fun k => k.val) Q j k = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  classical
  have hc := Hb.hc
  have hph := Hb.hph
  have hr := Hb.hr
  have hv := Hb.hv
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hs1, hsv, ht0, htv⟩ := hasPhases_bounds hph
  have hr1 := (period_span L.legal).1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hN := span_landing (L := L)
  have hvr : v < r := by omega
  have hsvn : s ≤ v := by omega
  have htvn : t ≤ v := by omega
  have hr0 : 0 < r := by omega
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrspan : (r : ℤ) ≤ span L.μ.E := by omega
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinary_flags_of_lists L.legal hph hc hr hv B₀ C₀ Hb.hρ Hb.hκ
  have hsX : ((s : ℕ) : ℤ) ∉ betaX L.μ.E := ordinary_s_not_mem_betaX L.legal hph hc
  have hrsX : ((r + s : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact ordinary_rs_mem_betaX L.legal hph hc
  obtain ⟨hinj, eR, eC, hER, hEC⟩ := ordinary_source_listing hc hph hr hv B₀ C₀ Hb.hBinj Hb.hCinj
    Hb.hBset Hb.hCset Hb.hlo hV rfl
  obtain ⟨hinj', eR', eC', hER', hEC'⟩ := ordinary_source_listing hc hph hr hv B₀ C₀ Hb.hBinj
    Hb.hCinj Hb.hBset Hb.hCset Hb.hlo hV' hM'
  set V := (cellProfile L.V).2
  set V' := (cellProfile L.V').2
  have hs : V.schur = V'.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  have hsEU : (cellProfile L.E).2.schur = (cellProfile L.U).2.schur := by
    have := cellSchur_compose_eq L.legal hV hV' L.schur_eq
    rwa [cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV),
      cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV')] at this
  have hT : raisedTrace (cellProfile L.E).2 Q = raisedTrace (cellProfile L.U).2 Q := by
    have := Hb.hcurE
    unfold CurrentEq diagramRaisedTrace at this
    rwa [← Hb.hQ] at this
  -- the point
  set H := epsHK (L := L) L.M r s s t κ κ' e e' Ginv with hHdef
  set G := epsGK (L := L) s t κ κ' e e' with hGdef
  set P := epsPK (L := L) L.M r s κ κ' e e' with hPdef
  set ev := landingEv L s
  have hev := landingEv_injective L s
  have hmul : G * H = P := epsK_mul L.M r s s t κ κ' e e' Ginv hGinv
  have hmapC := map_constantCoeff_epsHK (L := L) L.M r s s t κ κ' e e' Ginv
  obtain ⟨hDu₀, hD₀⟩ := ordinary_fixed_units hc hph s L.M r v hr hv B₀ C₀ Hb.hBinj Hb.hCinj
    Hb.hρ Hb.hκ Hb.hlo
  set φ : (WaveRing F)⟦X⟧ →+* F := waveEv.comp PowerSeries.constantCoeff with hφdef
  have hmapGK := map_waveEv_GKinv ((landingBaseG L s t : F[X]) : F⟦X⟧)
    (landingBaseGinv (L := L) s t) (landingBaseGinv_mul (L := L) s t) κ κ' e e' Ginv hGinv
  have hφH : PowerSeries.map φ H = ((landingNeutralP L : F[X]) : F⟦X⟧) *
      landingBaseGinv (L := L) s t := by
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
    have hG := congrArg PowerSeries.constantCoeff (landingBaseGinv_mul (L := L) s t)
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
      shiftCoeff G (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + t)
        = if k = k₀ then 1 else 0 := fun D hD k₀ k => by
    simp only [G, epsGK]
    rw [shiftCoeff_map, shiftCoeff_waveGK _ κ κ' e e' _ _
      (fun hκ hle => (hok.2 hκ).1 _ _ hle) (fun hκ hle => (hok'.2 hκ).1 _ _ hle),
      neutral_hcoarse s t r v hmix hr hv hvr htvn hrt _ (natZeta_injective _) k₀ k]
    split_ifs <;> simp
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' G ≠ 0 → natZeta (cellProfile D).2 k₀ * r + m' ≤ L.M * r + v →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + t)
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
    · refine neutral_hY s t r v L.M hmix hr hv hvr B₀ C₀ Hb.hlo hCY hCY1 _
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
      PowerSeries.coeff ((x - y) * r + s) P = gradedEval ev (coherentLetter ((x : ℤ) - y)) := by
    intro x y hyx hxM
    obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    rw [show y + d - y = d by omega, show ((y + d : ℕ) : ℤ) - y = d by push_cast; ring,
      hPdef, coeff_epsPK,
      if_neg (fun h => (hok.1 h.1).2 d h.2.symm), if_neg (fun h => (hok'.1 h.1).2 d h.2.symm)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [zero_mul, zero_add, coeff_landingNeutralP_low L (by omega) hsX,
        coeff_returnedShift_of_not L.M r s _ fun j hj h => by
          have := (Finset.mem_Icc.mp hj).1
          have : 0 < j * r := Nat.mul_pos (by omega) hr0
          omega]
      simp only [Nat.cast_zero, coherentLetter, lt_self_iff_false, dite_false, dite_true,
        gradedEval_C, ev, landingEv_rho, map_zero, add_zero, mul_zero]
    · have hP0 : (landingNeutralP L).coeff (d * r + s) = 0 := by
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
      rw [hP0, show d * r + s = s + d * r by ring,
        coeff_returnedShift_at L.M r s _ hr0 (Finset.mem_Icc.mpr ⟨hd, by omega⟩)]
      have hd0 : ¬ ((d : ℤ) < 0) := by omega
      have hd1 : ¬ ((d : ℤ) = 0) := by omega
      simp only [coherentLetter, hd0, hd1, dite_false, map_mul, gradedEval_X, gradedEval_C, ev,
        map_zero, zero_add, add_zero]
      congr 3
      exact (landingEv_x L s ⟨d, hd⟩).symm
  have hRc : ∀ (D : Diagram), IsConnectedSkew D → span D = L.M →
      ∀ i, natXi (cellProfile D).2 i * r + s ≤ L.M * r + v := fun D hD hDM i => by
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
    V V' hs (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v s t B₀ C₀ (by omega)
    (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V) (natXi_eq V')
    (natZeta_eq V') (natXi_le hV) (fun i => hM' ▸ natXi_le hV' i) eR eC hER hEC eR' eC' hER' hEC'
    hinj hinj' (hcoarseV L.V hV) (hcoarseV L.V' hV') (L.M * r + v) (hRc L.V hV rfl)
    (hRc L.V' hV' hM') (fun p => fix_row_le L.M r v B₀ hB p) (hYV L.V hV rfl) (hYV L.V' hV' hM')
    (hfixV L.V) (hfixV L.V') hlet hD (gradedEval_det_ne_zero ev hev V)
    (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
    (fun i => by
      obtain ⟨j, hj⟩ := hrow L.V hV rfl _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hcol L.V hV rfl _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hrow L.V' hV' hM' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V' i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hcol L.V' hV' hM' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V' l).symm⟩)
    μ (fun g hg j k => hlow g hg _ _)

end Main

section Derived

variable {L : LandingData}

theorem landingQ_eq_of_hyp {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) : Q = landingQ L := by
  have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have h1 : L.Q = (span L.E : ℤ) - L.w := rfl
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    rw [Hb.hQ, h1, hN', ← hMM, hδ, Hb.hr]; ring
  have hrz : (r : ℤ) = ((L.μ.period.toNat : ℕ) : ℤ) := by
    rw [Hb.hr]; exact (Int.toNat_of_nonneg (by have := (period_span L.legal).1; omega)).symm
  have h2 := landingQ_cast (L := L)
  have : (Q : ℤ) = (landingQ L : ℤ) := by rw [hQM, h2, ← hrz]
  exact_mod_cast this

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgWC {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

noncomputable local instance fineAlgWC (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

/-- **`LandingWaveCurrents` at the first grade, derived.**  The effective current on every chart
with two formal waves of arbitrary kinds, at the first grade `μ` of the keyed difference. -/
theorem landingWaveCurrents_of_first {s t r v : ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0) :
    LandingWaveCurrents L s t μ := by
  have hr : r = L.μ.period.toNat := by
    have := Hb.hr; omega
  have hv : v = L.μ.width := by
    have := Hb.hv; omega
  have hQ := landingQ_eq_of_hyp Hb
  subst hr; subst hv; subst hQ
  intro a a' ha haM ha' haM' i i' Ginv hGinv
  have := landing_keyed_current_ok Hb (inKind L i) (inKind L i')
    ((L.M - a) * L.μ.period.toNat + inPos L i) ((L.M - a') * L.μ.period.toNat + inPos L i')
    (waveOK_of_input Hb.o Hb.hph Hb.hc Hb.hr Hb.hv _ _ Hb.hρ Hb.hκ Hb.hlo a haM i)
    (waveOK_of_input Hb.o Hb.hph Hb.hc Hb.hr Hb.hv _ _ Hb.hρ Hb.hκ Hb.hlo a' haM' i') μ hlow
    Ginv hGinv
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) this
  exact congrArg (fun x => waveC x * _) (aeval_graft_eval L s _)

end Derived

end SkewRibbonRecognition.Comparison
