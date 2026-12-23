-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedKeyedCurrentOk.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedKeyedCurrentOk.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedKeyedCurrentOk.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedGradeChart
import SkewRibbonRecognition.Comparison.MixedSourceListing

/-!
# The graded keyed current on a two-wave mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (`ph:mixed-whole-gradient`):
at the first grade `μ` of the keyed difference, the effective current on the chart of a mixed
landing with two formal waves of arbitrary kinds, at the native lists.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix SkewGluing Endpoints

section Main

variable {L : LandingData}

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgMKC {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 4000000 in
open Polynomial in
/-- **The graded keyed current on the two-wave chart of arbitrary kinds at a mixed landing.** -/
theorem mixed_landing_keyed_current_ok (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hcurE : CurrentEq L) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (κ κ' : Bool) (e e' : ℕ) (hok : MixedWaveOK L.M r v s t B₀ C₀ κ e)
    (hok' : MixedWaveOK L.M r v s t B₀ C₀ κ' e')
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((baseGPoly L (landingX L) t : F[X]) : F⟦X⟧) κ κ' e e' = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (landingEvMix L s (gradeDiff μ (cellProfile L.V).2
        (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      mixedActualCompress (wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' * Ginv)
        L.M r v t B₀ C₀ σ (fun j => j.val + 1) (fun k => k.val) Q j k = 0 := by
  classical
  have hmixd := isMixed_of_d hc
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  have hr0 : 0 < r := by omega
  have hN := span_landing (L := L)
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  set V := (cellProfile L.V).2
  set V' := (cellProfile L.V').2
  obtain ⟨hinj, e₁, he₁, eR, eC, hER, hEC⟩ := mixed_source_listing hc hph hr hv B₀ C₀ σ hσ hBinj
    hCinj hρ hκ hlo hV rfl
  obtain ⟨hinj', e₁', he₁', eR', eC', hER', hEC'⟩ := mixed_source_listing hc hph hr hv B₀ C₀ σ hσ
    hBinj hCinj hρ hκ hlo hV' hM'
  have hs : V.schur = V'.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  have hsEU : (cellProfile L.E).2.schur = (cellProfile L.U).2.schur := by
    have := cellSchur_compose_eq L.legal hV hV' L.schur_eq
    rwa [cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV),
      cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV')] at this
  have hT : raisedTrace (cellProfile L.E).2 Q = raisedTrace (cellProfile L.U).2 Q := by
    have := hcurE
    unfold CurrentEq diagramRaisedTrace at this
    rwa [← hQ] at this
  -- the point
  obtain ⟨u, hu⟩ := isUnit_mEpsG (L := L) (s := s) (t := t) L.M r hr0 κ κ' e e'
  set G := mEpsG L L.M r s t κ κ' e e' with hGdef
  set P := mEpsP L κ κ' e e' with hPdef
  set H : ((WaveRing F)⟦X⟧)⟦X⟧ := P * ↑u⁻¹ with hHdef
  have hmul : G * H = P := by
    rw [hHdef, ← hu, mul_left_comm, Units.mul_inv, mul_one]
  have hG0 := map_constantCoeff_mEpsG (L := L) L.M r s t κ κ' e e'
  have hP0 := map_constantCoeff_mEpsP (L := L) κ κ' e e'
  have hmapC : PowerSeries.map PowerSeries.constantCoeff H =
      wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' * Ginv := by
    have h1 := congrArg (PowerSeries.map PowerSeries.constantCoeff) hmul
    rw [map_mul, hG0, hP0] at h1
    calc PowerSeries.map PowerSeries.constantCoeff H
        = (Ginv * waveGK ((baseGPoly L (landingX L) t : F[X]) : F⟦X⟧) κ κ' e e') *
          PowerSeries.map PowerSeries.constantCoeff H := by rw [hGinv, one_mul]
      _ = Ginv * wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' := by
          rw [mul_assoc, h1]
      _ = _ := mul_comm _ _
  obtain ⟨hDu₀, hD₀⟩ := mixed_fixed_units hc hph L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  set φ : (WaveRing F)⟦X⟧ →+* F := waveEv.comp PowerSeries.constantCoeff with hφdef
  have hmapGK := map_waveEv_GKinv ((baseGPoly L (landingX L) t : F[X]) : F⟦X⟧)
    (mixedGinv L t) (mixedGinv_mul t) κ κ' e e' Ginv hGinv
  have hφH : PowerSeries.map φ H = mixedNeutralH L t := by
    have h1 : PowerSeries.map φ H = PowerSeries.map waveEv (PowerSeries.map
        PowerSeries.constantCoeff H) := by
      refine PowerSeries.ext fun n => ?_
      simp [PowerSeries.coeff_map, φ]
    rw [h1, hmapC, map_mul, map_waveEv_wavePK, hmapGK]
    rfl
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    have hD₀' := hD₀
    rw [← hφH, actualFixed_map, show ((actualFixed H L.M r v B₀ C₀).map φ).det =
      φ (actualFixed H L.M r v B₀ C₀).det from (RingHom.map_det φ _).symm] at hD₀'
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_isUnit_waveEv hD₀')
  have h0 : PowerSeries.coeff 0 H ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 0) hφH
    rw [PowerSeries.coeff_map, h, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    have h2 : PowerSeries.constantCoeff (mixedNeutralH L t) =
        PowerSeries.constantCoeff ((landingNeutralP L : F[X]) : F⟦X⟧) *
          PowerSeries.constantCoeff (mixedGinv L t) := by
      unfold mixedNeutralH mixedGinv; rw [map_mul]
    have hG := congrArg PowerSeries.constantCoeff (mixedGinv_mul (L := L) t)
    rw [map_mul, map_one] at hG
    have hP0' : PowerSeries.constantCoeff ((landingNeutralP L : F[X]) : F⟦X⟧) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, coeff_landingNeutralP_low L (by omega)
        (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega)]
      exact landingX_ne_zero _
    rw [h2] at h1
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact hP0' h3
    · rw [h3, zero_mul] at hG; exact absurd hG zero_ne_one
  have hev := landingEvMix_injective L s
  have hcoarseV : ∀ (D : Diagram), ∀ k₀ k,
      shiftCoeff G (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + t)
        = if k = k₀ then 1 else 0 := fun D k₀ k =>
    mEpsG_hcoarse hc hph hr hv B₀ C₀ hρ hκ κ κ' e e' hok hok' _ (natZeta_injective _) k₀ k
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' G ≠ 0 → natZeta (cellProfile D).2 k₀ * r + m' ≤ L.M * r + v →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' hn hle =>
    mEpsG_hY hc hph hr hv B₀ C₀ hρ hκ hlo σ hσ κ κ' e e' hok hok' _
      (fun l => hDM ▸ natZeta_lt hD l) k₀ m' hn hle
  have hlet : ∀ x y : ℕ, y ≤ x → x ≤ L.M → PowerSeries.coeff ((x - y) * r + s) G =
      -gradedEval (landingEvMix L s) (coherentLetter ((x : ℤ) - y)) := fun x y hyx hxM =>
    mEpsG_hlet hc hph hr κ κ' e e' (fun d _ h => (hok.2 h.1).1 d h.2.symm)
      (fun d _ h => (hok'.2 h.1).1 d h.2.symm) x y hyx hxM
  have hrow : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ x ∈ betaX D,
      ∃ j : Fin L.M, ((j.val + 1 : ℕ) : ℤ) = x := fun D hD hDM x hx => by
    obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hD x).mp hx
    exact ⟨⟨x.toNat - 1, by omega⟩, by simp only; omega⟩
  have hcol : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ y ∈ betaY D,
      ∃ k : Fin L.M, ((k.val : ℕ) : ℤ) = y := fun D hD hDM y hy => by
    obtain ⟨h1, h2, -⟩ := (mem_betaY_iff_Yw hD y).mp hy
    exact ⟨⟨y.toNat, by omega⟩, by simp only; omega⟩
  exact mixed_grade_keyed_current_clip (landingEvMix L s)
    (wavePK ((landingNeutralP L : F[X]) : F⟦X⟧) κ κ' e e' * Ginv)
    H G P hmul h0 hmapC V V' hs (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v s t B₀ C₀
    σ hσ (by omega) (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V)
    (natXi_eq V') (natZeta_eq V') (natXi_le hV) (fun i => hM' ▸ natXi_le hV' i) e₁ he₁ eR eC hER hEC
    e₁' he₁' eR' eC' hER' hEC' hinj hinj' (hcoarseV L.V) (hcoarseV L.V') (L.M * r + v)
    (fun p => fix_row_le L.M r v B₀ hB p) (hYV L.V hV rfl) (hYV L.V' hV' hM')
    (fun k₀ q hq => mEpsP_hfix hc hph hr hv B₀ C₀ hρ hκ κ κ' e e' hok hok' _ k₀ q hq)
    (fun k₀ q hq => mEpsP_hfix hc hph hr hv B₀ C₀ hρ hκ κ κ' e e' hok hok' _ k₀ q hq)
    hlet hD (gradedEval_det_ne_zero (landingEvMix L s) hev V)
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

end SkewRibbonRecognition.Comparison
