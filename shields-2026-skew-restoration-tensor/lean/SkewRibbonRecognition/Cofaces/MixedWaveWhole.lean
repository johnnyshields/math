-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveWhole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveWhole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveWhole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedFullBaseline
import SkewRibbonRecognition.Comparison.MixedKeyedWaveCurrent
import SkewRibbonRecognition.Comparison.MixedWaveOK
import SkewRibbonRecognition.Comparison.MixedGradeChart
import SkewRibbonRecognition.Completion.LineDeckWaveCur
import SkewRibbonRecognition.Cofaces.MixedWaveTwo

/-!
# The whole mixed chart with two formal waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient`: the keyed current
of the whole mixed chart, the returned coefficients present, with two formal waves of arbitrary
kinds inserted at the positions `e`, `e'` (`waveGK`, `wavePK` over the wave ring
`F[[ε, ε']]`).  The chart facts `hcoarse`, `hY`, `hfix`, `hlet` follow from those of the plain whole
chart and the wave supports `MixedWaveOK`.

* `mixed_wave_whole_current`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgMWW {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

set_option maxHeartbeats 3200000 in
/-- **The keyed current of the whole mixed chart with two formal waves.** -/
theorem mixed_wave_whole_current (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hcurE : CurrentEq L) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (κ κ' : Bool) (e e' : ℕ) (hok : MixedWaveOK L.M r v s t B₀ C₀ κ e)
    (hok' : MixedWaveOK L.M r v s t B₀ C₀ κ' e')
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) κ κ' e e' = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      mixedActualCompress (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) κ κ' e e' * Ginv)
        L.M r v t B₀ C₀ σ (fun j => j.val + 1) (fun k => k.val) Q j k = 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  obtain ⟨hinj, e₁, he₁, eR, eC, hER, hEC⟩ := mixed_source_listing hc hph hr hv B₀ C₀ σ hσ hBinj
    hCinj hρ hκ hlo hV rfl
  obtain ⟨hinj', e₁', he₁', eR', eC', hER', hEC'⟩ := mixed_source_listing hc hph hr hv B₀ C₀ σ hσ
    hBinj hCinj hρ hκ hlo hV' hM'
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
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
  set G := waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) κ κ' e e' with hGdef
  set P := wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) κ κ' e e' with hPdef
  set H : (WaveRing F)⟦X⟧ := P * Ginv with hHdef
  have hmul : G * H = P := by
    rw [hHdef, mul_left_comm, mul_comm G, hGinv, mul_one]
  have hmapG := map_waveEv_GKinv ((landingBaseG L s t : Polynomial F) : F⟦X⟧) (landingBaseGinv s t)
    (landingBaseGinv_mul s t) κ κ' e e' Ginv hGinv
  have hφH : PowerSeries.map waveEv H = wholeH L s t := by
    rw [hHdef, map_mul, hmapG, hPdef, map_waveEv_wavePK]
    rfl
  obtain ⟨hDu₀, hD₀⟩ := mixed_fixed_units hc hph L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hrt' : L.μ.period.toNat = r := by omega
  have hagree : ∀ n, n < r → coeff n (wholeH L s t) = coeff n (mixedNeutralH L t) := fun n hn =>
    wholeH_agree hc s t n (by omega)
  have hDw : IsUnit (actualFixed (wholeH L s t) L.M r v B₀ C₀).det := by
    rw [actualFixed_det_congr _ _ _ _ _ _ _ hB hagree]; exact hD₀
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    have h1 := hDw
    rw [← hφH, actualFixed_map, show ((actualFixed H L.M r v B₀ C₀).map
      (waveEv : (WaveRing F) →+* F)).det = waveEv (actualFixed H L.M r v B₀ C₀).det from
        (RingHom.map_det (waveEv : (WaveRing F) →+* F) (actualFixed H L.M r v B₀ C₀)).symm] at h1
    exact isUnit_of_isUnit_waveEv h1
  have hG0 : coeff 0 (wholeH L s t) ≠ 0 := by
    intro h
    have hGi := landingBaseGinv_mul (L := L) s t
    have hG := congrArg PowerSeries.constantCoeff hGi
    rw [map_mul, map_one] at hG
    have hP0 : PowerSeries.constantCoeff ((landingBaseP L s : Polynomial F) : F⟦X⟧) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, landingBaseP_eq_mixed s (isMixed_of_d hc),
        coeff_landingNeutralP_low L (s := 0) (by omega)
          (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega)]
      exact landingX_ne_zero _
    have h1 : coeff 0 (wholeH L s t) = PowerSeries.constantCoeff
        ((landingBaseP L s : Polynomial F) : F⟦X⟧) *
        PowerSeries.constantCoeff (landingBaseGinv (L := L) s t) := by
      rw [wholeH, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [h1] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact hP0 h2
    · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one
  have h0 : coeff 0 H ≠ 0 := by
    intro h
    apply hG0
    rw [← hφH, PowerSeries.coeff_map, h, map_zero]
  have hlet : ∀ x y : ℕ, y ≤ x → x ≤ L.M → coeff ((x - y) * r + s) G =
      -waveC (evalOne (landingEvMix L s) (coherentLetter ((x : ℤ) - y))) := by
    intro x y hyx hxM
    rw [hGdef, coeff_waveGK, if_neg (fun h => (hok.2 h.1).1 (x - y) h.2.symm),
      if_neg (fun h => (hok'.2 h.1).1 (x - y) h.2.symm), add_zero, add_zero,
      landingBaseG_hlet_mixed (L := L) hc hph hr x y hyx hxM, map_neg]
  have hcoarseV : ∀ (D : Diagram), ∀ k₀ k,
      shiftCoeff G (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + t)
        = if k = k₀ then 1 else 0 := fun D k₀ k => by
    rw [hGdef, shiftCoeff_waveGK _ κ κ' e e' _ _ (fun h c => (hok.2 h).2.1 _ _ c)
      (fun h c => (hok'.2 h).2.1 _ _ c),
      landingBaseG_hcoarse_mixed (L := L) (v := v) hc hph hr _ (natZeta_injective _) k₀ k]
    split_ifs <;> simp
  have hrow : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ x ∈ betaX D,
      ∃ j : Fin L.M, ((j.val + 1 : ℕ) : ℤ) = x := fun D hD hDM x hx => by
    obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hD x).mp hx
    exact ⟨⟨x.toNat - 1, by omega⟩, by simp only; omega⟩
  have hcol : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ y ∈ betaY D,
      ∃ k : Fin L.M, ((k.val : ℕ) : ℤ) = y := fun D hD hDM y hy => by
    obtain ⟨h1, h2, -⟩ := (mem_betaY_iff_Yw hD y).mp hy
    exact ⟨⟨y.toNat, by omega⟩, by simp only; omega⟩
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' G ≠ 0 → natZeta (cellProfile D).2 k₀ * r + m' ≤ L.M * r + v →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := by
    intro D hDc hDM k₀ m' hn hle
    rw [hGdef, coeff_waveGK] at hn
    by_cases w0 : κ = false ∧ m' = e
    · obtain ⟨hκ0, rfl⟩ := w0
      obtain ⟨q, hq⟩ := (hok.2 hκ0).2.2 (natZeta (cellProfile D).2 k₀)
        (hDM ▸ natZeta_lt hDc k₀) hle
      exact ⟨.inr q, hq⟩
    by_cases w1 : κ' = false ∧ m' = e'
    · obtain ⟨hκ0, rfl⟩ := w1
      obtain ⟨q, hq⟩ := (hok'.2 hκ0).2.2 (natZeta (cellProfile D).2 k₀)
        (hDM ▸ natZeta_lt hDc k₀) hle
      exact ⟨.inr q, hq⟩
    have hb : PowerSeries.coeff m' ((landingBaseG L s t : Polynomial F) : F⟦X⟧) ≠ 0 := fun h0 =>
      hn (by rw [if_neg w0, if_neg w1, h0, map_zero, add_zero, add_zero])
    exact landingBaseG_hY_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ hlo σ hσ _
      (fun l => hDM ▸ natZeta_lt hDc l) k₀ m' hb hle
  have hfixP : ∀ (D : Diagram) k₀ (q : FixIdx L.M v B₀),
      natZeta (cellProfile D).2 k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - natZeta (cellProfile D).2 k₀ * r) P = 0 := by
    intro D k₀ q hq
    rw [hPdef, coeff_wavePK, landingBaseP_hfix_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ _ k₀ q hq,
      map_zero, if_neg (fun h => (hok.1 h.1) _ q hq h.2),
      if_neg (fun h => (hok'.1 h.1) _ q hq h.2)]
    simp
  have hS : evalOne (landingEvMix L s) (coherentMatrix (cellProfile L.V).2).det ≠ 0 :=
    evalOne_det_ne_zero (landingEvMix L s) (landingEvMix_injective L s) _
  have hR : ∀ q : FixIdx L.M v B₀, q.1.1.val * r + B₀ q.1.2 ≤ L.M * r + v :=
    fun p => fix_row_le L.M r v B₀ hB p
  exact mixed_wave_field_current_two H G P hmul h0 (evalOne (landingEvMix L s))
    (cellProfile L.V).2 (cellProfile L.V').2 hs (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU
    L.M r v s t B₀ C₀ σ hσ (by omega) (natXi (cellProfile L.V).2) (natZeta (cellProfile L.V).2)
    (natXi (cellProfile L.V').2) (natZeta (cellProfile L.V').2) (natXi_eq _) (natZeta_eq _)
    (natXi_eq _) (natZeta_eq _) (natXi_le hV) (fun i => hM' ▸ natXi_le hV' i) e₁ he₁ eR eC hER hEC
    e₁' he₁' eR' eC' hER' hEC' hinj hinj' (hcoarseV L.V) (hcoarseV L.V') (L.M * r + v) hR
    (fun k₀ m' hn hle => hYV L.V hV rfl k₀ m' hn hle)
    (fun k₀ m' hn hle => hYV L.V' hV' hM' k₀ m' hn hle)
    (fun k₀ q hq => hfixP L.V k₀ q hq) (fun k₀ q hq => hfixP L.V' k₀ q hq) hlet hD hS
    (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
    (fun i => by
      obtain ⟨j, hj⟩ := hrow L.V hV rfl _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq _ i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hcol L.V hV rfl _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq _ l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hrow L.V' hV' hM' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq _ i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hcol L.V' hV' hM' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq _ l).symm⟩)

end SkewRibbonRecognition.Comparison