-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedFullBaseline.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedFullBaseline.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedFullBaseline.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWholeUnits
import SkewRibbonRecognition.Cofaces.MixedF0Zero
import SkewRibbonRecognition.Cofaces.MixedKeyedTwo
import SkewRibbonRecognition.Cofaces.MixedClipSupport
import SkewRibbonRecognition.Comparison.MixedSourceListing
import SkewRibbonRecognition.Comparison.LandingBaseline
import SkewRibbonRecognition.Comparison.LandingMixed4Flags

/-!
# The whole baseline at a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` and
`ph:ordinary-baseline` at a mixed finer: on the whole chart with every returned coefficient
present, the full no-wave comparison `∑ ΔA(j,k) (W K_Q U)_{j,k} = 0`, with each compression entry
the returned coefficients beyond the source read against the contact residual `Θ_β`.

* `mixed_full_baseline`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 1600000 in
theorem mixed_full_baseline_entries (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (hQM : (Q : ℤ) = L.M * r + L.δ)
    (hM : Mates L.E L.w L.Q) {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky) (hkyM : ∀ k, ky k + 1 ≤ L.M)
    (j k : m) :
    mixedActualCompress (wholeH L s t) L.M r v t (natRows L) (natColsMix L s t) σ jx ky Q j k
      = ∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + ky k), landingR L ℓ *
          (if ky k + ℓ ≤ jx j + (L.M + τ) then coeff (jx j + (L.M + τ) - (ky k + ℓ))
            (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
              (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)) else 0) := by
  classical
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrt : L.μ.period.toNat = r := by omega
  have nl := mixedListFacts hc hph
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt'⟩ := mixed_flags_of_lists hc hph hr hv
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hvr : v < r := by omega
  have hσC : natColsMix L s t σ ≤ v := by omega
  have hσB : natRows L σ ≤ v := by
    have := (nl.hlo σ).mpr (by omega)
    omega
  obtain ⟨hDu, hD⟩ := mixed_whole_units (L := L) hc hph
  rw [hrt] at hDu hD
  have hvw : L.μ.width = v := by omega
  rw [hvw] at hD
  have hlo : ∀ b, natRows L b ≤ v ↔ natColsMix L s t b ≤ v := fun b => by
    have := nl.hlo b; omega
  set H := wholeH L s t with hHdef
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  have hGP : Gp * H = Pp := by
    rw [hHdef, wholeH, hGp, hPp, mul_left_comm, mul_comm Gp, landingBaseGinv_mul, mul_one]
  have hD0 := det_const_ne_zero_of_isUnit (alphabet H) r (fun b => ((natRows L b : ℕ) : ℤ))
    (fun c => ((natColsMix L s t c : ℕ) : ℤ)) hDu
  have hell0 : ∀ b, v < natRows L b → coeff 0 (mixedEll (alphabet H) r
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ b) = 0 := by
    intro b hb
    refine mixedEll_coeff_zero_private (alphabet H) r (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)) (fun b => natRows L b ≤ v) ?_ hD0 σ hσB b
      (by omega)
    intro b' c' hb' hc'
    refine alphabet_neg H ?_
    have h3 := nl.hlo c'
    have h4 : natRows L c' ≤ L.μ.width ↔ natColsMix L s t c' ≤ L.μ.width := nl.hlo c'
    have : natRows L b' ≤ v := hb'
    have h5 : ¬ natRows L c' ≤ v := hc'
    have h6 : ¬ natColsMix L s t c' ≤ v := fun h => h5 (hlo c' |>.mpr h)
    omega
  refine mixedActualCompress_returned H Gp Pp (landingR L) hGP L.M r v s t (natRows L)
    (natColsMix L s t) σ hB hC hσC hσB hvr hlo hDu hD jx ky hjxM Q β τ hβ hτ hQβ hell0
    (colVal_injective L.M r v t (natRows L) (natColsMix L s t) hC (by omega) hCt nl.hCinj ky hky)
    k (hkyM k) (fun k' => mixedClip_hcoarse hc hph hr ky hky k k')
    (fun N m' _ hn => mixedClip_hY hc hph hr hv (natRows L) (natColsMix L s t) nl.hρ nl.hκ
      hlo σ hσ ky hkyM k m' hn)
    (fun q hq => mixedClip_hnull hc hph hr hv (natRows L) (natColsMix L s t) nl.hρ nl.hκ hB ky k
      H q hq)
    (fun q hq => by
      rw [hPp, Polynomial.coeff_coe, landingBaseP_eq_mixed s (isMixed_of_d hc)]
      exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr (natRows L)
        (mixed_hraise hM r v hr hv (natRows L) hB hBX) ky hkyM k q hq) j

set_option maxHeartbeats 3200000 in
/-- **`ph:ordinary-baseline` at a mixed landing.** -/
theorem mixed_full_baseline (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky) (hkyM : ∀ k, ky k + 1 ≤ L.M)
    (hjxV : ∀ x ∈ betaX L.V, ∃ j, (jx j : ℤ) = x) (hkyV : ∀ y ∈ betaY L.V, ∃ k, (ky k : ℤ) = y)
    (hjxV' : ∀ x ∈ betaX L.V', ∃ j, (jx j : ℤ) = x)
    (hkyV' : ∀ y ∈ betaY L.V', ∃ k, (ky k : ℤ) = y) :
    ∑ j, ∑ k, evalOne (landingEvMix L s) (absAdj (cellProfile L.V).2 (jx j) (ky k) -
        absAdj (cellProfile L.V').2 (jx j) (ky k)) *
      (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + ky k), landingR L ℓ *
          (if ky k + ℓ ≤ jx j + (L.M + τ) then coeff (jx j + (L.M + τ) - (ky k + ℓ))
            (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
              (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)) else 0)) = 0 := by
  classical
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have hentries := fun j k => mixed_full_baseline_entries hc hph σ hσ hr hv Q β τ hβ hτ hQβ hQM hM
    jx ky hjxM hky hkyM j k
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrt : L.μ.period.toNat = r := by omega
  have nl := mixedListFacts hc hph
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt'⟩ := mixed_flags_of_lists hc hph hr hv
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hvr : v < r := by omega
  have hlo : ∀ b, natRows L b ≤ v ↔ natColsMix L s t b ≤ v := fun b => by
    have := nl.hlo b; omega
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  obtain ⟨hinj, e, he, eR, eC, hER, hEC⟩ := mixed_source_listing hc hph hr hv (natRows L)
    (natColsMix L s t) σ hσ nl.hBinj nl.hCinj nl.hρ nl.hκ (fun b => by have := nl.hlo b; omega) hV rfl
  obtain ⟨hinj', e', he', eR', eC', hER', hEC'⟩ := mixed_source_listing hc hph hr hv (natRows L)
    (natColsMix L s t) σ hσ nl.hBinj nl.hCinj nl.hρ nl.hκ (fun b => by have := nl.hlo b; omega)
    hV' hM'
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
  obtain ⟨hDu, hD⟩ := mixed_whole_units (L := L) hc hph
  rw [hrt] at hDu hD
  have hvw : L.μ.width = v := by omega
  rw [hvw] at hD
  set H := wholeH L s t with hHdef
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  have hGP : Gp * H = Pp := by
    rw [hHdef, wholeH, hGp, hPp, mul_left_comm, mul_comm Gp, landingBaseGinv_mul, mul_one]
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have h0 : coeff 0 H ≠ 0 := by
    intro h
    have hGi := landingBaseGinv_mul (L := L) s t
    have hG := congrArg PowerSeries.constantCoeff hGi
    rw [map_mul, map_one] at hG
    have hP0 : PowerSeries.constantCoeff Pp ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPp, Polynomial.coeff_coe,
        landingBaseP_eq_mixed s (isMixed_of_d hc),
        coeff_landingNeutralP_low L (s := 0) (by omega)
          (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega)]
      exact landingX_ne_zero _
    have h1 : coeff 0 H = PowerSeries.constantCoeff Pp * PowerSeries.constantCoeff
        (landingBaseGinv (L := L) s t) := by
      rw [hHdef, wholeH, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [h1] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact hP0 h2
    · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one
  have hS : evalOne (landingEvMix L s) (coherentMatrix (cellProfile L.V).2).det ≠ 0 :=
    evalOne_det_ne_zero (landingEvMix L s) (landingEvMix_injective L s) (cellProfile L.V).2
  have hcoarseV : ∀ (D : Diagram), ∀ k₀ k,
      shiftCoeff Gp (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + t)
        = if k = k₀ then 1 else 0 := fun D k₀ k =>
    landingBaseG_hcoarse_mixed (L := L) (v := v) hc hph hr _ (natZeta_injective _) k₀ k
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' Gp ≠ 0 → natZeta (cellProfile D).2 k₀ * r + m' ≤ L.M * r + v →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + t)
        (fun q : FixIdx L.M v (natRows L) => q.1.1.val * r + natColsMix L s t q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' h hle =>
    landingBaseG_hY_mixed (L := L) hc hph hr hv (natRows L) (natColsMix L s t) nl.hρ nl.hκ hlo σ hσ
      _ (fun l => hDM ▸ natZeta_lt hD l) k₀ m' h hle
  have hfixP : ∀ (D : Diagram) k₀ (q : FixIdx L.M v (natRows L)),
      natZeta (cellProfile D).2 k₀ * r ≤ q.1.1.val * r + natRows L q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + natRows L q.1.2 - natZeta (cellProfile D).2 k₀ * r) Pp = 0 :=
    fun D k₀ q hq => landingBaseP_hfix_mixed (L := L) hc hph hr hv (natRows L) (natColsMix L s t)
      nl.hρ nl.hκ _ k₀ q hq
  have hR : ∀ q : FixIdx L.M v (natRows L), q.1.1.val * r + natRows L q.1.2 ≤ L.M * r + v := by
    intro q
    have hb := hB q.1.2
    rcases q.2 with h | h
    · have : (q.1.1.val + 1) * r ≤ L.M * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this
      omega
    · have : q.1.1.val * r ≤ L.M * r := Nat.mul_le_mul_right r (by have := q.1.1.isLt; omega)
      have := (nl.hlo q.1.2).mp (by omega)
      omega
  have hK := mixed_keyed_field_current_two H Gp Pp hGP h0 (evalOne (landingEvMix L s)) (cellProfile L.V).2 (cellProfile L.V').2 hs
    (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v s t (natRows L) (natColsMix L s t) σ
    hσ (by omega) (natXi (cellProfile L.V).2) (natZeta (cellProfile L.V).2) (natXi (cellProfile L.V').2) (natZeta (cellProfile L.V').2) (natXi_eq (cellProfile L.V).2) (natZeta_eq (cellProfile L.V).2)
    (natXi_eq (cellProfile L.V').2) (natZeta_eq (cellProfile L.V').2) (natXi_le hV) (fun i => hM' ▸ natXi_le hV' i) e he eR eC hER hEC
    e' he' eR' eC' hER' hEC' hinj hinj' (hcoarseV L.V) (hcoarseV L.V') (L.M * r + v) hR
    (hYV L.V hV rfl) (hYV L.V' hV' hM') (fun k₀ q hq => hfixP L.V k₀ q hq)
    (fun k₀ q hq => hfixP L.V' k₀ q hq)
    (fun x y hyx hxM => landingBaseG_hlet_mixed (L := L) hc hph hr x y hyx hxM) hD hS jx ky hjx hky
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq (cellProfile L.V).2 i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq (cellProfile L.V).2 l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq (cellProfile L.V').2 i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq (cellProfile L.V').2 l).symm⟩)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) hK
  rw [hentries j k]

end SkewRibbonRecognition.Comparison
