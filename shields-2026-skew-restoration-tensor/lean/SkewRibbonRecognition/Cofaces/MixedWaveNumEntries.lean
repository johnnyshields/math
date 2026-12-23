-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveNumEntries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveNumEntries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveNumEntries.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWaveEntries
import SkewRibbonRecognition.Cofaces.MixedNumWaveRow

/-!
# The compression entries of the whole mixed chart with two numerator waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-baseline-entry` with the formal
high waves of `ph:mixed-whole-gradient` for an outside input of numerator kind: the chart
`H = (P + ε₀ z^e + ε₁ z^e) / G` over the wave ring.  The clipped record of the column `k` is
that of the no-wave chart, so the entry is the returned sum against `Θ_β` of the wave chart plus
`ε_w` times the coefficient `[u^{J - (k + ℓ_w - M - τ')}] ℓ_c` of the row record at the phase
`B₀(c) = β'`, where `Q + β' = (M + τ') r + ψ_w` and `e = ℓ_w r + ψ_w`: the numerator wave is met
at the raised row `Q + x_p - k r = e`.

* `mixed_wave_num_entries`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

theorem waveGK_true_true (G : F⟦X⟧) (e : ℕ) :
    waveGK G true true e e = PowerSeries.map (waveC : F →+* WaveRing F) G := by
  ext n
  rw [coeff_waveGK, PowerSeries.coeff_map]
  simp

theorem waveGK_clip_true (Gb cl : F⟦X⟧) (e : ℕ) (R : ℕ → F) (M r s k₀ : ℕ)
    (hcl : cl = clipSeries R M r s k₀) :
    waveGK Gb true true e e + clipSeries (fun ℓ => waveC (R ℓ)) M r s k₀
      = waveGK (Gb + cl) true true e e := by
  rw [waveGK_true_true, waveGK_true_true, map_add, hcl, clipSeries_map_waveC]

theorem wavePK_true_true (P : F⟦X⟧) (e : ℕ) :
    wavePK P true true e e = PowerSeries.map (waveC : F →+* WaveRing F) P
      + ∑ w : Fin 2, PowerSeries.C (MvPowerSeries.X w : WaveRing F) * PowerSeries.X ^ e := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_wavePK, map_add, PowerSeries.coeff_map, Fin.sum_univ_two, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : n = e <;> simp [h, add_assoc]

set_option maxHeartbeats 3200000 in
/-- **The compression entries of the whole mixed chart with two numerator waves.** -/
theorem mixed_wave_num_entries (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (Q β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (hQM : (Q : ℤ) = L.M * r + L.δ)
    (hM : Mates L.E L.w L.Q) {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky) (hkyM : ∀ k, ky k + 1 ≤ L.M)
    (e : ℕ) (hok : MixedWaveOK L.M r v s t B₀ C₀ true e)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) true true e e = 1)
    (ℓw ψ β' τ' : ℕ) (hew : e = ℓw * r + ψ) (hℓw : ℓw ≤ L.M) (hβ' : β' < r)
    (hQβ' : Q + β' = (L.M + τ') * r + ψ) (k j : m) :
    mixedActualCompress (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) true true e e * Ginv)
        L.M r v t B₀ C₀ σ jx ky Q j k
      = (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + ky k), waveC (landingR L ℓ) *
          (if ky k + ℓ ≤ jx j + (L.M + τ) then coeff (jx j + (L.M + τ) - (ky k + ℓ))
            (mixedTheta (alphabet (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) true true
              e e * Ginv)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
          else 0)) +
        ∑ w : Fin 2, (MvPowerSeries.X w : WaveRing F) * ∑ b : Fin k',
          if B₀ b = β' then
            (if L.M + τ' ≤ ky k + ℓw ∧ ky k + ℓw - (L.M + τ') ≤ jx j then
              coeff (jx j - (ky k + ℓw - (L.M + τ')))
                (mixedEll (alphabet (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) true true
                  e e * Ginv)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b)
              else 0) else 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  have hσC : C₀ σ ≤ v := by omega
  have hσB : B₀ σ ≤ v := (hlo σ).mpr hσC
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  set Gw := waveGK Gp true true e e with hGw
  set Pw := wavePK Pp true true e e with hPw
  set H : (WaveRing F)⟦X⟧ := Pw * Ginv with hHdef
  have hmul : Gw * H = Pw := by
    rw [hHdef, mul_left_comm, mul_comm Gw, hGinv, mul_one]
  have hmapG := map_waveEv_GKinv Gp (landingBaseGinv s t) (landingBaseGinv_mul s t) true true
    e e Ginv hGinv
  have hφH : PowerSeries.map waveEv H = wholeH L s t := by
    rw [hHdef, map_mul, hmapG, hPw, map_waveEv_wavePK]
    rfl
  obtain ⟨hDu₀, hD₀⟩ := mixed_fixed_units hc hph L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hagree : ∀ n, n < r → coeff n (wholeH L s t) = coeff n (mixedNeutralH L t) := fun n hn =>
    wholeH_agree hc s t n (by omega)
  have hDw : IsUnit (actualFixed (wholeH L s t) L.M r v B₀ C₀).det := by
    rw [actualFixed_det_congr _ _ _ _ _ _ _ hB hagree]; exact hD₀
  have hDuw : IsUnit (fixedBlock (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det :=
    fixedBlock_isUnit_congr _ _ _ _ _ hB hagree hDu₀
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    exact isUnit_actualFixed_wave H L.M r v B₀ C₀ (by rw [hφH]; exact hDw)
  have hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det :=
    isUnit_fixedBlock_wave H r _ _ (by rw [hφH]; exact hDuw)
  have hell0 : ∀ b, v < B₀ b → coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) = 0 := by
    intro b hb
    have hmap : (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).map
        (PowerSeries.constantCoeff : PowerSeries (WaveRing F) →+* WaveRing F) =
        Matrix.of fun b c => alphabet H ((B₀ b : ℤ) - (C₀ c : ℤ)) := by
      ext b c; simp [fixedBlock, respSeries]
    have hdet : IsUnit (Matrix.of fun b c => alphabet H ((B₀ b : ℤ) - (C₀ c : ℤ))).det := by
      have h1 := (PowerSeries.isUnit_iff_constantCoeff).mp hDu
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap] at h1
      exact h1
    refine mixedEll_coeff_zero_private_ring (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) (fun b => B₀ b ≤ v) ?_ hdet σ hσB b (by omega)
    intro b' c' hb' hc'
    refine alphabet_neg H ?_
    have h6 : ¬ B₀ c' ≤ v := hc'
    have h7 : ¬ C₀ c' ≤ v := fun h => h6 ((hlo c').mpr h)
    have h8 : B₀ b' ≤ v := hb'
    have h9 := (hlo c')
    omega
  have hinj := colVal_injective L.M r v t B₀ C₀ hC (by omega) hCt hCinj ky hky
  have hGwP : Gw = PowerSeries.map (waveC : F →+* WaveRing F) Gp := waveGK_true_true Gp e
  have hcoarse : ∀ k', shiftCoeff (Gw + clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s
      (ky k)) (ky k * r) (ky k' * r + t) = if k' = k then 1 else 0 := by
    intro k'
    rw [hGw, waveGK_clip_true Gp (clipSeries (landingR L) L.M r s (ky k)) e (landingR L) L.M r s
      (ky k) rfl, shiftCoeff_waveGK _ _ _ _ _ _ _ (fun h => by simp at h) (fun h => by simp at h)]
    have := mixedClip_hcoarse hc hph hr ky hky k k'
    rw [← hGp] at this
    rw [this]
    split_ifs <;> simp
  have hY : ∀ N m', ky k * r + m' ≤ N →
      coeff m' (Gw + clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s (ky k)) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k * r + m' := by
    intro N m' _ hn
    rw [hGw, waveGK_clip_true Gp (clipSeries (landingR L) L.M r s (ky k)) e (landingR L) L.M r s
      (ky k) rfl, coeff_waveGK] at hn
    simp only [Bool.true_eq_false, false_and, if_false, add_zero] at hn
    have hb : coeff m' (Gp + clipSeries (landingR L) L.M r s (ky k)) ≠ 0 := fun h0 => hn (by
      rw [h0, map_zero])
    exact mixedClip_hY hc hph hr hv B₀ C₀ hρ hκ hlo σ hσ ky hkyM k m' hb
  have hPsplit : Pw = PowerSeries.map (waveC : F →+* WaveRing F) Pp
      + ∑ w ∈ (Finset.univ : Finset (Fin 2)), PowerSeries.C (MvPowerSeries.X w : WaveRing F)
          * PowerSeries.X ^ e := wavePK_true_true Pp e
  have hnull : ∀ p : FixIdx L.M v B₀, ky k * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k * r)
        (PowerSeries.map (waveC : F →+* WaveRing F) Pp
          + ∑ w ∈ (Finset.univ : Finset (Fin 2)), PowerSeries.C (MvPowerSeries.X w : WaveRing F)
            * PowerSeries.X ^ e
          + clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s (ky k) * H) = 0 := by
    intro q hq
    have hrow := fix_row_le L.M r v B₀ hB q
    have hb := hB q.1.2
    rw [map_add, map_add, coeff_clipSeries_mul]
    have hP0 : coeff (q.1.1.val * r + B₀ q.1.2 - ky k * r)
        (PowerSeries.map (waveC : F →+* WaveRing F) Pp) = 0 := by
      rw [PowerSeries.coeff_map, hPp,
        landingBaseP_hfix_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ ky k q hq, map_zero]
    have hW0 : coeff (q.1.1.val * r + B₀ q.1.2 - ky k * r)
        (∑ w ∈ (Finset.univ : Finset (Fin 2)), PowerSeries.C (MvPowerSeries.X w : WaveRing F)
            * PowerSeries.X ^ e) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        if_neg (hok.1 rfl (ky k) q hq), mul_zero]
    have h1 : ∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + ky k),
        waveC (landingR L ℓ) * hEntry H (q.1.1.val * r + B₀ q.1.2 - ky k * r) (ℓ * r + s) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      have hℓ' := (Finset.mem_filter.mp hℓ).2
      have hj : q.1.1.val ≤ L.M := by have := q.1.1.isLt; omega
      have : q.1.1.val * r + B₀ q.1.2 - ky k * r < ℓ * r + s := by
        have h1 : (q.1.1.val + 1) * r ≤ (ℓ + ky k) * r := Nat.mul_le_mul_right r (by omega)
        rw [add_mul] at h1
        rw [add_mul] at h1
        omega
      unfold hEntry
      rw [if_neg (by omega), mul_zero]
    rw [hP0, hW0, h1]; simp
  have hP : ∀ p : FixIdx L.M v B₀, ky k * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k * r)
        (PowerSeries.map (waveC : F →+* WaveRing F) Pp) = 0 := by
    intro q hq
    rw [PowerSeries.coeff_map]
    have : coeff (Q + (q.1.1.val * r + B₀ q.1.2) - ky k * r) Pp = 0 := by
      rw [hPp, Polynomial.coeff_coe, landingBaseP_eq_mixed s (isMixed_of_d hc)]
      exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr B₀
        (mixed_hraise hM r v hr hv B₀ hB hBX) ky hkyM k q hq
    rw [this, map_zero]
  have hGP : Gw * H = PowerSeries.map (waveC : F →+* WaveRing F) Pp
      + ∑ w ∈ (Finset.univ : Finset (Fin 2)), PowerSeries.C (MvPowerSeries.X w : WaveRing F)
          * PowerSeries.X ^ e := by rw [hmul, hPsplit]
  have hmain := mixedActualCompress_numwaves_theta (Finset.univ : Finset (Fin 2)) H Gw
    (PowerSeries.map (waveC : F →+* WaveRing F) Pp) (fun ℓ => waveC (landingR L ℓ))
    (fun w => (MvPowerSeries.X w : WaveRing F)) (fun _ => e) hGP L.M r v s t B₀ C₀ σ hB hC hσC
    hσB hlo hDu hD jx ky hjxM Q β τ hβ hτ hQβ hell0 hinj k (hkyM k) hcoarse hY hnull hP j
  rw [hmain]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  subst hew
  exact numWaveRow_eq L.M v r Q ℓw ψ β' τ' (ky k) (jx j) B₀ hB hβ' hQβ' hℓw (hkyM k) _

end SkewRibbonRecognition.Comparison
