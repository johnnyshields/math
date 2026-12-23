-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveEntries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveEntries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveEntries.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWaveWhole
import SkewRibbonRecognition.Cofaces.MixedCompressWave
import SkewRibbonRecognition.Cofaces.MixedEllRing
import SkewRibbonRecognition.Cofaces.MixedClipSupport
import SkewRibbonRecognition.Cofaces.MixedFullBaseline

/-!
# The compression entries of the whole mixed chart with two denominator waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-baseline-entry` with the formal
high waves of `ph:mixed-whole-gradient`: the chart `H = P / (G + ε₀ z^{e₀} + ε₁ z^{e₁})` over the
wave ring.  The clipped record of the column `k` omits the returned monomials beyond the source
and the waves beyond the source, `M r + v < k r + e`; the entry is the returned sum against the
contact residual `Θ_β` of the wave chart plus `-ε_w [u^{J + M + τ' - k - ℓ_w}] Θ_{β'_w}` for each
wave beyond the source.

* `mixed_wave_entries`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

theorem clipSeries_map_waveC (R : ℕ → F) (M r s k₀ : ℕ) :
    PowerSeries.map (waveC : F →+* WaveRing F) (clipSeries R M r s k₀)
      = clipSeries (fun ℓ => waveC (R ℓ)) M r s k₀ := by
  unfold clipSeries
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]

theorem sum_fin_two_mem {α : Type*} [AddCommMonoid α] (W : Finset (Fin 2)) (f : Fin 2 → α)
    [DecidablePred (· ∈ W)] :
    ∑ w ∈ W, f w = (if (0 : Fin 2) ∈ W then f 0 else 0) + (if (1 : Fin 2) ∈ W then f 1 else 0) := by
  classical
  have h := Finset.sum_ite_mem (Finset.univ : Finset (Fin 2)) W f
  rw [Finset.univ_inter] at h
  rw [← h, Fin.sum_univ_two]
  congr 1 <;> split_ifs <;> rfl

open Classical in
theorem waveGK_clip_eq (Gb cl : F⟦X⟧) (e : Fin 2 → ℕ) (W : Finset (Fin 2)) :
    waveGK Gb false false (e 0) (e 1) + (PowerSeries.map (waveC : F →+* WaveRing F) cl +
      ∑ w ∈ W, PowerSeries.C (-(MvPowerSeries.X w : WaveRing F)) * PowerSeries.X ^ (e w))
      = waveGK (Gb + cl) (decide ((0 : Fin 2) ∈ W)) (decide ((1 : Fin 2) ∈ W)) (e 0) (e 1) := by
  rw [sum_fin_two_mem]
  ext n
  simp only [map_add, coeff_waveGK, PowerSeries.coeff_map]
  by_cases h0 : (0 : Fin 2) ∈ W <;> by_cases h1 : (1 : Fin 2) ∈ W <;>
    by_cases n0 : n = e 0 <;> by_cases n1 : n = e 1 <;> simp [h0, h1, n0, n1] <;> ring

set_option maxHeartbeats 3200000 in
/-- **The compression entries of the whole mixed chart with two denominator waves.** -/
theorem mixed_wave_entries (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (Q β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (hQM : (Q : ℤ) = L.M * r + L.δ)
    (hM : Mates L.E L.w L.Q) {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky) (hkyM : ∀ k, ky k + 1 ≤ L.M)
    (ew : Fin 2 → ℕ) (hok : ∀ w, MixedWaveOK L.M r v s t B₀ C₀ false (ew w))
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false (ew 0) (ew 1)
      = 1)
    (W : Finset (Fin 2)) (ℓw sw β' τ' : Fin 2 → ℕ) (hew : ∀ w, ew w = ℓw w * r + sw w)
    (hβ' : ∀ w, β' w < r) (hτ' : ∀ w, τ' w ≤ 1)
    (hQβ' : ∀ w, Q + β' w = (L.M + τ' w) * r + sw w) (k j : m)
    (hW : ∀ w, w ∈ W ↔ L.M * r + v < ky k * r + ew w)
    (hwave : ∀ w ∈ W, L.M + τ' w ≤ ℓw w + ky k) :
    mixedActualCompress (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) false false (ew 0)
        (ew 1) * Ginv) L.M r v t B₀ C₀ σ jx ky Q j k
      = (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + ky k), waveC (landingR L ℓ) *
          (if ky k + ℓ ≤ jx j + (L.M + τ) then coeff (jx j + (L.M + τ) - (ky k + ℓ))
            (mixedTheta (alphabet (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) false false
              (ew 0) (ew 1) * Ginv)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
          else 0)) +
        ∑ w ∈ W, (-(MvPowerSeries.X w : WaveRing F)) *
          (if ky k + ℓw w ≤ jx j + (L.M + τ' w) then
            coeff (jx j + (L.M + τ' w) - (ky k + ℓw w))
              (mixedTheta (alphabet (wavePK ((landingBaseP L s : Polynomial F) : F⟦X⟧) false
                false (ew 0) (ew 1) * Ginv)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
                (β' w : ℤ))
          else 0) := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  have hrt' : L.μ.period.toNat = r := by omega
  have hσC : C₀ σ ≤ v := by omega
  have hσB : B₀ σ ≤ v := (hlo σ).mpr hσC
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  set Gw := waveGK Gp false false (ew 0) (ew 1) with hGw
  set Pw := wavePK Pp false false (ew 0) (ew 1) with hPw
  set H : (WaveRing F)⟦X⟧ := Pw * Ginv with hHdef
  have hmul : Gw * H = Pw := by
    rw [hHdef, mul_left_comm, mul_comm Gw, hGinv, mul_one]
  have hmapG := map_waveEv_GKinv Gp (landingBaseGinv s t) (landingBaseGinv_mul s t) false false
    (ew 0) (ew 1) Ginv hGinv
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
  set cl : F⟦X⟧ := clipSeries (landingR L) L.M r s (ky k) with hcl
  have hSeq : Gw + (clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s (ky k) +
      ∑ w ∈ W, PowerSeries.C (-(MvPowerSeries.X w : WaveRing F)) *
        PowerSeries.X ^ (ℓw w * r + sw w))
      = waveGK (Gp + cl) (decide ((0 : Fin 2) ∈ W)) (decide ((1 : Fin 2) ∈ W)) (ew 0) (ew 1) := by
    have h1 := waveGK_clip_eq Gp cl ew W
    rw [hcl, clipSeries_map_waveC] at h1
    simp only [← hew]
    exact h1
  have hnW : ∀ w, w ∉ W → ky k * r + ew w ≤ L.M * r + v := fun w hw => by
    have := (not_congr (hW w)).mp hw
    omega
  have hcoarse : ∀ k', shiftCoeff (Gw + (clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s (ky k)
      + ∑ w ∈ W, PowerSeries.C (-(MvPowerSeries.X w : WaveRing F)) *
        PowerSeries.X ^ (ℓw w * r + sw w))) (ky k * r) (ky k' * r + t)
      = if k' = k then 1 else 0 := by
    intro k'
    rw [hSeq, shiftCoeff_waveGK]
    · have := mixedClip_hcoarse hc hph hr ky hky k k'
      rw [← hcl, ← hGp] at this
      rw [this]
      split_ifs <;> simp
    · intro h0 hle
      have h0' : (0 : Fin 2) ∉ W := by simpa using h0
      exact ((hok 0).2 rfl).2.1 (ky k) (ky k') hle
    · intro h1 hle
      have h1' : (1 : Fin 2) ∉ W := by simpa using h1
      exact ((hok 1).2 rfl).2.1 (ky k) (ky k') hle
  have hY : ∀ N m', ky k * r + m' ≤ N →
      coeff m' (Gw + (clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s (ky k)
        + ∑ w ∈ W, PowerSeries.C (-(MvPowerSeries.X w : WaveRing F)) *
          PowerSeries.X ^ (ℓw w * r + sw w))) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k * r + m' := by
    intro N m' _ hn
    rw [hSeq, coeff_waveGK] at hn
    by_cases w0 : decide ((0 : Fin 2) ∈ W) = false ∧ m' = ew 0
    · obtain ⟨h0, rfl⟩ := w0
      have h0' : (0 : Fin 2) ∉ W := by simpa using h0
      obtain ⟨q, hq⟩ := ((hok 0).2 rfl).2.2 (ky k) (hkyM k) (hnW 0 h0')
      exact ⟨.inr q, hq⟩
    by_cases w1 : decide ((1 : Fin 2) ∈ W) = false ∧ m' = ew 1
    · obtain ⟨h1, rfl⟩ := w1
      have h1' : (1 : Fin 2) ∉ W := by simpa using h1
      obtain ⟨q, hq⟩ := ((hok 1).2 rfl).2.2 (ky k) (hkyM k) (hnW 1 h1')
      exact ⟨.inr q, hq⟩
    have hb : coeff m' (Gp + cl) ≠ 0 := fun h0 => hn (by
      rw [if_neg w0, if_neg w1, h0, map_zero, add_zero, add_zero])
    rw [hcl, hGp] at hb
    exact mixedClip_hY hc hph hr hv B₀ C₀ hρ hκ hlo σ hσ ky hkyM k m' hb
  have hnull : ∀ p : FixIdx L.M v B₀, ky k * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k * r)
        (Pw + (clipSeries (fun ℓ => waveC (landingR L ℓ)) L.M r s (ky k)
          + ∑ w ∈ W, PowerSeries.C (-(MvPowerSeries.X w : WaveRing F)) *
            PowerSeries.X ^ (ℓw w * r + sw w)) * H) = 0 := by
    intro q hq
    have hrow := fix_row_le L.M r v B₀ hB q
    have hb := hB q.1.2
    rw [add_mul, map_add, map_add, coeff_clipSeries_mul, Finset.sum_mul, map_sum]
    have hP0 : coeff (q.1.1.val * r + B₀ q.1.2 - ky k * r) Pw = 0 := by
      rw [hPw, coeff_wavePK, landingBaseP_hfix_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ ky k q hq,
        map_zero]
      simp
    rw [hP0, zero_add]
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
    rw [h1, zero_add]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ← hew]
    have := (hW w).mp hw
    rw [if_neg (by omega), mul_zero]
  have hP : ∀ p : FixIdx L.M v B₀, ky k * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k * r) Pw = 0 := by
    intro q hq
    rw [hPw, coeff_wavePK]
    have : coeff (Q + (q.1.1.val * r + B₀ q.1.2) - ky k * r) Pp = 0 := by
      rw [hPp, Polynomial.coeff_coe, landingBaseP_eq_mixed s (isMixed_of_d hc)]
      exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr B₀
        (mixed_hraise hM r v hr hv B₀ hB hBX) ky hkyM k q hq
    rw [this, map_zero]
    simp
  exact mixedActualCompress_waves W H Gw Pw (fun ℓ => waveC (landingR L ℓ))
    (fun w => -(MvPowerSeries.X w : WaveRing F)) hmul L.M r v s t ℓw sw B₀ C₀ σ hB hC hσC hσB hvr
    hlo hDu hD jx ky hjxM Q β τ β' τ' hβ hτ hQβ hβ' hτ' hQβ' hell0 hinj k (hkyM k) hwave hcoarse
    hY hnull hP j

end SkewRibbonRecognition.Comparison
