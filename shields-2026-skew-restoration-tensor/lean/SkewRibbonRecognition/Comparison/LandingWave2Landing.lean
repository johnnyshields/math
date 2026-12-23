-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWave2Landing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWave2Landing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWave2Landing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Base
import SkewRibbonRecognition.Comparison.LandingWaveLanding

/-!
# The denominator cutoff equation at a landing, before the two orientations are summed

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: "A genuine high wave at cutoff `a` shifts the complete native
variation by `u^{M-a}`.  Differentiation of the full baseline, including the inverse variation
against its old crossing, gives" the cutoff-`a` equation, here for a denominator input.

`landing_wave_denominator_orientation` is `base_wave_den_orientation` on the whole chart of an
ordinary landing with a formal denominator wave at the outside column `g` of cutoff `a`:
`∑_{j,k} ΔA(j, k) ([a ≤ k] F_{G_g, j-k+a} + ∑_ℓ R_ℓ ∂_g T_{j - (ℓ + k - M - τ) - (M - a)}) = 0`,
`T = L_β` the row record of the wave-free chart.  Its one input beyond the baseline data is the
effective current of the denominator wave chart, `hcur`: the column of a denominator wave of
cutoff `a` lies beyond the source columns of a record with `k ≥ a`, so this current is not an
instance of the no-wave comparison, and it is carried as an explicit hypothesis exactly as in
`landing_finite_block`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

section Whole

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 2000000 in
open Polynomial in
/-- **The denominator cutoff equation for one coarse orientation.**  The hypotheses of
`landing_wave_numerator_orientation` with a denominator input `g`, and the effective current
`hcur` of the denominator wave chart `(P, G + T z^{(M - a) r + g})` over the wave ring. -/
theorem landing_wave_denominator_orientation (o : OriginalMark L) (hc : L.μ.case = .a)
    {s t : ℕ} (hph : L.μ.HasPhases s t) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hδ : 0 < L.δ) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (β τ : ℕ) (hβ : β < r) (hQβ : Q + β = (L.M + τ) * r + s) (hsβ : s ≠ β)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx1 : ∀ j, 1 ≤ jx j)
    (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky) (hkyM : ∀ k, ky k + 1 ≤ L.M)
    (hcur : ∀ Ginv : PowerSeries (WaveRing F),
      Ginv * waveG ((landingBaseG L s t : F[X]) : F⟦X⟧) ((L.M - a) * r + g.val.toNat) = 1 →
      ∑ j, ∑ k, waveC (evalOne (landingEv L s) (absAdj (cellProfile L.V).2 (jx j) (ky k) -
          absAdj (cellProfile L.V').2 (jx j) (ky k))) *
        actualCompress (waveLift ((landingBaseP L s : F[X]) : F⟦X⟧) * Ginv) L.M r v s t B₀ C₀
          jx ky Q j k = 0) :
    ∑ j, ∑ k, evalOne (landingEv L s) (absAdj (cellProfile L.V).2 (jx j) (ky k) -
        absAdj (cellProfile L.V').2 (jx j) (ky k)) *
      ((if a ≤ ky k then
          coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (landingBaseAlphabet L s t) r s L.δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) g.val.toNat) else 0)
        + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
          (if L.M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (L.M + τ) ≤ jx j then
            (if L.M - a ≤ jx j - (ℓ + ky k - (L.M + τ)) then
              partialField (landingGC L g) (PowerSeries.coeff
                (jx j - (ℓ + ky k - (L.M + τ)) - (L.M - a))
                (rowRecordAt (landingBaseAlphabet L s t) r s (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) = 0 := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  classical
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hph' := hph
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
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinary_flags_of_lists L.legal hph' hc hr hv B₀ C₀ hρ hκ
  have hrsX : ((r + s : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact ordinary_rs_mem_betaX L.legal hph' hc
  -- the whole chart
  set Pn : (F)[X] := landingNeutralP L with hPn
  set P : (F)[X] := landingBaseP L s with hPdef
  set G : (F)[X] := landingBaseG L s t with hGdef
  set Ginv := landingBaseGinv (L := L) s t with hGinvdef
  set rs : (F)[X] := returnedShift L.M r s (landingR L) with hrsdef
  have hrtoNat : L.μ.period.toNat = r := by omega
  have hPeq : P = Pn + rs := by
    have := landingBaseP_eq_neutral L s hmix
    rwa [hrtoNat] at this
  have hGi : Ginv * (G : F⟦X⟧) = 1 := landingBaseGinv_mul (L := L) s t
  set H : F⟦X⟧ := (P : F⟦X⟧) * Ginv with hHdef
  have hPeq' : (P : F⟦X⟧) = (Pn : F⟦X⟧) + (rs : F⟦X⟧) := by rw [hPeq, Polynomial.coe_add]
  have hPc : ∀ n, PowerSeries.coeff n (P : F⟦X⟧) =
      (landingNeutralP L).coeff n + (returnedShift L.M r s (landingR L)).coeff n := fun n => by
    rw [hPeq', map_add, Polynomial.coeff_coe, Polynomial.coeff_coe]
  -- the fixed units
  obtain ⟨hDu₀, hD₀⟩ := ordinary_fixed_units hc hph s L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  set Hn : F⟦X⟧ := (Pn : F⟦X⟧) * Ginv with hHndef
  have hHH : ∀ n, n < r → PowerSeries.coeff n H = PowerSeries.coeff n Hn := fun n hn => by
    have : H = Hn + (rs : F⟦X⟧) * Ginv := by rw [hHdef, hHndef, hPeq', add_mul]
    rw [this, map_add, coeff_mul_lt_of_coeff_lt (rs : F⟦X⟧) Ginv (N := s + r) (n := n)
      (fun i hi => by rw [hrsdef]; exact coeff_returnedShift_lt L.M r s _ hi) (by omega), add_zero]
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
  have hk := outIn_kindInput o hph hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inr g)
  simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false] at hk
  obtain ⟨hj0, hjv, hjc⟩ := hk
  have hal : landingBaseAlphabet L s t = alphabet H := landingBaseAlphabet_eq L s t
  rw [hal]
  have hP0d : ∀ n, partialField (landingGC L g) (PowerSeries.coeff n (P : F⟦X⟧)) = 0 := fun n => by
    rw [Polynomial.coeff_coe]
    exact der_coeff_landingBaseP s (landingGC L g) (fun k h => by simp [landingGC] at h)
      (fun p h => by simp [landingGC, landingPC] at h) (fun m h => by simp [landingGC] at h) n
  have hG0d : ∀ n, partialField (landingGC L g) (PowerSeries.coeff n (G : F⟦X⟧))
      = if n = g.val.toNat then 1 else 0 := fun n => by
    rw [Polynomial.coeff_coe, hGdef]
    have := inDer_baseG s t hmix (.inr g) n
    simpa [inPos, inKind, inCoord] using this
  obtain ⟨Giw, hGiw⟩ := exists_waveG_inv (G : F⟦X⟧) Ginv hGi ((L.M - a) * r + g.val.toNat)
  have hcurW := hcur Giw hGiw
  exact base_wave_den_orientation (P : F⟦X⟧) (G : F⟦X⟧) Ginv hGi (landingR L) L.M r v s t B₀ C₀
    hB hC hsvn hvr (by omega) hCt hlo hBinj jx ky hjxM hkyM Q L.δ hQM a g.val.toNat haM hj0 hjv
    hjc (colVal_injective L.M r v t B₀ C₀ hC (by omega) hCt hCinj ky hky)
    (fun k₀ k => neutral_hcoarse s t r v hmix hr hv hvr htvn hrt ky hky k₀ k)
    (fun k₀ n' hn => neutral_hY s t r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hkyM k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => hfixP _ q hq) β τ
    (fun k₀ q => by
      rw [hPeq']
      exact raised_returned (Pn : F⟦X⟧) (landingR L) L.M r v s B₀ hr0 hB Q β τ (ky k₀) hβ hQβ
        (fun q' hq' => by
          rw [Polynomial.coeff_coe]
          exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr B₀
            (landing_hraise L o r v hr hv B₀ hB hBX) ky hkyM k₀ q' hq') q)
    hDu hD
    (fun j k => evalOne (landingEv L s) (absAdj (cellProfile L.V).2 (jx j) (ky k) -
        absAdj (cellProfile L.V').2 (jx j) (ky k)))
    (partialField (landingGC L g)) hP0d hG0d Giw hGiw hcurW

end Whole

end SkewRibbonRecognition.Comparison
