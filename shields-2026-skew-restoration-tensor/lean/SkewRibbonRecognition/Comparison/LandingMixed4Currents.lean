-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Currents.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Currents.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Currents.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed4Flags
import SkewRibbonRecognition.Comparison.LandingMixed4Waves
import SkewRibbonRecognition.Comparison.LandingCurrents

/-!
# The keyed wave currents of the mixed landing, read in the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, `ph:one`, `ph:two`), at a mixed
finer on the grade-zero chart `(landingNeutralP, baseGPoly)`.

An outside input is an available numerator row or an available denominator column of `J`
(`OutIn`).  Its mixed fine response `F_{n,i} = [u^n] F_i` (`fineMixedF`) is read from the fine
series `fineH`: `F_{P_i} = ℓ_{i - δ}` and `F_{G_j} = -Θ_{j - δ}`.  Every premise of the keyed
mixed currents on the landing chart is discharged from the mixed flags in list form: the supports
by `mixed_hcoarse`, `mixed_hY`, `neutral_hneutral` with `mixed_hraise`, the distinct source columns
by `colVal_injective`, the wrapped row by `wrap_excluded`.  What remains is the units of the fixed
and the actual fixed block of the grade-zero alphabet and the effective current `hcur` on each
wave chart (`MixedWaveCurrents`).

* `inDer_baseGPoly`: the outside derivations of the wave-free mixed denominator.
* `mixed_outIn_kindInput`: every outside input is admissible for its kind.
* `mixed_landing_one_wave_fine`: the keyed one-wave current, `∑ A_{jk} [a ≤ k] F_{j - k + a, i} = 0`.
* `mixed_landing_two_wave_fine`: the keyed two-wave current,
  `∑ A_{jk} ([a ≤ k] ∂_{i'} F_{n,i} + [a' ≤ k] ∂_i F_{n,i'}) = 0`, `n = j - k + a + a' - M`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable {L : LandingData}

theorem inDer_baseGPoly (t : ℕ) (o : OutIn L) (n : ℕ) :
    partialField (inCoord L o) ((baseGPoly L (landingX L) t).coeff n)
      = if n = inPos L o then (if inKind L o then 0 else 1) else 0 := by
  classical
  have h0 : ∀ c : LandingCoords L, partialField c (if n = t then (1 : CoordField (LandingCoords L))
      else 0) = 0 := fun c => by
    split_ifs
    · rw [← map_one (algebraMap (MvPolynomial (LandingCoords L) ℚ)
        (CoordField (LandingCoords L))), partialField_algebraMap,
        Derivation.map_one_eq_zero, map_zero]
    · exact map_zero _
  unfold baseGPoly
  rw [coeff_add, coeff_add, map_add, map_add, coeff_X_pow, h0, zero_add]
  rcases o with p | g
  · rw [show inCoord L (.inl p) = landingPC L p from rfl,
      der_coeff_lowG t _ (fun _ h => by simp [landingPC] at h),
      der_coeff_outG _ (fun _ h => by simp [landingPC, landingGC] at h), zero_add]
    simp [inKind]
  · have h2 := der_coeff_sum_single L (Finset.univ : Finset (OutsideG L.μ.E L.μ.width))
      (landingGC L) (fun q => q.val.toNat) g (Finset.mem_univ _)
      (fun q _ h => by simpa [landingGC] using h) n
    rw [show inCoord L (.inr g) = landingGC L g from rfl,
      der_coeff_lowG t _ (fun _ h => by simp [landingGC] at h), h2, zero_add]
    simp [inPos, inKind]

/-! ### The outside inputs are admissible -/

/-- **Every outside input is admissible** for its kind at a mixed landing: a numerator row meets no
wrapped row, and a denominator column has a native column phase. -/
theorem mixed_outIn_kindInput (hM : Mates L.E L.w L.Q) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hc : L.μ.case = .d) (M r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) (i : OutIn L) :
    KindInput (inKind L i) M r v B₀ C₀ L.δ (inPos L i) := by
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hwr := L.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  obtain ⟨hB, hC, -, hBX, -, hCY, hCY1, -⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  rcases i with p | g
  · have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have hp0 : (0 : ℤ) ≤ p.val := by omega
    simp only [KindInput, inKind, inPos, Sum.elim_inl, ite_true, Int.toNat_of_nonneg hp0]
    refine ⟨by omega, by omega, fun b h => ?_⟩
    have := wrap_excluded L hM p.2 (hBX b) (by have := hB b; omega)
    exact this (by rw [h, hr])
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hg0 : (0 : ℤ) ≤ g.val := by omega
    simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false,
      Int.toNat_of_nonneg hg0]
    refine ⟨by omega, by omega, ?_⟩
    by_cases hgr : g.val < r
    · have hgY : ((g.val.toNat : ℕ) : ℤ) ∈ betaY L.μ.E := by
        rw [Int.toNat_of_nonneg hg0]; exact hg.2
      have hgt : g.val.toNat ≠ t := by
        intro h
        have := Int.toNat_of_nonneg hg0
        omega
      obtain ⟨c, hc'⟩ := hCY g.val.toNat (by omega) hgt hgY
      exact ⟨c, Or.inl hc'.symm⟩
    · obtain ⟨c, hc', hcv⟩ := hCY1 (g.val.toNat - r) (by omega) (by
        rw [show ((r + (g.val.toNat - r) : ℕ) : ℤ) = g.val by omega]; exact hg.2)
      exact ⟨c, Or.inr ⟨by omega, hcv⟩⟩

/-! ### The keyed wave currents of the mixed landing -/

section Currents

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The inverse of the wave-free mixed denominator. -/
noncomputable def mixedGinv (L : LandingData) (t : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
    PowerSeries (CoordField (LandingCoords L)))⁻¹

theorem mixedGinv_mul (t : ℕ) :
    mixedGinv L t * ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) = 1 := by
  refine PowerSeries.inv_mul_cancel _ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  exact coeff_zero_baseGPoly_ne_zero t

/-- **The effective current on every wave chart of the mixed landing**: for every pair of outside
inputs at cutoffs in `[1, M]` and every inverse of the wave denominator, the keyed array is
orthogonal to the mixed compression of the wave chart. -/
def MixedWaveCurrents (L : LandingData) (t M r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (Q : ℕ)
    (A : m → m → CoordField (LandingCoords L)) : Prop :=
  ∀ (a a' : ℕ), 1 ≤ a → a ≤ M → 1 ≤ a' → a' ≤ M → ∀ (i i' : OutIn L)
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L)))),
    Ginv * waveGK ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1 →
    ∑ j, ∑ k, waveC (A j k) * mixedEntry
      (wavePK ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
      (waveGK ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i'))
      M r v t B₀ C₀ σ jx ky Q j k = 0

/-- **The keyed two-wave current of the mixed landing, in the fine field.**  At a mixed finer, on
the grade-zero chart with the waves of `i` and `i'` inserted at cutoffs `a`, `a'`, the effective
current on the wave chart gives
`∑ A_{jk} ([a ≤ k] ∂_{i'} F_{n,i} + [a' ≤ k] ∂_i F_{n,i'}) = 0`, `n = j - k + a + a' - M`, with
`F` the mixed fine responses (`fineMixedF`) and `∂` the fine partial derivations. -/
theorem mixed_landing_two_wave_fine (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (M r v : ℕ) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ ≤ v)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (i i' : OutIn L)
    (hDu₀ : IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (mixedNeutralH L t) M r v B₀ C₀).det)
    (A : m → m → CoordField (LandingCoords L))
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * mixedEntry
      (wavePK ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
      (waveGK ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i'))
      M r v t B₀ C₀ σ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then fineMap L (partialField (inFine L i')
          (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
            ((jx j : ℤ) + a + a' - M - ky k) i)) else 0)
      + (if a' ≤ ky k then fineMap L (partialField (inFine L i)
          (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
            ((jx j : ℤ) + a + a' - M - ky k) i')) else 0)) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  have hvr : v < r := by omega
  have hDf := isUnit_fine_fixedBlock_mixed (L := L) t r _ _ hDu₀
  have hP₀ : ∀ (o : OutIn L) n, partialField (inCoord L o)
      (PowerSeries.coeff n ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))))
      = if n = inPos L o then (if inKind L o then 1 else 0) else 0 := fun o n => by
    rw [Polynomial.coeff_coe]; exact inDer_neutralP o n
  have hG₀ : ∀ (o : OutIn L) n, partialField (inCoord L o)
      (PowerSeries.coeff n ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))))
      = if n = inPos L o then (if inKind L o then 0 else 1) else 0 := fun o n => by
    rw [Polynomial.coeff_coe]; exact inDer_baseGPoly t o n
  have key : ∀ (c : OutIn L) (κ : Bool) (x n : ℤ),
      partialField (inCoord L c) (coeffZ n (Gen.mixedKindFc κ (alphabet
        ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) * mixedGinv L t))
        r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ L.δ x))
        = fineMap L (partialField (inFine L c) (coeffZ n (mixedKindF κ (alphabet (fineH L t)) r
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ L.δ x))) := by
    intro c κ x n
    rw [← fineEmb_inFine, Gen.mixedKindFc_eq]
    have e : (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) * mixedGinv L t
        = mixedNeutralH L t := rfl
    rw [e, ← mixedNeutral_alphabet_eq (L := L) t]
    exact fine_der_coeffZ_mixedKindF t r _ _ σ L.δ hDf (inFine L c) κ x n
  have h := mixed_keyed_two_wave_kind (partialField (inCoord L i)) (partialField (inCoord L i'))
    (inKind L i) (inKind L i')
    ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L)))
    ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) (mixedGinv L t) (mixedGinv_mul t)
    M r v t B₀ C₀ σ hB hC hσ hvr (by omega) hCt hlo hBinj jx ky hjx hky Q L.δ hQ a (inPos L i) a'
    (inPos L i') ha haM ha' haM'
    (mixed_outIn_kindInput hM hph hc M r v hr hv B₀ C₀ hρ hκ i)
    (mixed_outIn_kindInput hM hph hc M r v hr hv B₀ C₀ hρ hκ i')
    (colVal_injective M r v t B₀ C₀ hC (by omega) hCt hCinj ky hkyinj)
    (fun k₀ k => mixed_hcoarse t r v hr hv hvr (by omega) hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => mixed_hY t r v M hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v M Q L.δ hQ hr hv hvr B₀ (mixed_hraise hM r v hr hv B₀ hB hBX)
        ky hky k₀ q hq)
    hDu₀ hD₀ A Ginv hGinv hcur (hP₀ i) (hG₀ i) (hP₀ i') (hG₀ i')
  simp only [key] at h
  exact h

/-- **The keyed one-wave current of the mixed landing, in the fine field.**  The effective current
on the wave chart of `i` (and a second wave `i'` held at its base value) gives
`∑ A_{jk} [a ≤ k] F_{j - k + a, i} = 0`, with `F` the mixed fine responses (`fineMixedF`). -/
theorem mixed_landing_one_wave_fine (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (M r v : ℕ) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ ≤ v)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (i i' : OutIn L)
    (hDu₀ : IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (mixedNeutralH L t) M r v B₀ C₀).det)
    (A : m → m → CoordField (LandingCoords L))
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * mixedEntry
      (wavePK ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
      (waveGK ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i'))
      M r v t B₀ C₀ σ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then fineMap L
      (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
        ((jx j : ℤ) + a - ky k) i) else 0) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  have hvr : v < r := by omega
  have hDf := isUnit_fine_fixedBlock_mixed (L := L) t r _ _ hDu₀
  have hP₀ : ∀ (o : OutIn L) n, partialField (inCoord L o)
      (PowerSeries.coeff n ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))))
      = if n = inPos L o then (if inKind L o then 1 else 0) else 0 := fun o n => by
    rw [Polynomial.coeff_coe]; exact inDer_neutralP o n
  have hG₀ : ∀ (o : OutIn L) n, partialField (inCoord L o)
      (PowerSeries.coeff n ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))))
      = if n = inPos L o then (if inKind L o then 0 else 1) else 0 := fun o n => by
    rw [Polynomial.coeff_coe]; exact inDer_baseGPoly t o n
  have key : ∀ (κ : Bool) (x n : ℤ),
      coeffZ n (Gen.mixedKindFc κ (alphabet
        ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) * mixedGinv L t))
        r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ L.δ x)
        = fineMap L (coeffZ n (mixedKindF κ (alphabet (fineH L t)) r
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ L.δ x)) := by
    intro κ x n
    rw [Gen.mixedKindFc_eq]
    have e : (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) * mixedGinv L t
        = mixedNeutralH L t := rfl
    rw [e, ← mixedNeutral_alphabet_eq (L := L) t]
    exact fine_coeffZ_mixedKindF t r _ _ σ L.δ hDf κ x n
  have h := mixed_keyed_one_wave_kind (partialField (inCoord L i)) (inKind L i) (inKind L i')
    ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L)))
    ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) (mixedGinv L t) (mixedGinv_mul t)
    M r v t B₀ C₀ σ hB hC hσ hvr (by omega) hCt hlo hBinj jx ky hjx hky Q L.δ hQ a (inPos L i) a'
    (inPos L i') ha haM ha' haM'
    (mixed_outIn_kindInput hM hph hc M r v hr hv B₀ C₀ hρ hκ i)
    (mixed_outIn_kindInput hM hph hc M r v hr hv B₀ C₀ hρ hκ i')
    (colVal_injective M r v t B₀ C₀ hC (by omega) hCt hCinj ky hkyinj)
    (fun k₀ k => mixed_hcoarse t r v hr hv hvr (by omega) hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => mixed_hY t r v M hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v M Q L.δ hQ hr hv hvr B₀ (mixed_hraise hM r v hr hv B₀ hB hBX)
        ky hky k₀ q hq)
    hDu₀ hD₀ A Ginv hGinv hcur (hP₀ i) (hG₀ i)
  simp only [key] at h
  exact h

end Currents

end SkewRibbonRecognition.Comparison
