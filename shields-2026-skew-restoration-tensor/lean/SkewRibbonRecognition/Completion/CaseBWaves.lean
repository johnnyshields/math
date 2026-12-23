-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBWaves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBWaves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBWaves.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBKindInput

/-!
# The keyed one- and two-wave currents of a case-(b) landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:one`, `ph:two`.  Source:
`landing_two_wave_fine` and `landing_one_wave_fine` of `Comparison/LandingCurrents.lean`.  The
case-(a) phase pair `(s, t)` of those statements is read here as `(t, s)` of the case-(b) phases:
case `(b)` has `Y_J(s) = 1`, `X_J(t) = 0` (`ordinaryB_slots`), the erased column is `s` and no row is
`t`, so the abstract hypotheses of the keyed-wave lemmas (`C₀ c ≠ ·`, `B₀ b ≠ ·`, `r + · ∉ Y_J`)
are the flags of `ordinaryB_flags_of_lists`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

section CurrentsB

variable {L : LandingData} {m : Type*} [Fintype m]

theorem landing_two_wave_fineB (o : OriginalMark L) {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .b) (s₀ M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (i i' : OutIn L) (A : m → m → CoordField (LandingCoords L))
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((landingBaseG L s₀ s : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK ((landingNeutralP L : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
        M r v t s B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then fineMap L (partialField (inFine L i')
          (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            ((jx j : ℤ) + a + a' - M - ky k) i)) else 0)
      + (if a' ≤ ky k then fineMap L (partialField (inFine L i)
          (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            ((jx j : ℤ) + a + a' - M - ky k) i')) else 0)) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0', htv'⟩ := ordinaryB_phases hl hc hph hW
  have hs0 : (0 : ℤ) ≤ (t : ℤ) := by omega
  have hsw : t ≤ L.μ.width := by omega
  have ht0 : (0 : ℤ) ≤ (s : ℤ) := by omega
  have htw : s ≤ L.μ.width := by omega
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinaryB_flags_of_lists hl hc hph hW hr hv B₀ C₀ hρ hκ
  obtain ⟨hDu₀, hD₀⟩ := ordinaryB_fixed_units hc hph hW s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hvr : v < r := by omega
  have hDf := isUnit_fine_fixedBlock L s₀ s r hmix _ _ hDu₀
  have key : ∀ (c : OutIn L) (κ : Bool) (x n : ℤ),
      partialField (inCoord L c) (coeffZ n (kindF κ (alphabet ((landingNeutralP L :
        PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ s)) r t L.δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x))
        = fineMap L (partialField (inFine L c) (coeffZ n (kindF κ (alphabet (fineH L s)) r t
          L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x))) := by
    intro c κ x n
    rw [← fineEmb_inFine]
    exact fine_der_coeffZ_kindF s₀ s r hmix _ _ _ _ hDf _ κ x n
  have hoff : ∀ (c : OutIn L) (a'' : ℕ) k₀ (q : FixIdx M v B₀),
      ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 → inKind L c = true →
        q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a'') * r + inPos L c := by
    intro c a'' k₀ q hq hk
    rcases c with p | g
    · exact neutral_hoff r v M a'' hr hv hvr B₀ hB hBX hBX1 ky k₀ p q hq
    · simp [inKind] at hk
  have h := base_keyed_two_wave_kind (partialField (inCoord L i)) (partialField (inCoord L i'))
    (inKind L i) (inKind L i') _ _ _ (landingBaseGinv_mul (L := L) s₀ s) M r v t s B₀ C₀ hB hC
    (by omega) hvr (by omega) hCt hlo hBinj hsB jx ky hjx hky Q L.δ hQ a (inPos L i) a'
    (inPos L i') ha haM ha' haM'
    (outIn_kindInputB o hph hW hc M r v hr hv B₀ C₀ hρ hκ i)
    (outIn_kindInputB o hph hW hc M r v hr hv B₀ C₀ hρ hκ i')
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_neutralP i n)
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_baseG s₀ s hmix i n)
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_neutralP i' n)
    (fun n => by rw [Polynomial.coeff_coe]; exact inDer_baseG s₀ s hmix i' n)
    (colVal_injective M r v s B₀ C₀ hC (by omega) hCt hCinj ky hkyinj)
    (fun k₀ k => neutral_hcoarse s₀ s r v hmix hr hv hvr (by omega) hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => neutral_hY s₀ s r v M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]; exact neutral_hnull r v M hr hv hvr B₀ hB hBX hBX1 ky k₀ q hq)
    (fun k₀ q hq => ⟨hoff i a k₀ q hq, hoff i' a' k₀ q hq⟩)
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v M Q L.δ hQ hr hv hvr B₀
        (landing_hraise L o r v hr hv B₀ hB hBX) ky hky k₀ q hq)
    hDu₀ hD₀ A Ginv hGinv hcur
  simp only [key] at h
  exact h

/-- **The keyed one-wave current of the landing, in the fine field.**  At an ordinary finer, on the
grade-zero chart with the wave of `i` inserted at cutoff `a` (and a second wave `i'` at `a'`, held
at its base value), the effective current `hcur` on the wave chart gives
`∑ A_{jk} [a ≤ k] F_{j - k + a, i} = 0`, with `F` the fine responses (`fineF`). -/
theorem landing_one_wave_fineB (o : OriginalMark L) {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .b) (s₀ M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ) (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (i i' : OutIn L) (A : m → m → CoordField (LandingCoords L))
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))))
    (hGinv : Ginv * waveGK ((landingBaseG L s₀ s : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK ((landingNeutralP L : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
        M r v t s B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then fineMap L
      (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) ((jx j : ℤ) + a - ky k) i)
        else 0) = 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0', htv'⟩ := ordinaryB_phases hl hc hph hW
  have hs0 : (0 : ℤ) ≤ (t : ℤ) := by omega
  have hsw : t ≤ L.μ.width := by omega
  have ht0 : (0 : ℤ) ≤ (s : ℤ) := by omega
  have htw : s ≤ L.μ.width := by omega
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinaryB_flags_of_lists hl hc hph hW hr hv B₀ C₀ hρ hκ
  obtain ⟨hDu₀, hD₀⟩ := ordinaryB_fixed_units hc hph hW s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hvr : v < r := by omega
  have hDf := isUnit_fine_fixedBlock L s₀ s r hmix _ _ hDu₀
  have key : ∀ (κ : Bool) (x n : ℤ),
      coeffZ n (kindF κ (alphabet ((landingNeutralP L :
        PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ s)) r t L.δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x)
        = fineMap L (coeffZ n (kindF κ (alphabet (fineH L s)) r t
          L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) x)) := fun κ x n =>
    fine_coeffZ_kindF s₀ s r hmix _ _ _ _ hDf κ x n
  have hoff : ∀ (c : OutIn L) (a'' : ℕ) k₀ (q : FixIdx M v B₀),
      ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2 → inKind L c = true →
        q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a'') * r + inPos L c := by
    intro c a'' k₀ q hq hk
    rcases c with p | g
    · exact neutral_hoff r v M a'' hr hv hvr B₀ hB hBX hBX1 ky k₀ p q hq
    · simp [inKind] at hk
  have h := base_keyed_one_wave_kind
    (inKind L i) (inKind L i') _ _ _ (landingBaseGinv_mul (L := L) s₀ s) M r v t s B₀ C₀ hB hC
    (by omega) hvr (by omega) hCt hlo hBinj hsB jx ky hjx hjx1 hky Q L.δ hQ a (inPos L i) a'
    (inPos L i') ha haM ha' haM'
    (outIn_kindInputB o hph hW hc M r v hr hv B₀ C₀ hρ hκ i)
    (outIn_kindInputB o hph hW hc M r v hr hv B₀ C₀ hρ hκ i')
    (colVal_injective M r v s B₀ C₀ hC (by omega) hCt hCinj ky hkyinj)
    (fun k₀ k => neutral_hcoarse s₀ s r v hmix hr hv hvr (by omega) hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => neutral_hY s₀ s r v M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]; exact neutral_hnull r v M hr hv hvr B₀ hB hBX hBX1 ky k₀ q hq)
    (fun k₀ q hq => ⟨hoff i a k₀ q hq, hoff i' a' k₀ q hq⟩)
    (fun k₀ q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v M Q L.δ hQ hr hv hvr B₀
        (landing_hraise L o r v hr hv B₀ hB hBX) ky hky k₀ q hq)
    hDu₀ hD₀ A Ginv hGinv hcur
  simp only [key] at h
  exact h

end CurrentsB

end SkewRibbonRecognition.Comparison
