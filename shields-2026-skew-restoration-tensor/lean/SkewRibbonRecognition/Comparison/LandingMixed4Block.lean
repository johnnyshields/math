-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Block.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Block.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Block.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed4Currents
import SkewRibbonRecognition.Comparison.LandingFiniteBlock
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock
import SkewRibbonRecognition.Comparison.LandingMixedKeyed

/-!
# The finite block at a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:killing`), at a mixed finer on the
grade-zero chart, in its fine field.

With the effective current on every wave chart (`MixedWaveCurrents`), `mixed_landing_one_wave_fine`
and `mixed_landing_two_wave_fine` are the inputs `hone` and `htwo` of `finite_block_of_keyed`
(`mixed_finite_block`), whose conclusion is `ph:killing` for the mixed fine responses `F_{n,i}`
(`fineMixedF`): `F_M = 0`, `∂_x F_n = 0` for `2 ≤ n < M`, and `F_1 = A x + b` with `A` skew and
outside constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **`ph:killing` at a mixed landing.**  The keyed coarse array `Δ𝒜(j, k)` is the evaluation
at the returned coordinates of coarse polynomials over the fine field, weighted homogeneous of
weight `e (j - k)` with `e` injective on the distances, vanishing at negative rows, at columns
beyond `M`, and off the source flags `jx`, `ky` (with all rows positive).  At the distance `d` of
`ph:first-grade`, and with the effective current on every wave chart, the fine responses
`F_{n, i}` satisfy `ph:killing`. -/
theorem mixed_finite_block (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (M r v : ℕ) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ ≤ v)
    (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ)
    (hjxi : Function.Injective jx) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (hkyinj : Function.Injective ky) (Q : ℕ)
    (hQ : (Q : ℤ) = M * r + L.δ)
    {W : Type*} [AddCommMonoid W] (w : ↥(Set.range (fineEmb L))ᶜ → W) (e : ℤ → W)
    (he : Set.InjOn e (boxDist M))
    (Ac : ℤ → ℤ → MvPolynomial ↥(Set.range (fineEmb L))ᶜ (CoordField (FineCoords L)))
    (hA : ∀ j k, MvPolynomial.IsWeightedHomogeneous w (Ac j k) (e (j - k)))
    (hA0 : ∀ j k, j < 0 → Ac j k = 0) (hAN : ∀ j k, (M : ℤ) < k → Ac j k = 0)
    (hAflag : ∀ j k, (∀ j', (jx j' : ℤ) ≠ j) ∨ (∀ k', (ky k' : ℤ) ≠ k) → Ac j k = 0)
    (d : ℤ) (hdT : d ∈ boxDist M) (hd : M - d ≤ d) (ha₀ : 1 ≤ M - d)
    (hC1 : keyedPrefix Ac M 1 d = keyedPrefix Ac M (M - d) d)
    (hC0 : letI := fineAlgebra L
      MvPolynomial.aeval (fun j : ↥(Set.range (fineEmb L))ᶜ =>
        (coordElt (j : LandingCoords L) : CoordField (LandingCoords L)))
        (keyedPrefix Ac M (M - d) d) ≠ 0)
    (hCvan : ∀ a, M - d < a → keyedPrefix Ac M a d = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (mixedNeutralH L t) M r v B₀ C₀).det)
    (hcur : letI := fineAlgebra L
      MixedWaveCurrents L t M r v B₀ C₀ σ jx ky Q (fun j k =>
        MvPolynomial.aeval (fun j : ↥(Set.range (fineEmb L))ᶜ =>
          (coordElt (j : LandingCoords L) : CoordField (LandingCoords L))) (Ac (jx j) (ky k)))) :
    (∀ i, fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ M i = 0) ∧
      (∀ n : ℤ, 2 ≤ n → n < M → ∀ i j, partialField (inFine L j)
        (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ n i) = 0) ∧
      (∀ i j, partialField (inFine L j)
          (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ 1 i)
        = -partialField (inFine L i)
          (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ 1 j)) ∧
      (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
        (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ 1 i)) = 0) ∧
      (∀ i k, partialField (inFine L k)
        (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ 1 i -
          ∑ j, partialField (inFine L j)
            (fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ 1 i) *
              coordElt (inFine L j)) = 0) := by
  classical
  let _ := fineAlgebra L
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  set F : ℤ → OutIn L → CoordField (FineCoords L) := fun n i =>
    fineMixedF L t r L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ n i with hF
  set der : OutIn L → Derivation ℚ (CoordField (FineCoords L)) (CoordField (FineCoords L)) :=
    fun i => partialField (inFine L i)
  set xo : OutIn L → CoordField (FineCoords L) := fun i => coordElt (inFine L i)
  have halg : ∀ y, algebraMap (CoordField (FineCoords L)) (CoordField (LandingCoords L)) y
      = fineMap L y := fun _ => rfl
  set x : ↥(Set.range (fineEmb L))ᶜ → CoordField (LandingCoords L) :=
    fun j => coordElt (j : LandingCoords L)
  have hNb : ∀ j, ((jx j : ℕ) : ℤ) ≤ (M : ℤ) := fun j => by exact_mod_cast hjx j
  have hNk : ∀ k, ((ky k : ℕ) : ℤ) ≤ (M : ℤ) := fun k => by have := hky k; omega
  have key := finite_block_of_keyed der xo (fun i j => outDer_coord i j)
    (fun i j f => partialField_comm _ _ f) (returned_independent L) w e M he Ac hA hA0 hAN
    d hdT hd ha₀ hC1 hC0 hCvan F ?_ ?_
  · exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2.1⟩
  · intro i
    -- `ph:one` at the cutoff `a₀ = M - d`
    have ha₀M : (M - d).toNat ≤ M := by omega
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ _ (mixedGinv_mul (L := L) t)
      (inKind L i) (inKind L i) ((M - (M - d).toNat) * r + inPos L i)
      ((M - (M - d).toNat) * r + inPos L i)
    have h := mixed_landing_one_wave_fine hM hc hph M r v hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo
      jx ky hjx hky hkyinj Q hQ (M - d).toNat (M - d).toNat (by omega) ha₀M (by omega) ha₀M i i
      hDu₀ hD₀ _ Ginv hGinv (hcur _ _ (by omega) ha₀M (by omega) ha₀M i i Ginv hGinv)
    rw [← sum_reindex_box jx ky hjxi hkyinj M hNb hNk _ (fun j k hjk => by
      rw [hAflag j k hjk, map_zero, zero_mul])]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hc' : ((M - d).toNat : ℤ) = M - d := by omega
    by_cases hk : (M - d).toNat ≤ ky k
    · rw [ite_eq_left (by omega), ite_eq_left hk, halg]
      congr 2
      rw [hc']; ring
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  · intro a b h1 h2 h3 h4 i i'
    -- `ph:two` at the cutoffs `a`, `b`
    have haM : a.toNat ≤ M := by omega
    have hbM : b.toNat ≤ M := by omega
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ _ (mixedGinv_mul (L := L) t)
      (inKind L i) (inKind L i') ((M - a.toNat) * r + inPos L i)
      ((M - b.toNat) * r + inPos L i')
    have h := mixed_landing_two_wave_fine hM hc hph M r v hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo
      jx ky hjx hky hkyinj Q hQ a.toNat b.toNat (by omega) haM (by omega) hbM i i' hDu₀ hD₀ _
      Ginv hGinv
      (hcur _ _ (by omega) haM (by omega) hbM i i' Ginv hGinv)
    rw [← sum_reindex_box jx ky hjxi hkyinj M hNb hNk _ (fun j k hjk => by
      rw [hAflag j k hjk, map_zero, zero_mul])]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have ha' : (a.toNat : ℤ) = a := by omega
    have hb' : (b.toNat : ℤ) = b := by omega
    have hn : ((jx j : ℕ) : ℤ) - (ky k : ℕ) + a + b - M
        = (jx j : ℤ) + (a.toNat : ℕ) + (b.toNat : ℕ) - M - (ky k : ℕ) := by
      rw [ha', hb']; ring
    congr 1
    · by_cases hk : a.toNat ≤ ky k
      · rw [ite_eq_left (by omega), ite_eq_left hk, halg, hn]
      · rw [ite_eq_right (by omega), ite_eq_right hk]
    · by_cases hk : b.toNat ≤ ky k
      · rw [ite_eq_left (by omega), ite_eq_left hk, halg, hn]
      · rw [ite_eq_right (by omega), ite_eq_right hk]


/-! ### The finite block at the native lists of a mixed landing -/

section Native

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgM4 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

noncomputable local instance fineAlgM4 (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

variable {s t : ℕ}

/-- **The effective current on every wave chart of the mixed landing**, at the keyed array of the
grade `μ`: the one input of `ph:finite-block` that is not derived. -/
def LandingMixedWaveCurrents (L : LandingData) (s t μ : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  MixedWaveCurrents L t L.M L.μ.period.toNat L.μ.width (natRows L) (natColsMix L s t) σ
    (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (landingQ L)
    (fun j k => MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
      CoordField (LandingCoords L))) (keyedArrayMix L s μ ((j.val + 1 : ℕ) : ℤ) ((k.val : ℕ) : ℤ)))

/-- **`ph:killing` at the native lists of a mixed landing.** -/
theorem finiteBlock_mixed_landing (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (mixedNeutralH L t) L.M L.μ.period.toNat L.μ.width (natRows L)
      (natColsMix L s t)).det)
    (hcur : LandingMixedWaveCurrents L s t μ σ) :
    (∀ i, fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
      (fun c => (natColsMix L s t c : ℤ)) σ L.M i = 0) ∧
    (∀ n : ℤ, 2 ≤ n → n < L.M → ∀ i j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natColsMix L s t c : ℤ)) σ n i) = 0) ∧
    (∀ i j, partialField (inFine L j)
        (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natColsMix L s t c : ℤ)) σ 1 i)
      = -partialField (inFine L i)
        (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natColsMix L s t c : ℤ)) σ 1 j)) ∧
    (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natColsMix L s t c : ℤ)) σ 1 i)) = 0) ∧
    (∀ i k, partialField (inFine L k)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natColsMix L s t c : ℤ)) σ 1 i -
        ∑ j, partialField (inFine L j)
          (fineMixedF L t L.μ.period.toNat L.δ (fun b => (natRows L b : ℤ))
            (fun c => (natColsMix L s t c : ℤ)) σ 1 i) * coordElt (inFine L j)) = 0) := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨d, hdT, hd, ha₀, hC1, hC0, hCvan⟩ := keyedMix_first_grade L s μ hμ hfirst
  have nl := mixedListFacts hc hph
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hσs : ((natColsMix L s t σ : ℕ) : ℤ) = s := (nl.hC σ).trans hσ
  have hσv : natColsMix L s t σ ≤ L.μ.width := by omega
  have hM3 : (3 : ℕ) ≤ L.M := L.span_ge
  refine mixed_finite_block hM hc hph L.M L.μ.period.toNat L.μ.width hrz.symm.symm rfl
    (natRows L) (natColsMix L s t) σ hσv nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega) (fun j => by omega)
    (fun k => by have := k.2; omega) (fun a b h => Fin.ext h) (landingQ L) landingQ_cast
    (retWeight L) (arrayWeight L) ?_ (keyedArrayMix L s μ) (keyedArrayMix_weighted L s μ)
    (fun j k hj => keyedArrayMix_neg L s μ j k hj) (fun j k hk => keyedArrayMix_big L s μ j k hk)
    ?_ d hdT hd ha₀ hC1 hC0 hCvan hDu₀ hD₀ hcur
  · intro a ha b hb h
    simp only [arrayWeight] at h
    omega
  · intro j k h
    refine keyedArrayMix_flags L s μ j k ?_
    rcases h with h | h
    · by_contra hn
      push_neg at hn
      obtain ⟨h1, h2, -, -⟩ := hn
      exact h ⟨(j - 1).toNat, by omega⟩ (by simp; omega)
    · by_contra hn
      push_neg at hn
      obtain ⟨-, -, h1, h2⟩ := hn
      exact h ⟨k.toNat, by omega⟩ (by simp; omega)

end Native

end SkewRibbonRecognition.Comparison
