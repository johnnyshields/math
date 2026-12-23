-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBFiniteBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBFiniteBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBFiniteBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBWaves
import SkewRibbonRecognition.Comparison.LandingFiniteBlock

/-!
# `ph:killing` at the native lists of a case-(b) landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:killing`.  Source: `landing_finite_block`
of `Comparison/LandingFiniteBlock.lean`, with the case-(a) phase pair `(s, t)` read as `(t, s)` of the
case-(b) phases (see `CaseBWaves`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial

section FiniteBlockB

variable {L : LandingData}

theorem landing_finite_blockB (o : OriginalMark L) {s t : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .b) (s₀ M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) {m : Type*} [Fintype m] (jx ky : m → ℕ)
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
    (hcur : letI := fineAlgebra L
      WaveCurrents (L := L) t s s₀ M r v B₀ C₀ jx ky Q (fun j k =>
        MvPolynomial.aeval (fun j : ↥(Set.range (fineEmb L))ᶜ =>
          (coordElt (j : LandingCoords L) : CoordField (LandingCoords L))) (Ac (jx j) (ky k)))) :
    (∀ i, fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) M i = 0) ∧
      (∀ n : ℤ, 2 ≤ n → n < M → ∀ i j, partialField (inFine L j)
        (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n i) = 0) ∧
      (∀ i j, partialField (inFine L j)
          (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i)
        = -partialField (inFine L i)
          (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 j)) ∧
      (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
        (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i)) = 0) ∧
      (∀ i k, partialField (inFine L k)
        (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i -
          ∑ j, partialField (inFine L j)
            (fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i) *
              coordElt (inFine L j)) = 0) := by
  classical
  let _ := fineAlgebra L
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  set F : ℤ → OutIn L → CoordField (FineCoords L) := fun n i =>
    fineF L s r t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n i with hF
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
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ _ (landingBaseGinv_mul (L := L) s₀ s)
      (inKind L i) (inKind L i) ((M - (M - d).toNat) * r + inPos L i)
      ((M - (M - d).toNat) * r + inPos L i)
    have h := landing_one_wave_fineB o hph hW hc s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo jx ky
      hjx hjx1 hky hkyinj Q hQ (M - d).toNat (M - d).toNat (by omega) ha₀M (by omega) ha₀M i i
      _ Ginv hGinv (hcur _ _ (by omega) ha₀M (by omega) ha₀M i i Ginv hGinv)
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
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ _ (landingBaseGinv_mul (L := L) s₀ s)
      (inKind L i) (inKind L i') ((M - a.toNat) * r + inPos L i)
      ((M - b.toNat) * r + inPos L i')
    have h := landing_two_wave_fineB o hph hW hc s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo jx ky
      hjx hky hkyinj Q hQ a.toNat b.toNat (by omega) haM (by omega) hbM i i' _ Ginv hGinv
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

end FiniteBlockB

end SkewRibbonRecognition.Comparison
