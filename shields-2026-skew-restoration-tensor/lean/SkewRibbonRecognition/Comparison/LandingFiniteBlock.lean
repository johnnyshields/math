-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFiniteBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFiniteBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFiniteBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingCurrents
import SkewRibbonRecognition.Comparison.Crossing
import SkewRibbonRecognition.Comparison.KillingStep

/-!
# The finite block at an ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:killing`), at an ordinary finer on
the grade-zero chart, in its fine field.

The keyed coarse array is indexed on the actual source by its coarse rows `jx` and columns `ky`;
`sum_reindex_box` reads a sum over the source as a sum over the box `[0, N]²` for an array vanishing
off the present flags.  The outside inputs `OutIn` carry the fine partial derivations and the fine
coordinates (`outDer_coord`), and the returned coordinates are independent over the fine field
(`returned_independent`).  With the effective current on every wave chart, `landing_one_wave_fine`
and `landing_two_wave_fine` are the inputs `hone` and `htwo` of `finite_block_of_keyed`
(`landing_finite_block`), whose conclusion is `ph:killing`:
`F_M = 0`, `∂_x F_n = 0` for `2 ≤ n < M`, and `F_1 = A x + b` with `A` skew and outside constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- **A sum over the source is a sum over the box.**  For injective coarse row and column
labels inside `[0, N]` and an array vanishing at every point of the box that is not a pair of
labels, the sum over the labels is the sum over the box. -/
theorem sum_reindex_box {R : Type*} [AddCommMonoid R] {m : Type*} [Fintype m]
    (jx ky : m → ℕ) (hjxi : Function.Injective jx) (hkyi : Function.Injective ky) (N : ℤ)
    (hjx : ∀ j, (jx j : ℤ) ≤ N) (hky : ∀ k, (ky k : ℤ) ≤ N) (B : ℤ → ℤ → R)
    (hB : ∀ j k, (∀ j', (jx j' : ℤ) ≠ j) ∨ (∀ k', (ky k' : ℤ) ≠ k) → B j k = 0) :
    ∑ j, ∑ k, B (jx j) (ky k) = ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, B j k := by
  classical
  have hrow : ∀ j : ℤ, ∑ k ∈ Finset.Icc 0 N, B j k = ∑ k, B j (ky k) := by
    intro j
    rw [← Finset.sum_image (s := Finset.univ) (g := fun k => (ky k : ℤ)) (f := B j)
      (fun a _ b _ h => hkyi (by simpa using h))]
    refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Icc.mpr ⟨by positivity, hky k⟩
    · exact hB j y (Or.inr fun k' h => hy (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, h⟩))
  simp only [hrow]
  rw [← Finset.sum_image (s := Finset.univ) (g := fun j => (jx j : ℤ))
    (f := fun j => ∑ k, B j (ky k)) (fun a _ b _ h => hjxi (by simpa using h))]
  refine Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨by positivity, hjx j⟩
  · exact Finset.sum_eq_zero fun k _ =>
      hB y _ (Or.inl fun j' h => hy (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h⟩))

variable {L : LandingData}

theorem inFine_injective : Function.Injective (inFine L) := by
  rintro (p | g) (p' | g') h <;> simp_all [inFine]

/-- The fine partial derivations at the outside inputs, on the fine coordinates. -/
theorem outDer_coord (i j : OutIn L) :
    partialField (inFine L i) (coordElt (inFine L j) : CoordField (FineCoords L))
      = if i = j then 1 else 0 := by
  classical
  rw [partialField_coordElt]
  exact if_congr ⟨fun h => inFine_injective h, fun h => h ▸ rfl⟩ rfl rfl

/-- **The effective current on every wave chart of the landing**: for every pair of outside inputs
at cutoffs in `[1, M]` and every inverse of the wave denominator, the keyed array is orthogonal to
the compression of the wave chart. -/
def WaveCurrents (s t s₀ M r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) {m : Type*} [Fintype m]
    (jx ky : m → ℕ) (Q : ℕ) (A : m → m → CoordField (LandingCoords L)) : Prop :=
  ∀ (a a' : ℕ), 1 ≤ a → a ≤ M → 1 ≤ a' → a' ≤ M → ∀ (i i' : OutIn L)
    (Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L)))),
    Ginv * waveGK ((landingBaseG L s₀ t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
        ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') = 1 →
    ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (inKind L i) (inKind L i')
          ((M - a) * r + inPos L i) ((M - a') * r + inPos L i') * Ginv)
        M r v s t B₀ C₀ jx ky Q j k = 0

/-- **`ph:killing` at an ordinary landing.**  The keyed coarse array `Δ𝒜(j, k)` is the evaluation
at the returned coordinates of coarse polynomials over the fine field, weighted homogeneous of
weight `e (j - k)` with `e` injective on the distances, vanishing at negative rows, at columns
beyond `M`, and off the source flags `jx`, `ky` (with all rows positive).  At the distance `d` of
`ph:first-grade`, and with the effective current on every wave chart, the fine responses
`F_{n, i}` satisfy `ph:killing`. -/
theorem landing_finite_block (o : OriginalMark L) {s t : ℕ} (hph : L.μ.HasPhases s t)
    (hc : L.μ.case = .a) (s₀ M r v : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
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
      WaveCurrents (L := L) s t s₀ M r v B₀ C₀ jx ky Q (fun j k =>
        MvPolynomial.aeval (fun j : ↥(Set.range (fineEmb L))ᶜ =>
          (coordElt (j : LandingCoords L) : CoordField (LandingCoords L))) (Ac (jx j) (ky k)))) :
    (∀ i, fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) M i = 0) ∧
      (∀ n : ℤ, 2 ≤ n → n < M → ∀ i j, partialField (inFine L j)
        (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n i) = 0) ∧
      (∀ i j, partialField (inFine L j)
          (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i)
        = -partialField (inFine L i)
          (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 j)) ∧
      (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
        (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i)) = 0) ∧
      (∀ i k, partialField (inFine L k)
        (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i -
          ∑ j, partialField (inFine L j)
            (fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 i) *
              coordElt (inFine L j)) = 0) := by
  classical
  let _ := fineAlgebra L
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  set F : ℤ → OutIn L → CoordField (FineCoords L) := fun n i =>
    fineF L t r s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n i with hF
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
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ _ (landingBaseGinv_mul (L := L) s₀ t)
      (inKind L i) (inKind L i) ((M - (M - d).toNat) * r + inPos L i)
      ((M - (M - d).toNat) * r + inPos L i)
    have h := landing_one_wave_fine o hph hc s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo jx ky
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
    obtain ⟨Ginv, hGinv⟩ := exists_waveGK_inv _ _ (landingBaseGinv_mul (L := L) s₀ t)
      (inKind L i) (inKind L i') ((M - a.toNat) * r + inPos L i)
      ((M - b.toNat) * r + inPos L i')
    have h := landing_two_wave_fine o hph hc s₀ M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo jx ky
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

end SkewRibbonRecognition.Comparison
