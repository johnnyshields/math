/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleChildStencil

/-!
# Zero ends from equal windows

At the end of a run the neighboring band has true cuts on both sides in the actual profile and
in the reference.  If the two windows carry the same flags (the same labels `J`, rows `r` and
columns `s` of the window), the two window sub-inverses coincide, and if the gauges agree on the
window (equal initial coefficients below its width) the two normalized bands are equal.  This is the
zero boundary value of the run energy at an end whose neighbor is known one-sidedly, or is a native
seed: no spectator tests enter, only the two cuts.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- The window gauge of a Toeplitz gauge depends only on its first `len` coefficients. -/
theorem regularWindowGauge_toeplitz {K : Type*} [CommRing K] {N start len : ℕ}
    (hw : start + len ≤ N) (G : (Matrix (Fin N) (Fin N) K)ˣ)
    (hlower : (↑G : Matrix (Fin N) (Fin N) K).IsLowerTriangular) (g : ℕ → K)
    (hG : (G : Matrix (Fin N) (Fin N) K) = Shields.toeplitzLower g N) :
    (regularWindowGauge hw G hlower : Matrix (Fin len) (Fin len) K) =
      Shields.toeplitzLower g len := by
  change (G : Matrix (Fin N) (Fin N) K).submatrix (strideWindow hw) (strideWindow hw) = _
  apply Matrix.ext
  intro i j
  rw [hG]
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if start + j.val ≤ start + i.val then g (start + i.val - (start + j.val)) else 0) = _
  have hle : start + j.val ≤ start + i.val ↔ j.val ≤ i.val := by omega
  have hsub : start + i.val - (start + j.val) = i.val - j.val := by omega
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left (hle.mpr h), ite_eq_left h, hsub]
  · rw [ite_eq_right (fun hh => h (hle.mp hh)), ite_eq_right h]

/-- **Equal windows have equal bands.**  Two windows on the same labels with the same window gauge
have the same normalized band, with no test on the input. -/
theorem window_bands_eq_of_same_labels
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {N M d : ℕ} {I I₀ J : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq J]
    (r s : J ↪ Fin (d + 1))
    (W : ResidueChildWindow c N (d + 1) I J r s)
    (U : ResidueChildWindow c M (d + 1) I₀ J r s)
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (g gref : ℕ → OtherField c.top)
    (hg : (G : Matrix (Fin N) (Fin N) (OtherField c.top)) = Shields.toeplitzLower g N)
    (hgref : (Gref : Matrix (Fin M) (Fin M) (OtherField c.top)) =
      Shields.toeplitzLower gref M)
    (hprefix : ∀ k < d + 1, g k = gref k) :
    (normalizedInverse G W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse Gref U.negative).submatrix (strideWindow U.fits) (strideWindow U.fits) := by
  let H := (residuePhysicalRawMatrix c (d + 1)).submatrix r s
  have hA : H * W.childInverse = 1 := W.child_receipt.1
  have hA' : W.childInverse * H = 1 := W.child_receipt.2.1
  have href : H * U.childInverse = 1 := U.child_receipt.1
  have hSame : W.childInverse = U.childInverse := by
    calc
      _ = W.childInverse * (H * U.childInverse) := by rw [href, Matrix.mul_one]
      _ = (W.childInverse * H) * U.childInverse := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hA', Matrix.one_mul]
  have hgauge : regularWindowGauge W.fits G hG = regularWindowGauge U.fits Gref hR := by
    apply Units.ext
    rw [regularWindowGauge_toeplitz W.fits G hG g hg,
      regularWindowGauge_toeplitz U.fits Gref hR gref hgref]
    apply Matrix.ext
    intro i j
    simp only [Shields.toeplitzLower_apply]
    split_ifs with h
    · exact hprefix _ ((Nat.sub_le _ _).trans_lt i.isLt)
    · rfl
  rw [normalized_regular_window W.fits G W.negative hG W.negative_cuts.1 W.negative_cuts.2,
    normalized_regular_window U.fits Gref U.negative hR U.negative_cuts.1 U.negative_cuts.2,
    W.child_receipt.2.2, U.child_receipt.2.2, hSame, hgauge]


/-- Below one period the grid factor is trivial. -/
theorem convCoeff_grid_prefix {K : Type*} [CommRing K] {p : ℕ} (g₀ a : ℕ → K) (ha : a 0 = 1)
    (hag : NativeGridSupported p a) {k : ℕ} (hk : k < p) :
    Shields.convCoeff g₀ a k = g₀ k := by
  unfold Shields.convCoeff
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
  · rw [ha, mul_one, Nat.sub_zero]
  · intro m hm hm0
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hag m (fun hd => by
      obtain ⟨t, ht⟩ := hd
      rcases t with _ | t
      · omega
      · have : p * (t + 1) ≥ p := by nlinarith
        omega), mul_zero]

/-- **Zero end of a low band, from the profiles.**  A window of width `d + 1 ≤ p` with true cuts in
the actual profile and in the reference, on the same labels, has the same normalized band: the
coframes of both profiles equal the native probe below one period. -/
theorem low_band_eq_of_profiles
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {n nx d p : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Q : CornerGluing.Profile n) (Paux : CornerGluing.Profile nx)
    (r s : J ↪ Fin (d + 1))
    (W : ResidueChildWindow c ((Q.topVar : ℕ) + 1) (d + 1) (Fin n) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J r s)
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Q))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Q))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    {I' C' : Finset ℕ} {M₁ M₂ : ℕ} (hp : 0 < p) (hI : ∀ i ∈ I', i < p)
    (hC : ∀ c' ∈ C', 1 ≤ c' ∧ c' < p) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hM₁p : M₁ * p ≤ (Q.topVar : ℕ) + 1) (hM₂p : M₂ * p ≤ (Paux.topVar : ℕ) + 1)
    (hdp : d + 1 ≤ p) (hd₁ : p ≤ M₁ * p) (hd₂ : p ≤ M₂ * p)
    (hA : PeriodicModule.Invertible' I' C' (residuePhysicalLetters c))
    (h0cols₁ : (0 : Fin ((Q.topVar : ℕ) + 1)) ∉
      Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)))
    (h0cols₂ : (0 : Fin ((Paux.topVar : ℕ) + 1)) ∉
      Set.range (Fin.castSuccEmb.trans (residueProbeCols Paux)))
    (hcol₁ : ∀ k : Fin ((Q.topVar : ℕ) + 1),
      k ∈ Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)) → k.val < M₁ * p →
        k.val % p = 0 ∨ k.val % p ∈ C')
    (hcol₂ : ∀ k : Fin ((Paux.topVar : ℕ) + 1),
      k ∈ Set.range (Fin.castSuccEmb.trans (residueProbeCols Paux)) → k.val < M₂ * p →
        k.val % p = 0 ∨ k.val % p ∈ C')
    (hrow₁ : ∀ j, j < M₁ → ∀ i ∈ I', ∃ r' : Fin n,
      (((Fin.succEmb n).trans (residueProbeRows Q)) r').val = j * p + i)
    (hrow₂ : ∀ j, j < M₂ → ∀ i ∈ I', ∃ r' : Fin nx,
      (((Fin.succEmb nx).trans (residueProbeRows Paux)) r').val = j * p + i)
    {g₀ : ℕ → OtherField c.top}
    (hg₀₁ : PeriodicModule.IsSolution p I' C' (residuePhysicalLetters c) M₁ g₀)
    (hg₀₂ : PeriodicModule.IsSolution p I' C' (residuePhysicalLetters c) M₂ g₀)
    (h0 : g₀ 0 = 1)
    (G : (Matrix (Fin ((Q.topVar : ℕ) + 1)) (Fin ((Q.topVar : ℕ) + 1)) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
      (OtherField c.top))ˣ)
    (hG : (G : Matrix (Fin ((Q.topVar : ℕ) + 1)) (Fin ((Q.topVar : ℕ) + 1)) (OtherField c.top)) =
      Shields.toeplitzLower (profileCoframe c Q W.inverse) ((Q.topVar : ℕ) + 1))
    (hGref : (Gref : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
        (OtherField c.top)) =
      Shields.toeplitzLower (profileCoframe c Paux U.inverse) ((Paux.topVar : ℕ) + 1)) :
    (normalizedInverse G W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse Gref U.negative).submatrix (strideWindow U.fits) (strideWindow U.fits) := by
  have hAB₁ : (residuePhysicalRawMatrix c ((Q.topVar : ℕ) + 1)).submatrix
      ((Fin.succEmb n).trans (residueProbeRows Q)) (Fin.castSuccEmb.trans (residueProbeCols Q)) *
        W.inverse = 1 := by
    have := W.raw_mul_inverse
    rwa [hWr, hWc] at this
  have hAB₂ : (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix
      ((Fin.succEmb nx).trans (residueProbeRows Paux))
        (Fin.castSuccEmb.trans (residueProbeCols Paux)) * U.inverse = 1 := by
    have := U.raw_mul_inverse
    rwa [hUr, hUc] at this
  obtain ⟨a, ha0, hag, hpre₁⟩ := profile_hprefix c Q W.inverse hAB₁ h0cols₁ hp hI hC hM₁ hM₁p hA
    hcol₁ hrow₁ hg₀₁ h0
  obtain ⟨b, hb0, hbg, hpre₂⟩ := profile_hprefix c Paux U.inverse hAB₂ h0cols₂ hp hI hC hM₂ hM₂p
    hA hcol₂ hrow₂ hg₀₂ h0
  have hGl : (Units.val G).IsLowerTriangular := by
    rw [hG]; exact toeplitzLower_isLowerTriangular _ _
  have hRl : (Units.val Gref).IsLowerTriangular := by
    rw [hGref]; exact toeplitzLower_isLowerTriangular _ _
  refine window_bands_eq_of_same_labels c r s W U G Gref hGl hRl
    (profileCoframe c Q W.inverse) (profileCoframe c Paux U.inverse) hG hGref ?_
  intro k hk
  have hkp : k < p := by omega
  have e1 := hpre₁ k (lt_of_lt_of_le hkp hd₁)
  have e2 := hpre₂ k (lt_of_lt_of_le hkp hd₂)
  have e3 := convCoeff_grid_prefix g₀ a ha0 hag hkp
  have e4 := convCoeff_grid_prefix g₀ b hb0 hbg hkp
  change profileCoframe c Q W.inverse k = profileCoframe c Paux U.inverse k
  unfold profileCoframe
  rw [e1, e2, e3, e4]

end SkewRestorationBash
