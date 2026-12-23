-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MatrixPowersSwap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MatrixPowersSwap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MatrixPowersSwap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MatrixPowersCoverProfile
import SkewRibbonRecognition.Cofaces.Transpose

/-!
# `ph:matrix-powers` for negative `p`: the swapped cover

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: for `p ≤ -1` the same
argument runs on `C/Q`.  The cover with the roles of rows and columns exchanged is the cover of
the antitransposed board, because the rows of `D†` on `(0, M)` are the absent columns of `D` and
its columns the absent rows.

* `matrixPowersCover_diagram`, `matrixPowersCover_swapped`.
* `coeff_ne_zero_of_swapped_cover`: for `Q^m T = C^{m+1}` (that is `T = C^{m+1} Q^{-m}`, the case
  `p = -m` of `Q^{p+1} C^{-p}`... with `Q` and `C` interchanged).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison PowerSeries

/-- The non-rows of a diagram strictly between `0` and its span. -/
noncomputable def nonRows (D : Diagram) : Finset ℕ :=
  (Finset.Ioo 0 (span D)).filter fun m => (m : ℤ) ∉ betaX D

/-- The positive present columns of a diagram below its span. -/
noncomputable def posCols (D : Diagram) : Finset ℕ :=
  (Finset.Ioo 0 (span D)).filter fun m => (m : ℤ) ∈ betaY D

theorem matrixPowersCover_diagram {D : Diagram} (hD : IsConnectedSkew D) :
    MatrixPowersCover (span D) (nonRows D) (posCols D) := by
  classical
  have hN : (span D : ℤ) = (cellProfile D).2.xi 0 := span_eq_xi_zero hD
  have h := matrixPowersCover_profile (cellProfile D).2
  have hM : ((cellProfile D).2.xi 0).toNat = span D := by omega
  rw [hM] at h
  have e1 : ((Finset.Ioo 0 (span D)).filter fun m => ∀ i, ((cellProfile D).2.xi i).toNat ≠ m) =
      nonRows D := by
    ext m
    simp only [nonRows, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨hm, h2⟩
      refine ⟨hm, fun hx => ?_⟩
      obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
      exact h2 i (by rw [hi]; simp)
    · rintro ⟨hm, h2⟩
      refine ⟨hm, fun i hi => h2 ?_⟩
      refine Endpoints.mem_betaX_iff.mpr ⟨i, ?_⟩
      have := (cellProfile D).2.xi_pos i
      omega
  have e2 : ((Finset.univ.image fun j : Fin (cellProfile D).1 =>
        ((cellProfile D).2.zeta j.castSucc).toNat).filter fun m => 0 < m ∧ m < span D) =
      posCols D := by
    ext m
    simp only [posCols, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hm0, hm1⟩
      refine ⟨⟨hm0, hm1⟩, Endpoints.mem_betaY_iff.mpr ⟨j.castSucc, ?_⟩⟩
      have := (cellProfile D).2.zeta_strictAnti (Fin.castSucc_lt_last j)
      rw [Profile.zeta_last] at this
      omega
    · rintro ⟨⟨hm0, hm1⟩, hy⟩
      obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp hy
      have hne : i ≠ Fin.last _ := by
        rintro rfl; rw [Profile.zeta_last] at hi; omega
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨⟨j, by rw [hi]; simp⟩, hm0, hm1⟩
  rw [e1, e2] at h
  exact h

/-- **The cover with rows and columns exchanged** (the cover of the antitranspose). -/
theorem matrixPowersCover_swapped {D : Diagram} (hD : IsConnectedSkew D) :
    MatrixPowersCover (span D) (posCols D) (nonRows D) := by
  classical
  have hD' := isConnectedSkew_antitranspose hD
  have h := matrixPowersCover_diagram hD'
  have hsp : span (antitranspose D) = span D := span_antitranspose
  rw [hsp] at h
  have e1 : nonRows (antitranspose D) = posCols D := by
    ext m
    simp only [nonRows, posCols, Finset.mem_filter, Finset.mem_Ioo, hsp]
    constructor
    · rintro ⟨hm, h2⟩
      refine ⟨hm, ?_⟩
      by_contra hy
      exact h2 ((betaX_antitranspose_iff hD (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)).mpr hy)
    · rintro ⟨hm, hy⟩
      refine ⟨hm, fun hx => ?_⟩
      exact ((betaX_antitranspose_iff hD (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)).mp hx) hy
  have e2 : posCols (antitranspose D) = nonRows D := by
    ext m
    simp only [nonRows, posCols, Finset.mem_filter, Finset.mem_Ioo, hsp]
    constructor
    · rintro ⟨hm, hy⟩
      exact ⟨hm, (betaY_antitranspose_iff hD (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)).mp hy⟩
    · rintro ⟨hm, hx⟩
      exact ⟨hm, (betaY_antitranspose_iff hD (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)).mpr hx⟩
  rw [e1, e2] at h
  exact h

/-- The exchange of the letters of `Q` and `C`. -/
noncomputable def letterSwap : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* MvPolynomial (ℕ ⊕ ℕ) ℚ :=
  (MvPolynomial.rename (R := ℚ) Sum.swap).toRingHom

theorem map_letterSwap_atlasQ (NR : Finset ℕ) :
    PowerSeries.map letterSwap (atlasQ NR) = atlasC NR := by
  simp [atlasQ, atlasC, letterSwap, map_sum]

theorem map_letterSwap_atlasC (PC : Finset ℕ) :
    PowerSeries.map letterSwap (atlasC PC) = atlasQ PC := by
  simp [atlasQ, atlasC, letterSwap, map_sum]

theorem letterSwap_injective : Function.Injective letterSwap :=
  MvPolynomial.rename_injective _ Sum.swap_leftInverse.injective

/-- **`ph:matrix-powers` for `p ≤ -1`** (`p = -m`): `T = C^{m+1} Q^{-m}`, that is `Q^m T = C^{m+1}`,
has a nonzero coefficient at every `n = a + b` with `a` zero or a present column and `b` in the
semigroup of the non-rows. -/
theorem coeff_ne_zero_of_swapped_cover (NR PC : Finset ℕ) (a b : ℕ) (ha : a = 0 ∨ a ∈ PC)
    (hb : PcSemigroup NR b) (hPC : 0 ∉ PC) (hNR0 : 0 ∉ NR) (m : ℕ) (hm : 1 ≤ m)
    (T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧) (hT : atlasQ NR ^ m * T = atlasC PC ^ (m + 1)) :
    coeff (a + b) T ≠ 0 := by
  have hT' := congrArg (PowerSeries.map letterSwap) hT
  rw [map_mul, map_pow, map_pow, map_letterSwap_atlasQ, map_letterSwap_atlasC] at hT'
  have := coeff_ne_zero_of_cover PC NR a b ha hb hNR0 hPC m hm _ hT'
  intro h0
  apply this
  rw [PowerSeries.coeff_map, h0, map_zero]

end SkewRibbonRecognition
