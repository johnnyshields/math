/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildProtectedReturn
import SkewRestorationBash.Exit.MultipleProfileQuotient

/-!
# The protected stencil of a child from the profile data of its two windows

`same_child_protected_stencil` takes the reference gauge as the exact product `γ ⋆ b` of Toeplitz
units, which is false beyond the first periods of an actual auxiliary profile: its coframe is `γ ⋆ b`
only below `M p`.  The stencil uses the reference gauge only on the closed child window, so the
factorization is needed only below `d + 1`.  `child_stencil_prefix` is that statement, with the
reference gauge presented by its coefficients and the factorization given at window precision.
`child_stencil_of_profiles` then produces both factorizations from `profile_hprefix` for the profiles
of the two windows, so that the gauges are the Toeplitz gauges of the windows' own coframes.  What
remains are the periodic-module data of the first window and the test family on the spectators.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

private theorem child_stencil_cut_action {K : Type*} [CommRing K] {N L : ℕ}
    (Q : Matrix (Fin N) (Fin N) K) (hQ : HasPhysicalInverseCut Q L)
    (v : Fin N → K) (hv : ∀ j, j.val < L → v j = 0) (i : Fin N) (hi : i.val < L) :
    (Q *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < L
  · rw [hv j hj, mul_zero]
  · rw [hQ i j hi (le_of_not_gt hj), zero_mul]

theorem toeplitzLower_isLowerTriangular {K : Type*} [CommRing K] (a : ℕ → K) (n : ℕ) :
    (Shields.toeplitzLower a n).IsLowerTriangular := by
  intro i j hij
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]

/-- The protected stencil with the reference gauge factored at window precision only. -/
theorem child_stencil_prefix
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {N M d p w lo driver cut : ℕ} {I I₀ J : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq J]
    (r s : J ↪ Fin (d + 1))
    (W : ResidueChildWindow c N (d + 1) I J r s)
    (U : ResidueChildWindow c M (d + 1) I₀ J r s)
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ) (gref : ℕ → OtherField c.top)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (g gamma a b μ : ℕ → OtherField c.top) (hgamma : gamma 0 = 1)
    (ha : a 0 = 1) (hb : b 0 = 1) (hμ : μ 0 = 1)
    (hag : NativeGridSupported p a) (hbg : NativeGridSupported p b)
    (hg : (G : Matrix (Fin N) (Fin N) (OtherField c.top)) = Shields.toeplitzLower g N)
    (hprefix : ∀ k < d + 1, g k = Shields.convCoeff gamma a k)
    (hgref : (Gref : Matrix (Fin M) (Fin M) (OtherField c.top)) = Shields.toeplitzLower gref M)
    (hrefprefix : ∀ k < d + 1, gref k = Shields.convCoeff gamma b k)
    (Qprobe : Matrix (Fin M) (Fin M) (OtherField c.top))
    (hpost : HasPhysicalInverseCut Qprobe (U.start + (d + 1)))
    (hpre : HasPhysicalInverseCut Qprobe (U.start + lo))
    (hnext : HasPhysicalInverseCut Qprobe (U.start + cut))
    (hwidth : cut ≤ lo + p) (hlo : lo ≤ driver) (hloc : lo ≤ cut) (hdriver : driver ≤ d)
    (v : Fin N → OtherField c.top) (hinput : ∀ j, j.val < W.start + driver → v j = 0)
    (δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    let vref := fun q (i : Fin M) => δ q (residuePhysicalLetters c i.val)
    let x := v ∘ strideWindow W.fits
    let y := fun q => vref q ∘ strideWindow U.fits
    let Qloc := Qprobe.submatrix (strideWindow U.fits) (strideWindow U.fits)
    let A := normalizedInverse G W.negative
    let R := normalizedInverse Gref U.negative
    y 0 = x →
    (∀ q, 0 < q → p ∣ q → ∀ j, j.val < U.start → vref q j = 0) →
    (∀ j, j.val < U.start → vref 0 j = 0) →
    (∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ x) i = 0) →
    (∀ i : Fin (d + 1), i.val % p ≠ w → x i = if i.val = driver then 1 else 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ y q) i = 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p ≠ w →
      y q i = if i.val = driver + q then 1 else 0) →
    R *ᵥ vref 0 = Qprobe *ᵥ vref 0 →
    (∀ q, 0 < q → p ∣ q → R *ᵥ vref q = Qprobe *ᵥ vref q) →
    (∀ i : Fin N, i.val < W.start + lo → (A *ᵥ v) i = 0) ∧
      ∀ i : Fin (d + 1), i.val < cut → (A *ᵥ v) (strideWindow W.fits i) = (Qloc *ᵥ x) i := by
  intro vref x y Qloc A R hfirst hzero hzero₀ hx hxoff hy hyoff htest htests
  have hshift (q : ℕ) (hq : 0 < q) (hgrid : p ∣ q) :
      y q = ordinaryStrideShift (OtherField c.top) (d + 1) q *ᵥ y 0 := by
    rw [hfirst]
    exact (native_grid_shift_identifies_pivot_tangents μ hμ x (y q) driver q hgrid hx
      (hy q hq hgrid) hxoff (hyoff q hq hgrid)).symm
  obtain ⟨ht₀, ht⟩ := residue_reference_test_family_restricts c U Gref hR Qprobe hpost
    (vref 0) vref hzero₀ hzero hshift (fun i => congrFun htest _) (fun q hq hgrid i =>
      congrFun (htests q hq hgrid) _)
  have hlocal (L : ℕ) (hL : HasPhysicalInverseCut Qprobe (U.start + L)) :
      HasPhysicalInverseCut Qloc L := by
    intro i j hi hj
    exact hL (strideWindow U.fits i) (strideWindow U.fits j)
      (Nat.add_lt_add_left hi _) (Nat.add_le_add_left hj _)
  have hx₀ (j : Fin (d + 1)) (hj : j.val < driver) : x j = 0 :=
    hinput (strideWindow W.fits j) (Nat.add_lt_add_left hj _)
  obtain ⟨hbefore, hthrough⟩ := whole_same_child_native_stencil c r s W U G Gref hG hR
    (toeplitzGaugeUnit (d + 1) hgamma) a b ha hb hag hbg
    (native_prefix_gauge_on_whole_child W.fits G hG g gamma a hg hgamma ha hprefix)
    (native_prefix_gauge_on_whole_child U.fits Gref hR gref gamma b hgref hgamma hb hrefprefix)
    Qloc v (fun j hj => hinput j (by omega))
    hwidth hlo hloc (hlocal lo hpre) (hlocal cut hnext) hx₀
    (fun i _ => by
      have he := congrFun ht₀ i
      change (R.submatrix (strideWindow U.fits) (strideWindow U.fits) *ᵥ y 0) i =
        (Qloc *ᵥ y 0) i at he
      rw [hfirst] at he
      exact he)
    (fun q hq hgrid i _ => by
      have he := congrFun (ht q hq hgrid) i
      let S := ordinaryStrideShift (OtherField c.top) (d + 1) q
      change (R.submatrix (strideWindow U.fits) (strideWindow U.fits) *ᵥ (S *ᵥ y 0)) i =
        (Qloc *ᵥ (S *ᵥ y 0)) i at he
      rw [hfirst] at he
      exact he)
  refine ⟨?_, hthrough⟩
  intro i hi
  by_cases hs : i.val < W.start
  · exact hbefore i hs
  let j : Fin (d + 1) := ⟨i.val - W.start, by omega⟩
  have hval : (strideWindow W.fits j).val = i.val := by
    change W.start + (i.val - W.start) = i.val
    omega
  have hj : j.val < lo := by dsimp [j]; omega
  have he : strideWindow W.fits j = i := Fin.ext hval
  rw [← he, hthrough j (hj.trans_le hloc)]
  exact child_stencil_cut_action Qloc (hlocal lo hpre) x (fun l hl => hx₀ l (hl.trans_le hlo)) j hj



/-- The coefficient sequence of the coframe of an embedded profile: the creation column of its
embedded negative inverse. -/
noncomputable def profileCoframe {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {n : ℕ} (Q : CornerGluing.Profile n)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top)) : ℕ → OtherField c.top :=
  columnCoefficients (creationColumn
    (embeddedNegativeInverse ((Fin.succEmb n).trans (residueProbeRows Q))
      (Fin.castSuccEmb.trans (residueProbeCols Q)) B)
    (Shields.toeplitzLower (residuePhysicalLetters c) ((Q.topVar : ℕ) + 1)) (Pi.single 0 1))

/-- **The protected stencil of a child from the profile data of its two windows.**  The actual
window `W` and the reference window `U` carry the same child labels.  The coframes of their
profiles factor against one native probe `g₀` (`profile_hprefix`), the gauges are the Toeplitz
gauges of those coframes, and the stencil follows for the test family on the spectators. -/
theorem child_stencil_of_profiles
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {n nx d lo driver cut p w : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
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
    (hd₁ : d + 1 ≤ M₁ * p) (hd₂ : d + 1 ≤ M₂ * p)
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
      Shields.toeplitzLower (profileCoframe c Paux U.inverse) ((Paux.topVar : ℕ) + 1))
    (μ : ℕ → OtherField c.top) (hμ : μ 0 = 1)
    (Qprobe : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
      (OtherField c.top))
    (hpost : HasPhysicalInverseCut Qprobe (U.start + (d + 1)))
    (hpre : HasPhysicalInverseCut Qprobe (U.start + lo))
    (hnext : HasPhysicalInverseCut Qprobe (U.start + cut))
    (hwidth : cut ≤ lo + p) (hlo : lo ≤ driver) (hloc : lo ≤ cut) (hdriver : driver ≤ d)
    (v : Fin ((Q.topVar : ℕ) + 1) → OtherField c.top)
    (hinput : ∀ j, j.val < W.start + driver → v j = 0)
    (δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    let vref := fun q (i : Fin ((Paux.topVar : ℕ) + 1)) => δ q (residuePhysicalLetters c i.val)
    let x := v ∘ strideWindow W.fits
    let y := fun q => vref q ∘ strideWindow U.fits
    let Qloc := Qprobe.submatrix (strideWindow U.fits) (strideWindow U.fits)
    let A := normalizedInverse G W.negative
    let R := normalizedInverse Gref U.negative
    y 0 = x →
    (∀ q, 0 < q → p ∣ q → ∀ j, j.val < U.start → vref q j = 0) →
    (∀ j, j.val < U.start → vref 0 j = 0) →
    (∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ x) i = 0) →
    (∀ i : Fin (d + 1), i.val % p ≠ w → x i = if i.val = driver then 1 else 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ y q) i = 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p ≠ w →
      y q i = if i.val = driver + q then 1 else 0) →
    R *ᵥ vref 0 = Qprobe *ᵥ vref 0 →
    (∀ q, 0 < q → p ∣ q → R *ᵥ vref q = Qprobe *ᵥ vref q) →
    (∀ i : Fin ((Q.topVar : ℕ) + 1), i.val < W.start + lo → (A *ᵥ v) i = 0) ∧
      ∀ i : Fin (d + 1), i.val < cut → (A *ᵥ v) (strideWindow W.fits i) = (Qloc *ᵥ x) i := by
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
  exact child_stencil_prefix c r s W U G Gref (profileCoframe c Paux U.inverse) hGl hRl
    (profileCoframe c Q W.inverse) g₀ a b μ h0 ha0 hb0 hμ hag hbg hG
    (fun k hk => hpre₁ k (lt_of_lt_of_le hk hd₁)) hGref
    (fun k hk => hpre₂ k (lt_of_lt_of_le hk hd₂)) Qprobe hpost hpre hnext hwidth hlo hloc hdriver
    v hinput δ

end SkewRestorationBash
