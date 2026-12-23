/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleChildStencil

/-!
# Matrix equality of a band of a child from the stencil

The boundary nodes of a run are matrices: the band of the actual normalized inverse at a window of
a regular child against the native reference band.  The stencil gives one column at a time, for a
spectator `v`.  For the unit vector at a non-pivot index `j` of the band the two input conditions
of the stencil are automatic once the pivot series `μ` is supported on the grid, so the column
equalities over `j ∈ [lo, cut)` assemble to the matrix equality of the band.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- The test family on the reference side of the stencil for one spectator input `x` at one
driver: the reference variations `vref q = δ q ∘ letters` agree with `x` at `q = 0`, vanish before
the reference start, are the shifted unit input off the pivots, solve the pivot equation, and the
reference action equals the probe on them. -/
def SpectatorTests {K : Type*} [CommRing K] {M d p w driver start : ℕ}
    (δv : ℕ → Fin M → K) (μ : ℕ → K) (x : Fin (d + 1) → K) (hfits : start + (d + 1) ≤ M)
    (R Qprobe : Matrix (Fin M) (Fin M) K) : Prop :=
  (δv 0 ∘ strideWindow hfits = x) ∧
  (∀ q, 0 < q → p ∣ q → ∀ j, j.val < start → δv q j = 0) ∧
  (∀ j, j.val < start → δv 0 j = 0) ∧
  (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ (δv q ∘ strideWindow hfits)) i = 0) ∧
  (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p ≠ w →
      (δv q ∘ strideWindow hfits) i = if i.val = driver + q then 1 else 0) ∧
  (R *ᵥ δv 0 = Qprobe *ᵥ δv 0) ∧
  (∀ q, 0 < q → p ∣ q → R *ᵥ δv q = Qprobe *ᵥ δv q)

/-- **Band nodes of a child.**  The grid-support hypothesis `hμg` on the pivot series is not
satisfiable in general: the Jacobian series of the native row probes is `μ = γ₋γ₊` times a grid
series (`gradient_product`), which has off-grid coefficients unless the prefix coframes `γ_±` are
trivial through the window.  With `μ` off the grid a spectator at a non-pivot driver has pivot
compensations inside the window, so its first variation is not the unit vector.  This theorem is
correct but not usable for the generic case; it is replaced by the compensated-spectator band node.

If for every non-pivot column `j ∈ [lo, cut)` of the band there are
tested derivations whose reference variations pass `SpectatorTests` for the unit input at `j`, the
band of the actual normalized inverse at the child equals the native reference band, row by column,
with the rows below `cut`. -/
theorem child_band_matrix_eq
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {n nx d lo cut p w : ℕ} {J : Type*}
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
    (μ : ℕ → OtherField c.top) (hμ : μ 0 = 1) (hμg : NativeGridSupported p μ)
    (Qprobe : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
      (OtherField c.top))
    (hpost : HasPhysicalInverseCut Qprobe (U.start + (d + 1)))
    (hpre : HasPhysicalInverseCut Qprobe (U.start + lo))
    (hnext : HasPhysicalInverseCut Qprobe (U.start + cut))
    (hwidth : cut ≤ lo + p) (hloc : lo ≤ cut)
    (htests : ∀ j : Fin (d + 1), lo ≤ j.val → j.val < cut → j.val % p ≠ w →
      ∃ δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top),
        SpectatorTests (p := p) (w := w) (driver := j.val) (start := U.start)
          (fun q (i : Fin ((Paux.topVar : ℕ) + 1)) => δ q (residuePhysicalLetters c i.val)) μ
          (Pi.single j 1) U.fits (normalizedInverse Gref U.negative) Qprobe) :
    ∀ (i j : Fin (d + 1)), i.val < cut → lo ≤ j.val → j.val < cut → j.val % p ≠ w →
      normalizedInverse G W.negative (strideWindow W.fits i) (strideWindow W.fits j) =
        Qprobe.submatrix (strideWindow U.fits) (strideWindow U.fits) i j := by
  intro i j hi hlj hjc hjw
  obtain ⟨δ, h1, h2, h3, h4, h5, h6, h7⟩ := htests j hlj hjc hjw
  have hx : (Pi.single (strideWindow W.fits j) (1 : OtherField c.top) :
      Fin ((Q.topVar : ℕ) + 1) → OtherField c.top) ∘ strideWindow W.fits = Pi.single j 1 := by
    funext i'
    by_cases h : i' = j
    · subst h; simp
    · have : strideWindow W.fits i' ≠ strideWindow W.fits j := fun e =>
        h (Fin.ext (by have := congrArg Fin.val e; simpa [strideWindow] using this))
      simp [Pi.single_apply, h, this]
  have hv : ∀ idx : Fin ((Q.topVar : ℕ) + 1), idx.val < W.start + j.val →
      (Pi.single (strideWindow W.fits j) (1 : OtherField c.top) :
        Fin ((Q.topVar : ℕ) + 1) → OtherField c.top) idx = 0 := by
    intro idx hidx
    have hne : idx ≠ strideWindow W.fits j := by
      intro e; rw [e] at hidx; change W.start + j.val < W.start + j.val at hidx; omega
    simp [Pi.single_apply, hne]
  have key := child_stencil_of_profiles (driver := j.val) (w := w) c Q Paux r s W U hWr hWc hUr hUc hp hI hC
    hM₁ hM₂ hM₁p hM₂p hd₁ hd₂ hA h0cols₁ h0cols₂ hcol₁ hcol₂ hrow₁ hrow₂ hg₀₁ hg₀₂ h0 G Gref hG
    hGref μ hμ Qprobe hpost hpre hnext hwidth hlj hloc (by omega)
    (Pi.single (strideWindow W.fits j) 1) (fun idx hidx => hv idx hidx) δ
  have hxc : ∀ i' : Fin (d + 1), i'.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ (Pi.single j (1 : OtherField c.top) :
        Fin (d + 1) → OtherField c.top)) i' = 0 := by
    intro i' hi'
    rw [Matrix.mulVec_single_one]
    change (if j.val ≤ i'.val then μ (i'.val - j.val) else 0) = 0
    split_ifs with hle
    · apply hμg
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      apply hjw
      have h1 : i'.val = j.val + p * k := by omega
      have : i'.val % p = j.val % p := by rw [h1]; simp [Nat.add_mul_mod_self_left]
      omega
    · rfl
  have hxo : ∀ i' : Fin (d + 1), i'.val % p ≠ w →
      (Pi.single j (1 : OtherField c.top) : Fin (d + 1) → OtherField c.top) i' =
        if i'.val = j.val then 1 else 0 := by
    intro i' _
    by_cases h : i' = j
    · subst h; simp
    · have : i'.val ≠ j.val := fun e => h (Fin.ext e)
      simp [Pi.single_apply, h, this]
  have hcl := (key (h1.trans hx.symm) h2 h3 (by rw [hx]; exact hxc) (by intro i hi; rw [hx]; exact hxo i hi) h4 h5 h6 h7).2 i hi
  rw [hx] at hcl
  simpa [Matrix.mulVec_single_one] using hcl

end SkewRestorationBash
