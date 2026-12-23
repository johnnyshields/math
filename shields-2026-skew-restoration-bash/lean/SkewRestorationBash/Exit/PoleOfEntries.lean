/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PoleExistence

/-!
# A pole of a nonzero entry, and what a vanishing residue says

Two facts used to read the changing prime of a window difference.

* If the numerators `X i` are weighted homogeneous of weight below that of the common
  determinant `det = ∏ p_C` of connected primes, and one of them is nonzero, then some entry
  `X i / det` is not regular at some component prime.
* At a selected prime, an entry whose monic-cleared local element has zero residue is regular.

Sorry-free.
-/

namespace SkewRestorationBash

open MvPolynomial
open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **A nonzero entry of lower weight has a pole at a component prime.** -/
theorem pole_of_entries {ι κ : Type*} (s : Finset ι) (X : ι → Lambda) (det : Lambda) {n m : ℕ}
    (hdetW : IsWeightedHomogeneous rawWeight det m)
    (hX : ∀ i ∈ s, IsWeightedHomogeneous rawWeight (X i) n) (hnm : n < m)
    (comps : Finset κ) (p : κ → Lambda) (hp : ∀ C ∈ comps, Prime (p C))
    (hdet : det = ∏ C ∈ comps, p C)
    (hsel : ∀ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (_ : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C)
    (hX0 : ∃ i ∈ s, X i ≠ 0) :
    ∃ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (c : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C ∧
        ∃ i ∈ s, ¬ ∃ z, c.regularEmbedding z = originalMap (X i) / originalMap det := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, hXi⟩ := hX0
  have hdvd : det ∣ X i := by
    rw [hdet]
    apply prod_dvd_of_regAt comps p hp (X i)
    intro C hC
    rw [← hdet]
    obtain ⟨D, hD, c, hc⟩ := hsel C hC
    rw [← hc]
    exact (regAt_iff_regular c _).mpr (hcon C hC D hD c hc i hi)
  obtain ⟨q, hq⟩ := hdvd
  exact hXi (weighted_quotient_eq_zero rawWeight (hX i hi) hdetW hnm (by rw [hq, mul_comm]))

/-- **A vanishing residue of the monic-cleared entry means the entry is regular.**  The monic of a
selected prime is the prime over a unit of the local ring, so a local element divisible by the
monic's prime factor is a regular multiple of the monic. -/
theorem regular_of_residue_zero {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (x : actualField) (z : c.RegularRing)
    (hz : c.regularEmbedding z = c.regularEmbedding (selectedBirthMonic c) * x)
    (hr : c.regularResidue z = 0) : ∃ z', c.regularEmbedding z' = x := by
  classical
  obtain ⟨⟨f, y⟩, rfl⟩ := IsLocalization.mk'_surjective c.selectedIdeal.primeCompl z
  simp only at hr
  obtain ⟨g, hg⟩ := (c.regularResidue_fraction_eq_zero_iff f y).mp hr
  have hπ0 : CornerGluing.cellSchur D hD.1 ≠ 0 := (CornerGluing.irreducible_cellSchur hD).ne_zero
  have hπ : originalMap (CornerGluing.cellSchur D hD.1) ≠ 0 :=
    (map_ne_zero_iff _ originalMap_injective).2 hπ0
  have hco : c.coefficient ≠ 0 := by
    intro h
    exact c.not_dvd_coefficient (h ▸ dvd_zero _)
  have hco' : originalMap c.coefficient ≠ 0 := (map_ne_zero_iff _ originalMap_injective).2 hco
  have hy : originalMap (y : Lambda) ≠ 0 :=
    (map_ne_zero_iff _ originalMap_injective).2 (c.regularDenominator_ne_zero y)
  refine ⟨IsLocalization.mk' c.RegularRing (c.coefficient * g) y, ?_⟩
  rw [c.regularEmbedding_fraction]
  rw [c.regularEmbedding_fraction, selected_birth_monic_embedding, hg] at hz
  simp only [map_mul] at hz ⊢
  field_simp at hz ⊢
  linear_combination hz

/-- **A strain vanishes when every pole is excluded.**  Let the numerators `X i` be weighted
homogeneous of weight below that of `det = ∏ p_C`, and let `∑ x_i² = cc ∑ x_i` for the entries
`x_i = X_i / det`.  If at every component prime either the coefficient `cc` is regular or every
entry is regular (for instance because the residue of every entry was shown to vanish there), then
every numerator is zero. -/
theorem strain_vanishes {ι κ : Type*} (s : Finset ι) (X : ι → Lambda) (det : Lambda) {n m : ℕ}
    (hdetW : IsWeightedHomogeneous rawWeight det m)
    (hX : ∀ i ∈ s, IsWeightedHomogeneous rawWeight (X i) n) (hnm : n < m)
    (comps : Finset κ) (p : κ → Lambda) (hp : ∀ C ∈ comps, Prime (p C))
    (hdet : det = ∏ C ∈ comps, p C)
    (hsel : ∀ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (_ : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C)
    (cc : actualField)
    (hid : ∑ i ∈ s, (originalMap (X i) / originalMap det) ^ 2 =
      cc * ∑ i ∈ s, originalMap (X i) / originalMap det)
    (hcc : ∀ C ∈ comps, ∀ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (c : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C →
      (∃ z, c.regularEmbedding z = cc) ∨
        ∀ i ∈ s, ∃ z, c.regularEmbedding z = originalMap (X i) / originalMap det) :
    ∀ i ∈ s, X i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨C, hC, D, hD, c, hcD, i, hi, hirr⟩ := pole_of_entries s X det hdetW hX hnm comps p hp
    hdet hsel hne
  rcases hcc C hC D hD c hcD with hreg | hall
  · exact hirr (regular_of_square_identity c s (fun i => originalMap (X i) / originalMap det) cc
      hreg hid i hi)
  · exact hirr (hall i hi)

end SkewRestorationBash
