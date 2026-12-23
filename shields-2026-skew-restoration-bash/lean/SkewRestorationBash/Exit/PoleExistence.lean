/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ProperWeights
import SkewRestorationBash.Exit.RegularDivisibility
import SkewRestorationBash.Exit.WeightedQuotient

/-!
# A nonzero entry of negative weight forces a pole of the coefficient

Let `x_i = X_i / det` be fractions over a common determinant `det = ∏ p_C` of connected primes, with
`X_i` weighted homogeneous of a weight below that of `det`, and not all zero.  If
`∑ x_i² = cc · ∑ x_i`, then the coefficient `cc` is not regular at some `p_C`.

Proof.  If `cc` were regular at every `p_C`, every `x_i` would be regular at every `p_C`
(`regular_of_square_identity`), so `det ∣ X_i` (`prod_dvd_of_regAt`), and a polynomial multiple of
`det` of lower weight vanishes (`weighted_quotient_eq_zero`).

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- Regularity in the local ring is regularity as a quotient. -/
theorem regAt_iff_regular {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (x : actualField) :
    RegAt (CornerGluing.cellSchur D hD.1) x ↔ ∃ z, c.regularEmbedding z = x := by
  constructor
  · rintro ⟨f, g, hg, rfl⟩
    refine ⟨IsLocalization.mk' c.RegularRing f
      (⟨g, fun hm => hg ((c.mem_selectedIdeal _).mp hm)⟩ : c.selectedIdeal.primeCompl), ?_⟩
    rw [c.regularEmbedding_fraction]
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨f, y⟩, rfl⟩ := IsLocalization.mk'_surjective c.selectedIdeal.primeCompl z
    refine ⟨f, y, fun h => y.2 ((c.mem_selectedIdeal _).mpr h), ?_⟩
    simp only
    rw [c.regularEmbedding_fraction]

/-- **A nonzero entry of lower weight forces a pole of the coefficient at a component prime.** -/
theorem pole_exists {ι κ : Type*} (s : Finset ι) (X : ι → Lambda) (det : Lambda) {n m : ℕ}
    (hdetW : IsWeightedHomogeneous rawWeight det m)
    (hX : ∀ i ∈ s, IsWeightedHomogeneous rawWeight (X i) n) (hnm : n < m)
    (comps : Finset κ) (p : κ → Lambda) (hp : ∀ C ∈ comps, Prime (p C))
    (hdet : det = ∏ C ∈ comps, p C)
    (hsel : ∀ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (_ : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C)
    (cc : actualField)
    (hid : ∑ i ∈ s, (originalMap (X i) / originalMap det) ^ 2 =
      cc * ∑ i ∈ s, originalMap (X i) / originalMap det)
    (hX0 : ∃ i ∈ s, X i ≠ 0) :
    ∃ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (c : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C ∧
        ¬ ∃ z, c.regularEmbedding z = cc := by
  classical
  by_contra hcon
  push Not at hcon
  have hreg : ∀ i ∈ s, ∀ C ∈ comps, RegAt (p C) (originalMap (X i) / originalMap det) := by
    intro i hi C hC
    obtain ⟨D, hD, c, hc⟩ := hsel C hC
    have hcc := hcon C hC D hD c hc
    have := regular_of_square_identity c s (fun i => originalMap (X i) / originalMap det) cc hcc
      hid i hi
    rw [← hc]
    exact (regAt_iff_regular c _).mpr this
  obtain ⟨i, hi, hXi⟩ := hX0
  have hdvd : det ∣ X i := by
    rw [hdet]
    apply prod_dvd_of_regAt comps p hp (X i)
    intro C hC
    rw [← hdet]
    exact hreg i hi C hC
  obtain ⟨q, hq⟩ := hdvd
  exact hXi (weighted_quotient_eq_zero rawWeight (hX i hi) hdetW hnm (by rw [hq, mul_comm]))

end SkewRestorationBash
