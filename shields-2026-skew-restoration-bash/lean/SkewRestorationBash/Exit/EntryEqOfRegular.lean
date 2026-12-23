/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PoleOfEntries
import SkewRestorationBash.SelfRotation

/-!
# Two entries of equal weight that agree in every residue are equal

Let `x`, `y` be images under `positiveRawEmbedding` of original-field elements `n₁ / det` and
`n₂ / det` with the numerators weighted homogeneous of a common weight below that of
`det = ∏ p_C`, a product of connected primes that are selected.  If `x - y` is regular (the image of
a regular element) at the selected coordinate of every `p_C`, then `x = y`: by `pole_of_entries`, a
nonzero numerator of lower weight has a pole at some component prime.

This is the weight half of the identification of the first-row connection difference with the cap
log-gradient; the regularity at each prime (the residue at the terminal prime and the absence of
other poles) is its hypothesis.

Sorry-free.
-/

namespace SkewRestorationBash

open MvPolynomial
open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **Equal weight and equal residues give equal entries.** -/
theorem entry_eq_of_regular_at_components {κ : Type*} {x y : CohField}
    (n₁ n₂ det : Lambda) {a m : ℕ}
    (hdetW : IsWeightedHomogeneous rawWeight det m)
    (h₁ : IsWeightedHomogeneous rawWeight n₁ a) (h₂ : IsWeightedHomogeneous rawWeight n₂ a)
    (ham : a < m) (comps : Finset κ) (p : κ → Lambda) (hp : ∀ C ∈ comps, Prime (p C))
    (hdet : det = ∏ C ∈ comps, p C)
    (hsel : ∀ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (_ : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C)
    (hx : x = positiveRawEmbedding (originalMap n₁ / originalMap det))
    (hy : y = positiveRawEmbedding (originalMap n₂ / originalMap det))
    (hreg : ∀ C ∈ comps, ∀ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (c : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C →
        ∃ z, positiveRawEmbedding (c.regularEmbedding z) = x - y) :
    x = y := by
  classical
  have hxy : x - y = positiveRawEmbedding (originalMap (n₁ - n₂) / originalMap det) := by
    rw [hx, hy, ← map_sub, ← sub_div, ← map_sub]
  have hnum : n₁ - n₂ = 0 := by
    by_contra hne
    obtain ⟨C, hC, D, hD, c, hcD, i, -, hirr⟩ := pole_of_entries (ι := Unit) (κ := κ) Finset.univ
      (fun _ => n₁ - n₂) det hdetW (fun _ _ => h₁.sub h₂) ham comps p hp hdet hsel
      ⟨(), Finset.mem_univ _, hne⟩
    apply hirr
    obtain ⟨z, hz⟩ := hreg C hC D hD c hcD
    refine ⟨z, ?_⟩
    apply positiveRawEmbedding.injective
    rw [hz, hxy]
  have : x - y = 0 := by rw [hxy, hnum, map_zero, zero_div, map_zero]
  exact sub_eq_zero.mp this

end SkewRestorationBash
