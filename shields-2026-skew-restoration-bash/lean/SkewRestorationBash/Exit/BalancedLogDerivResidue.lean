/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# The residue of a logarithmic derivative at a selected prime

For a nonzero polynomial \(P\) in the original raws and the selected connected prime \(\pi\) of top
raw \(t\), write \(P=\pi^{r}P'\) with \(\pi\nmid P'\).  The logarithmic derivative \(\partial_tP/P\)
cleared by the monic of \(\pi\) is the image of a local element at \(\pi\) whose residue is the
multiplicity \(r\).  The derivative is taken before any specialization, and every higher raw is a
unit of the local ring.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The top derivative of the selected prime is its top cofactor. -/
theorem selected_prime_pderiv {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) :
    MvPolynomial.pderiv c.top (CornerGluing.cellSchur D hD.1) = c.coefficient := by
  rw [c.prime_eq]
  simp [affineCoordinate, MvPolynomial.pderiv_eq_zero_of_notMem_vars c.top_notMem_coefficient,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars c.top_notMem_remainder]

/-- **The residue of the cleared logarithmic derivative is the multiplicity.** -/
theorem local_logderiv_residue {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (P : Lambda) (hP : P ≠ 0) :
    ∃ (r : ℕ) (P' : Lambda) (z : c.RegularRing),
      P = CornerGluing.cellSchur D hD.1 ^ r * P' ∧
        ¬ CornerGluing.cellSchur D hD.1 ∣ P' ∧
        privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
          (positiveRawEmbedding (originalMap (MvPolynomial.pderiv c.top P)) /
            positiveRawEmbedding (originalMap P)) ∧
        c.regularResidue z = (r : OtherField c.top) := by
  classical
  have hirr := CornerGluing.irreducible_cellSchur hD
  obtain ⟨r, P', hnd, hPe⟩ := WfDvdMonoid.max_power_factor hP hirr
  have hP'0 : P' ≠ 0 := by
    rintro rfl
    exact hP (by rw [hPe, mul_zero])
  let π := CornerGluing.cellSchur D hD.1
  let b : c.selectedIdeal.primeCompl :=
    ⟨P', fun hmem => hnd ((c.mem_selectedIdeal _).mp hmem)⟩
  refine ⟨r, P', (r : c.RegularRing) +
    selectedBirthMonic c * IsLocalization.mk' c.RegularRing (MvPolynomial.pderiv c.top P') b,
    hPe, hnd, ?_, ?_⟩
  · let E : Lambda →+* CohField := positiveRawEmbedding.comp originalMap
    have hE : ∀ x, positiveRawEmbedding (originalMap x) = E x := fun _ => rfl
    have hEinj : ∀ x, E x = 0 → x = 0 := fun x hx =>
      originalMap_injective (positiveRawEmbedding.injective (by rw [map_zero, map_zero]; exact hx))
    have hπ0 : E π ≠ 0 := fun h => hirr.ne_zero (hEinj _ h)
    have hP'E : E P' ≠ 0 := fun h => hP'0 (hEinj _ h)
    have hcoef : E c.coefficient ≠ 0 := fun h => c.coefficient_ne_zero (hEinj _ h)
    have hmonic : privatePhysicalLocal c (selectedBirthMonic c) = E π / E c.coefficient := by
      change positiveRawEmbedding (c.regularEmbedding (selectedBirthMonic c)) = _
      rw [selected_birth_monic_embedding, map_div₀]
      rfl
    have hfrac : privatePhysicalLocal c
        (IsLocalization.mk' c.RegularRing (MvPolynomial.pderiv c.top P') b) =
        E (MvPolynomial.pderiv c.top P') / E P' := by
      change positiveRawEmbedding (c.regularEmbedding _) = _
      rw [c.regularEmbedding_fraction, map_div₀]
      rfl
    have hder : MvPolynomial.pderiv c.top P = (r : Lambda) * π ^ (r - 1) * c.coefficient * P' +
        π ^ r * MvPolynomial.pderiv c.top P' := by
      rw [hPe, Derivation.leibniz, Derivation.leibniz_pow, selected_prime_pderiv]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [map_add, map_mul, hmonic, hfrac, map_natCast, hE, hE, hder, hPe]
    simp only [map_add, map_mul, map_pow, map_natCast]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add]
    · have hπpow : E π ^ r = E π ^ (r - 1) * E π := by
        rw [← pow_succ, Nat.sub_add_cancel hr]
      rw [hπpow]
      field_simp
  · rw [map_add, map_mul, map_natCast, selected_birth_monic_residue, zero_mul, add_zero]

end SkewRestorationBash
