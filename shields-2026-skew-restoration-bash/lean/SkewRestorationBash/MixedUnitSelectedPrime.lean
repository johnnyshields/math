/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitStarts
import SkewRestorationBash.MixedProductNative

/-!
# The selected physical prime of a genuine coherent unit

At the parity image of the coherent unit, an actual selected singleton has the
same X-adic normal coordinate as the split original letter. The isomorphism is
checked on the entire physical fraction field.
-/

open scoped WithZero

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField CohRing)
open IsDedekindDomain.HeightOneSpectrum

private noncomputable def splitRawField (N : ℕ+) :
    actualField →+* FractionRing (Polynomial (OtherField N)) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (splitOverField N))
    ((IsFractionRing.injective _ _).comp (splitOverField_injective N))

private noncomputable def splitRawValuation (N : ℕ+) : Valuation actualField ℤᵐ⁰ :=
  ((Polynomial.idealX (OtherField N)).valuation _).comap (splitRawField N)

private theorem selected_normalChart_eq_split {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (hf : cellSchur D hD.1 = MvPolynomial.X c.top) :
    c.normalChart = splitOverField c.top := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun
      (RingHom.ext_rat (c.normalChart.comp MvPolynomial.C)
        ((splitOverField c.top).comp MvPolynomial.C)) r
  · intro j
    by_cases hj : j = c.top
    · subst j
      rw [← hf, c.normalChart_prime, hf]
      simp [splitOverField]
    · rw [c.normalChart_other j hj]
      change _ = ((splitGenerator c.top (MvPolynomial.X j)).map
        (algebraMap (OtherPolynomial c.top) (OtherField c.top)))
      rw [splitGenerator_other c.top j hj, Polynomial.map_C]

private theorem selected_valuation_eq_split {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (hf : cellSchur D hD.1 = MvPolynomial.X c.top)
    (x : actualField) :
    selectedCoframeValuation c x = splitRawValuation c.top x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective Lambda x
  simp only [map_div₀]
  have hv (f : Lambda) :
      selectedCoframeValuation c (algebraMap Lambda actualField f) =
        splitRawValuation c.top (algebraMap Lambda actualField f) := by
    change ((Polynomial.idealX (OtherField c.top)).valuation _)
      (c.normalFieldMap (originalMap f)) =
        ((Polynomial.idealX (OtherField c.top)).valuation _)
          (splitRawField c.top (originalMap f))
    rw [c.normalFieldMap_originalMap, SelectedCoordinate.normalFractionMap,
      selected_normalChart_eq_split c hf]
    unfold splitRawField originalMap
    rw [IsFractionRing.lift_algebraMap]
  rw [hv a, hv b]

/-- The actual selected coordinate of a one-cell diagram has the physical
unit valuation. It can therefore consume the positive-prime birth proof
on the parity profiles without replacing that proof's selected prime. -/
theorem selected_singleton_valuation_eq_birth {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (ht : c.top = 1)
    (hf : cellSchur D hD.1 = MvPolynomial.X c.top) (x : actualField) :
    selectedCoframeValuation c x = birthPhysicalUnitValuation x := by
  rw [selected_valuation_eq_split c hf, ht]
  rfl

end SkewRestorationBash
