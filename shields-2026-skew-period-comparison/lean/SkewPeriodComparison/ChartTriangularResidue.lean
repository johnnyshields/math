/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.TriangularResidue

/-!
# Triangular residue coordinates of actual charts

In `lem:triangular-residue`, a legal mark supplies the pivot substitution. For a connected outer
component, its image is the actual child function times the signed lower normalizer. The field
coordinates, residue extension, grading, and orders below use these actual polynomials.
-/

noncomputable section

namespace SkewPeriodComparison.ChartTriangularResidue

open MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod TriangularResidue

/-- The retained high indices of the actual chart, excluding its pivots. -/
abbrev chartNonpivot (η : MarkedInner) (hη : η.IsLegal) :=
  Nonpivot (highPivot (periodPNat η hη) η.width)

private theorem localTarget_injective (q : ℕ+) : Function.Injective (localTarget q) := by
  intro P Q h
  apply IsFractionRing.injective Lambda (FractionRing Lambda)
  apply (targetFractionEquiv q).injective
  rw [targetFractionEquiv_algebraMap, targetFractionEquiv_algebraMap, h]

private theorem localTarget_scalar {q : ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ {j : ℕ+ | j < q}) (hP0 : P ≠ 0) :
    ∃ u : LowerField q, u ≠ 0 ∧ localTarget q P = C u := by
  let k := IsScalarTower.toAlgHom ℚ (LowerField q) (LocalTarget q)
  have hk (u : LowerField q) : k.toRingHom u = C u := by
    change algebraMap (LowerField q) (LocalTarget q) u = C u
    rw [MvPolynomial.algebraMap_eq]
  have hs : supported ℚ {j : ℕ+ | j < q} ≤ k.range.comap (localTarget q) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨j, (hj : j < q), rfl⟩
    change localTarget q (X j) ∈ k.range
    refine ⟨algebraMap (MvPolynomial (Low q) ℚ) (LowerField q) (X ⟨j, hj⟩), ?_⟩
    rw [hk, localTarget_X_low hj]
  obtain ⟨u, hu⟩ := hs hP
  change k.toRingHom u = localTarget q P at hu
  rw [hk] at hu
  refine ⟨u, ?_, hu.symm⟩
  intro hz
  apply hP0
  apply localTarget_injective q
  rw [← hu, hz, map_zero, map_zero]

/-- The full target field has the actual chart images and nonpivot generators as independent
coordinates, over the field of the original generators below the period. -/
theorem chart_field_coordinates {η : MarkedInner} (hη : η.IsLegal) :
    let q := periodPNat η hη
    let Z := chartNonpivot η hη
    let A := MvPolynomial (Z ⊕ ℕ+) (LowerField q)
    ∃ E : FractionRing A ≃+* FractionRing Lambda,
      (∀ P : Lambda, E (algebraMap A (FractionRing A)
        (rename Sum.inr (map (algebraMap ℚ (LowerField q)) P))) =
          algebraMap Lambda (FractionRing Lambda) (compositionMap η P)) ∧
      (∀ z : Z, E (algebraMap A (FractionRing A) (X (Sum.inl z))) =
        algebraMap Lambda (FractionRing Lambda) (X z.val.val)) ∧
      ∀ j : Low q, E (algebraMap A (FractionRing A)
        (C (algebraMap (MvPolynomial (Low q) ℚ) (LowerField q) (X j)))) =
          algebraMap Lambda (FractionRing Lambda) (X j.val) := by
  let q := periodPNat η hη
  let Z := chartNonpivot η hη
  let A := MvPolynomial (Z ⊕ ℕ+) (LowerField q)
  obtain ⟨e, he, hz⟩ := marked_coordinates hη
  let E : FractionRing A ≃+* FractionRing (LocalTarget q) :=
    IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  have hE (P : A) : E (algebraMap A (FractionRing A) P) =
      algebraMap (LocalTarget q) (FractionRing (LocalTarget q)) (e P) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e.toRingEquiv P
  have hread (P : A) (Q : Lambda) (h : e P = localTarget q Q) :
      (E.trans (targetFractionEquiv q).symm) (algebraMap A (FractionRing A) P) =
        algebraMap Lambda (FractionRing Lambda) Q := by
    apply (targetFractionEquiv q).injective
    rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, hE, targetFractionEquiv_algebraMap, h]
  refine ⟨E.trans (targetFractionEquiv q).symm, ?_, ?_, ?_⟩
  · exact fun P => hread _ _ (he P)
  · intro z
    apply hread
    rw [hz, localTarget_X_high z.val.property]
  · intro j
    apply hread
    rw [localTarget_X_low j.property]
    simpa only [MvPolynomial.algebraMap_eq] using
      e.commutes (algebraMap (MvPolynomial (Low q) ℚ) (LowerField q) (X j))

/-- The actual child has a purely transcendental residue extension of the outer component's
residue field. Every prime-power order agrees, and hence so does the order of a fraction. -/
theorem chart_child_residue {η : MarkedInner} (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) :
    let q := periodPNat η hη
    let π := cellSchur V
    let ξ := cellSchur (η.compose V)
    let π' := map (algebraMap ℚ (LowerField q)) π
    Nonempty (FractionRing (Lambda ⧸ principal ξ) ≃+* FractionRing
      (MvPolynomial (chartNonpivot η hη) (FractionRing (MvPolynomial ℕ+ (LowerField q) ⧸
        principal π')))) ∧
    (∀ P : Lambda, emultiplicity ξ (compositionMap η P) = emultiplicity π P) ∧
    ∀ P Q : Lambda,
      (multiplicity ξ (compositionMap η P) : ℤ) - multiplicity ξ (compositionMap η Q) =
        (multiplicity π P : ℤ) - multiplicity π Q := by
  have hπ := (irreducible_cellSchur_connected hV).prime
  have hξ := (irreducible_cellSchur_connected (hη.isConnectedSkew_compose hV)).prime
  have hν0 := SkewRibbonPeriod.fullNormalizer_ne_zero hη V
  have hν := fullNormalizer_mem_supported hη V
  have hΦ := compositionMap_cellSchur hη hV
  refine ⟨marked_residue_fraction hη hπ hξ hν0 hν hΦ, ?_, ?_⟩
  · intro P
    exact marked_emultiplicity hη (P := P) hν0 hν hΦ
  · intro P Q
    rw [multiplicity_eq_of_emultiplicity_eq (marked_emultiplicity hη (P := P) hν0 hν hΦ),
      multiplicity_eq_of_emultiplicity_eq (marked_emultiplicity hη (P := Q) hν0 hν hΦ)]

private theorem map_weight {q : ℕ+} {P : Lambda} {n : ℕ}
    (hP : P.IsWeightedHomogeneous degWeight n) :
    (map (algebraMap ℚ (LowerField q)) P).IsWeightedHomogeneous degWeight n := by
  intro d hd
  apply hP
  intro hz
  exact hd (by rw [coeff_map, hz, map_zero])

private theorem chart_local_residue_relation {η : MarkedInner} (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) :
    let q := periodPNat η hη
    let ξ := localTarget q (cellSchur (η.compose V))
    ∃ e : MvPolynomial (chartNonpivot η hη ⊕ ℕ+) (LowerField q) ≃ₐ[LowerField q] LocalTarget q,
      (∀ P : Lambda, e (rename Sum.inr (map (algebraMap ℚ (LowerField q)) P)) =
        localTarget q (compositionMap η P)) ∧
      (∀ z : chartNonpivot η hη, e (X (Sum.inl z)) = X z.val) ∧
      ∃ u : LowerField q, u ≠ 0 ∧
        e (rename Sum.inr (map (algebraMap ℚ (LowerField q)) (cellSchur V))) =
          algebraMap (LowerField q) (LocalTarget q) u * ξ := by
  let q := periodPNat η hη
  obtain ⟨e, he, hz⟩ := marked_coordinates hη
  have hν : fullNormalizer η V ∈ supported ℚ {j : ℕ+ | j < q} := by
    change fullNormalizer η V ∈ supported ℚ {j : ℕ+ | (j : ℕ) < (periodPNat η hη : ℕ)}
    simpa only [periodPNat_coe] using fullNormalizer_mem_supported hη V
  obtain ⟨u, hu0, hu⟩ := localTarget_scalar hν (SkewRibbonPeriod.fullNormalizer_ne_zero hη V)
  refine ⟨e, he, hz, u, hu0, ?_⟩
  have heV := he (cellSchur V)
  rw [compositionMap_cellSchur hη hV, map_mul, hu] at heV
  simpa only [MvPolynomial.algebraMap_eq] using heV

/-- The actual child remains prime after adjoining the lower coefficient field. -/
theorem chart_local_residue_isDomain {η : MarkedInner} (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) :
    let q := periodPNat η hη
    IsDomain (LocalTarget q ⧸ principal (localTarget q (cellSchur (η.compose V)))) := by
  let q := periodPNat η hη
  let π' := map (algebraMap ℚ (LowerField q)) (cellSchur V)
  let ξ := localTarget q (cellSchur (η.compose V))
  obtain ⟨e, -, -, u, hu, hrel⟩ := chart_local_residue_relation hη hV
  let := outer_prime_over_lowerField q (irreducible_cellSchur_connected hV).prime
  exact MulEquiv.isDomain _ (residueRingEquiv e π' ξ hu hrel).toMulEquiv

/-- On the residue of the actual target localized in the lower variables, the grading fixes
that coefficient field and each original high nonpivot, and scales each actual chart image. -/
theorem chart_child_residue_scaling {η : MarkedInner} (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) :
    let q := periodPNat η hη
    let ξ := localTarget q (cellSchur (η.compose V))
    let D := LocalTarget q ⧸ principal ξ
    letI : IsDomain D := chart_local_residue_isDomain hη hV
    let L := FractionRing D
    let val := (algebraMap D L).comp (Ideal.Quotient.mk (principal ξ))
    ∃ Γ : L →+* RatFunc L,
      (∀ u : LowerField q, Γ (val (C u)) = RatFunc.C (val (C u))) ∧
      (∀ z : chartNonpivot η hη,
        Γ (val (localTarget q (X z.val.val))) = RatFunc.C (val (localTarget q (X z.val.val)))) ∧
      ∀ j : ℕ+, Γ (val (localTarget q (compositionMap η (X j)))) =
        RatFunc.X ^ (j : ℕ) * RatFunc.C (val (localTarget q (compositionMap η (X j)))) := by
  let q := periodPNat η hη
  let ξ := localTarget q (cellSchur (η.compose V))
  let π' := map (algebraMap ℚ (LowerField q)) (cellSchur V)
  let D := LocalTarget q ⧸ principal ξ
  let L := FractionRing D
  let val := (algebraMap D L).comp (Ideal.Quotient.mk (principal ξ))
  obtain ⟨e, he, hz, u, hu0, hrel⟩ := chart_local_residue_relation hη hV
  let : IsDomain D := chart_local_residue_isDomain hη hV
  have hπ : π'.IsWeightedHomogeneous degWeight V.card :=
    map_weight (q := q) (isWeightedHomogeneous_cellSchur hV.1)
  obtain ⟨Γ, hΓk, hΓz, hΓj⟩ := residue_scaling e hπ hu0 hrel
  refine ⟨Γ, ?_, ?_, ?_⟩
  · intro k
    change Γ (val (C k)) = RatFunc.C (val (C k))
    simpa only [MvPolynomial.algebraMap_eq] using hΓk k
  · intro z
    change Γ (val (localTarget q (X z.val.val))) =
      RatFunc.C (val (localTarget q (X z.val.val)))
    rw [localTarget_X_high z.val.property, ← hz z]
    exact hΓz z
  · intro j
    change Γ (val (localTarget q (compositionMap η (X j)))) =
      RatFunc.X ^ (j : ℕ) * RatFunc.C (val (localTarget q (compositionMap η (X j))))
    have heX := he (X j)
    rw [map_X, rename_X] at heX
    rw [← heX]
    exact hΓj j

end SkewPeriodComparison.ChartTriangularResidue
