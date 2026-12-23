-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/CornerSpacingResponses.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/CornerSpacingResponses.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/CornerSpacingResponses.lean (dependency closure of the cell admission)
import SkewPeriodComparison.LegacyProbeConsumers
import SkewCornerDescent.Matrix.OriginalSignedFactors
import SkewCornerDescent.Matrix.ResidueHigherPolynomial

/-!
# Actual response matching before ribbon recognition

`lem:corner-spacing`: the candidate's complete selected local determinant maps into the
common parent residue. The actual regular denominators survive this map. The two resulting
products are compared in the faithful polynomial algebra of the surviving larger generators.
-/

noncomputable section

namespace SkewPeriodComparison.CornerSpacingResponses

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open OutsideHighRay ProbeHighRayRealization

noncomputable local instance (N : ℕ+) : Algebra ℚ (OtherField N) :=
  OreLocalization.instAlgebra

private theorem period_le_pivot {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    η.period.toNat ≤ (pv (periodPNat η hη) η.width j : ℕ) := by
  have h := le_pv (periodPNat η hη) η.width j
  rw [periodPNat_coe] at h
  exact (Nat.le_add_right _ _).trans h

private theorem chart_support {η : MarkedInner} (hη : η.IsLegal) {S T : Set ℕ+}
    (hp : ∀ j ∈ S, ∀ i, i ≤ pv (periodPNat η hη) η.width j → i ∈ T)
    {P : Lambda} (hP : P ∈ supported ℚ S) : compositionMap η P ∈ supported ℚ T := by
  have h : supported ℚ S ≤ (supported ℚ T).comap (compositionMap η) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨d, hd, he, _, hc⟩ := ooGamma_spec hη j
    change compositionMap η (X j) ∈ supported ℚ T
    rw [he]
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ (X_mem_supported.mpr (hp j hj _ le_rfl)))
      (supported_mono (fun i hi => hp j hj i hi.le) hd)
    apply supported_mono _ hc
    intro i (hi : (i : ℕ) < η.period.toNat)
    exact hp j hj i (hi.le.trans (period_le_pivot hη j))
  exact h hP

private theorem chart_support_lt {η : MarkedInner} (hη : η.IsLegal) {j : ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ {i | i < j}) :
    compositionMap η P ∈ supported ℚ {i | i < pv (periodPNat η hη) η.width j} :=
  chart_support hη (fun _ hk _ hi => lt_of_le_of_lt hi (pv_lt_pv hk)) hP

private theorem chart_residue_kernel {η : MarkedInner} (hη : η.IsLegal)
    {V F : Diagram} {hV : CornerGluing.IsConnectedSkew V} {hF : CornerGluing.IsConnectedSkew F}
    (c : SelectedCoordinate F hF)
    (hΦ : compositionMap η (CornerGluing.cellSchur V hV.1) =
      fullNormalizer η V * CornerGluing.cellSchur F hF.1) (P : Lambda) :
    c.residueMap (compositionMap η P) = 0 ↔ CornerGluing.cellSchur V hV.1 ∣ P := by
  constructor
  · intro hz
    by_cases hP : P = 0
    · rw [hP]
      exact dvd_zero _
    have hd := (c.residueMap_eq_zero_iff _).mp hz
    apply dvd_of_image_dvd hη hP (SkewRibbonPeriod.fullNormalizer_ne_zero hη V)
      (degreeOf_pv_eq_zero_of_low hη (fullNormalizer_mem_supported hη V))
    rw [hΦ]
    exact mul_dvd_mul_left _ hd
  · rintro ⟨Q, rfl⟩
    rw [map_mul, hΦ, map_mul, map_mul, (c.residueMap_eq_zero_iff _).mpr dvd_rfl,
      mul_zero, zero_mul]

private theorem retained_product_under_residue {V : Diagram}
    {hV : CornerGluing.IsConnectedSkew V} (c : SelectedCoordinate V hV)
    {F : Type*} [Field F] (r : Lambda →+* F)
    (hker : ∀ Q, r Q = 0 ↔ CornerGluing.cellSchur V hV.1 ∣ Q)
    {n : ℕ} (P : CornerGluing.Profile n) (hB : 0 < originalSelectedCount (hD := hV) P)
    (hmax : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      CornerGluing.span A ≤ (c.top : ℕ)) :
    let I := Fin (originalSelectedCount (hD := hV) P + 1)
    let K (i : I) := c.originalHessenbergTop P hB i i le_rfl
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ U Q : I → Lambda,
      (∀ i, U i ∈ supported ℚ {j | j < K i} ∧ polynomialSpan (Q i) ≤ (c.top : ℕ) ∧
        r (Q i) ≠ 0) ∧
      r P.schur = (ε : F) * r (originalRemovedMatrix (hD := hV) P).det *
        ∏ i, (r (X (K i)) + r (U i) / r (Q i)) := by
  classical
  let I := Fin (originalSelectedCount (hD := hV) P + 1)
  let K (i : I) := c.originalHessenbergTop P hB i i le_rfl
  have hden (q : c.selectedIdeal.primeCompl) : r (q : Lambda) ≠ 0 := by
    intro h
    exact q.2 ((c.mem_selectedIdeal _).mpr ((hker _).mp h))
  let e : c.RegularRing →+* F := IsLocalization.lift (fun q => (hden q).isUnit)
  have he (Q : Lambda) : e (algebraMap Lambda c.RegularRing Q) = r Q :=
    IsLocalization.lift_eq _ _
  have hfrac (p : Lambda) (q : c.selectedIdeal.primeCompl) :
      e (IsLocalization.mk' c.RegularRing p q) = r p / r q := by
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    field_simp [hden q]
  have hz {u : c.RegularRing} (h : c.regularResidue u = 0) : e u = 0 := by
    obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective c.selectedIdeal.primeCompl u
    have hp := (c.regularResidue_fraction_eq_zero_iff p q).mp h
    rw [hfrac, (hker p).mpr hp, zero_div]
  let D := c.originalHessenbergResponse P
  have htri : (D.map e).IsUpperTriangular := by
    intro i j h
    change e (c.originalHessenbergResponse P i j) = 0
    exact hz (c.originalHessenbergResponse_residue_upperTriangular P h)
  obtain ⟨ε, hε, hdet⟩ := c.originalHessenberg_local_signed_factorization P
  have hprod := congrArg e hdet
  rw [map_mul, map_mul, map_intCast, he, he] at hprod
  change r P.schur = (ε : F) * r (originalRemovedMatrix (hD := hV) P).det * e D.det at hprod
  rw [RingHom.map_det e D] at hprod
  change r P.schur = (ε : F) * r (originalRemovedMatrix (hD := hV) P).det * (D.map e).det at hprod
  rw [Matrix.det_of_isUpperTriangular htri] at hprod
  have hresponse (i : I) : ∃ U ∈ supported ℚ {j | j < K i}, ∃ Q : Lambda,
      polynomialSpan Q ≤ (c.top : ℕ) ∧ r Q ≠ 0 ∧
        e (D i i) = r (X (K i)) + r U / r Q := by
    have hki : c.top < K i := by
      have h := c.originalHessenbergDistance_gt_top P hB i i le_rfl
      rw [← c.originalHessenbergTop_coe P hB i i le_rfl] at h
      exact_mod_cast h
    obtain ⟨U, hU, Q, _, hQ, hQl, hDiag⟩ := c.originalLocalResponse_triangular_fraction P
      (originalHessenbergRows (hD := hV) P i) (originalHessenbergCols (hD := hV) P i)
      (K i) hki (c.originalHessenbergTop_coe P hB i i le_rfl).symm hmax
    let q : c.selectedIdeal.primeCompl := ⟨Q, fun hp => hQ ((c.mem_selectedIdeal _).mp hp)⟩
    have hloc : D i i = algebraMap Lambda c.RegularRing (X (K i)) +
        IsLocalization.mk' c.RegularRing U q := by
      apply c.regularEmbedding_injective
      rw [map_add, c.regularEmbedding_polynomial, c.regularEmbedding_fraction]
      exact hDiag
    refine ⟨U, hU, Q, hQl, hden q, ?_⟩
    rw [hloc, map_add, he, hfrac]
  choose U hU Q hQl hQ hDiag using hresponse
  refine ⟨ε, hε, U, Q, fun i => ⟨hU i, hQl i, hQ i⟩, ?_⟩
  exact hprod.trans (congrArg (fun x => (ε : F) * r (originalRemovedMatrix (hD := hV) P).det * x)
    (Finset.prod_congr rfl fun i _ => hDiag i))

private theorem source_product_under_residue {F : Type*} [Field F] [CharZero F]
    {D : Diagram} {n : ℕ} (r : Lambda →+* F) (B : ProbeOutsideBoard D n)
    (hzero : r (X 1) = 0)
    (hband : ∀ i j : Fin n, (j : ℕ) + 1 = i → X 1 ∣ B.entry i j) :
    r (cellSchur D) = (∏ i : Fin n, (-1 : F) ^ (B.cuts i).card) *
      ∏ i : Fin n, r (B.diagonal i) := by
  let φ : Lambda →ₐ[ℚ] MvPolynomial ℕ+ F :=
    { (MvPolynomial.C.comp r) with commutes' := RingHom.map_rat_algebraMap _ }
  have hφ : φ (X 1) = 0 := by
    change C (r (X 1)) = _
    rw [hzero, map_zero]
  have h := B.residue_product φ hφ hband
  change C (r (cellSchur D)) = C (∏ i : Fin n, (-1 : F) ^ (B.cuts i).card) *
    ∏ i : Fin n, C (r (B.diagonal i)) at h
  rw [← map_prod, ← map_mul] at h
  exact C_injective ℕ+ F h

private theorem low_residue_of_period {η : MarkedInner}
    {F : Diagram} {hF : CornerGluing.IsConnectedSkew F} (c : SelectedCoordinate F hF)
    (hperiod : η.period.toNat ≤ (c.top : ℕ)) {Q : Lambda}
    (hQ : IsBelow η.period.toNat Q) (hQ0 : Q ≠ 0) :
    c.residueMap Q ∈ residueLowerField c.top c.top ∧ c.residueMap Q ≠ 0 := by
  have hl : Q ∈ supported ℚ {i | i < c.top} :=
    supported_mono (fun _ (h : (_ : ℕ) < η.period.toNat) => h.trans_le hperiod) hQ
  exact ⟨c.residue_lower_polynomial hl, (c.residueMap_ne_zero_iff _).mpr (c.not_dvd_lower hQ0 hl)⟩

private theorem low_image {η : MarkedInner} (hη : η.IsLegal)
    {F : Diagram} {hF : CornerGluing.IsConnectedSkew F} (f : SelectedCoordinate F hF)
    {m : ℕ+} (hm : pv (periodPNat η hη) η.width m = f.top)
    {Q : Lambda} (hQ : polynomialSpan Q ≤ (m : ℕ)) :
    f.residueMap (compositionMap η Q) ∈ residueLowerField f.top f.top := by
  have hQ' : Q ∈ supported ℚ {i | i ≤ m} := by
    apply mem_supported.mpr
    exact fun i hi => (Finset.le_sup hi).trans hQ
  have hmono : Monotone (pv (periodPNat η hη) η.width) :=
    (show StrictMono (pv (periodPNat η hη) η.width) from fun _ _ h => pv_lt_pv h).monotone
  have hΦ : compositionMap η Q ∈ supported ℚ {i | i ≤ f.top} :=
    chart_support hη (fun j hj i hi => hi.trans ((hmono hj).trans_eq hm)) hQ'
  apply f.residue_span_mem_lower
  exact Finset.sup_le (mem_supported.mp hΦ)

private theorem represented_affine {η : MarkedInner} (hη : η.IsLegal)
    {F : Diagram} {hF : CornerGluing.IsConnectedSkew F} (f : SelectedCoordinate F hF)
    (hperiod : η.period.toNat ≤ (f.top : ℕ)) (j : ℕ+)
    (hj : f.top < pv (periodPNat η hη) η.width j) {R : OtherField f.top}
    (hR : R ∈ residuePolynomialBand f.top (pv (periodPNat η hη) η.width j)) :
    ∃ γ : residueLowerField f.top f.top, γ ≠ 0 ∧
      ∃ A : ResidueHigherPolynomial f.top,
        (∀ i ∈ A.vars, i < (⟨_, hj⟩ : ResidueHigherIndex f.top)) ∧
        f.residueMap (compositionMap η (X j)) + R =
          (γ : OtherField f.top) * residueHigherEval f.top (X ⟨_, hj⟩ + A) := by
  let J := pv (periodPNat η hη) η.width j
  obtain ⟨Q, hQ, hγ, hγ0, hγlow⟩ := ooGamma_spec hη j
  obtain ⟨hγl, hγn⟩ := low_residue_of_period (η := η) f hperiod hγlow hγ0
  let γ : residueLowerField f.top f.top := ⟨f.residueMap (ooGamma η hη j), hγl⟩
  have hEntry : f.residueMap Q + R ∈ residuePolynomialBand f.top J :=
    Subalgebra.add_mem _ (f.residue_supported_mem_band _ hQ) hR
  obtain ⟨A, hA, he⟩ := residuePolynomialBand_representative f.top J
    (Subalgebra.mul_mem _ (residueLowerField_mem_band _ _
      ((residueLowerField f.top f.top).inv_mem hγl)) hEntry)
  refine ⟨γ, fun h => hγn (congrArg Subtype.val h), A, hA, ?_⟩
  have hx : residueHigherEval f.top (X (⟨J, hj⟩ : ResidueHigherIndex f.top)) =
      f.residueMap (X J) := by
    rw [f.residueMap_other _ (ne_of_gt hj)]
    simp only [residueHigherEval, aeval_X, residueGenerator]
    rfl
  rw [map_add, hx, he, hγ, map_add, map_mul]
  change ↑γ * f.residueMap (X J) + f.residueMap Q + R =
    ↑γ * (f.residueMap (X J) + (↑γ : OtherField f.top)⁻¹ * (f.residueMap Q + R))
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hγn, one_mul, add_assoc]

private theorem represented_product {N : ℕ+} {ι : Type*} [Fintype ι]
    (γ : ι → residueLowerField N N) (P : ι → ResidueHigherPolynomial N)
    (r : ι → OtherField N) (hr : ∀ i, r i = (γ i : OtherField N) * residueHigherEval N (P i))
    (a : residueLowerField N N) :
    (a : OtherField N) * ∏ i, r i =
      residueHigherEval N (C (a * ∏ i, γ i) * ∏ i, P i) := by
  simp only [hr, Finset.prod_mul_distrib, map_mul, map_prod, residueHigherEval, aeval_C,
    Subfield.algebraMap_ofSubfield]
  rw [mul_assoc]
  rfl

private theorem compare_monic_products {N : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : ι → ResidueHigherIndex N) (K : κ → ResidueHigherIndex N)
    (P : ι → ResidueHigherPolynomial N) (Q : κ → ResidueHigherPolynomial N)
    (hP : ∀ i j, j ∈ (P i).vars → j < J i) (hQ : ∀ i j, j ∈ (Q i).vars → j < K i)
    {a b : residueLowerField N N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (C a : ResidueHigherPolynomial N) * ∏ i, (X (J i) + P i) =
      C b * ∏ j, (X (K j) + Q j)) :
    Multiset.Rel (fun i j => (J i).val = (K j).val) (univ : Finset ι).val
      (univ : Finset κ).val := by
  let U (i : ι) := X (J i) + P i
  let W (j : κ) := X (K j) + Q j
  have hass : Associated (∏ i, U i) (∏ j, W j) := by
    apply (associated_isUnit_mul_left_iff ((isUnit_iff_ne_zero.mpr ha).map C)).mp
    change Associated ((C a : ResidueHigherPolynomial N) * ∏ i, U i) _
    rw [h]
    exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hb).map C)
  have hrel : Multiset.Rel Associated ((univ : Finset ι).val.map U)
      ((univ : Finset κ).val.map W) := by
    apply prime_factors_unique
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hu
      exact SkewCornerDescent.monicTriangularPolynomial_prime (hP i)
    · intro w hw
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hw
      exact SkewCornerDescent.monicTriangularPolynomial_prime (hQ j)
    · exact hass
  exact (Multiset.rel_map.mp hrel).mono fun i _ j _ h =>
    congrArg Subtype.val ((SkewCornerDescent.monicTriangularPolynomial_associated_iff
      (hP i) (hQ j)).mp h).1

/-- All actual discrete-source section tops match the candidate's literal retained
Hessenberg tops in `lem:corner-spacing`, with multiplicities. The selected coordinate is
that of the inherited component. No ribbon assumption on the candidate is used. -/
theorem match_tops_before_ribbons {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D Y V : Diagram} (hV : IsConnectedSkew V) (c : SelectedCoordinate V hV)
    (hY : IsConnectedSkew Y)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {t n : ℕ} (B : ProbeOutsideBoard D (t + 1))
    (hband : ∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → X 1 ∣ B.entry i j)
    (hlen : ∀ i, 1 < B.length i)
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hYP : Y = translate v P.cells)
    (hB : 0 < originalSelectedCount (hD := hV) P)
    (hmax : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      CornerGluing.span A ≤ (c.top : ℕ)) :
    Multiset.Rel (fun i j =>
      pv (periodPNat ω hω) ω.width (B.length i) =
        pv (periodPNat η hη) η.width (c.originalHessenbergTop P hB j j le_rfl))
      (univ : Finset (Fin (t + 1))).val
      (univ : Finset (Fin (originalSelectedCount (hD := hV) P + 1))).val := by
  classical
  obtain ⟨f⟩ := exists_selectedCoordinate hω.1.1
  let I := Fin (originalSelectedCount (hD := hV) P + 1)
  let K (i : I) := c.originalHessenbergTop P hB i i le_rfl
  let rω := f.residueMap.comp (compositionMap ω).toRingHom
  let rη := f.residueMap.comp (compositionMap η).toRingHom
  let kω := pv (periodPNat ω hω) ω.width
  let kη := pv (periodPNat η hη) η.width
  have hωspan : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hηspan : CornerGluing.span ω.E = CornerGluing.span V * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hV hη
    rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner,
      ← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  have hLω : kω 1 = f.top := PNat.eq (by
    simpa only [kω, pv_coe, PNat.one_coe, one_mul, periodPNat_coe] using
      hωspan.symm.trans f.span_eq.symm)
  have hLη : kη c.top = f.top := PNat.eq (by
    simpa only [kη, pv_coe, periodPNat_coe, c.span_eq] using hηspan.symm.trans f.span_eq.symm)
  have hpω : ω.period.toNat ≤ (f.top : ℕ) := hLω ▸ period_le_pivot hω 1
  have hpη : η.period.toNat ≤ (f.top : ℕ) := hLη ▸ period_le_pivot hη c.top
  have hΦ : compositionMap η (CornerGluing.cellSchur V hV.1) =
      fullNormalizer η V * CornerGluing.cellSchur ω.E hω.1.1.1 := by
    rw [← cellSchur_eq_corner hV, ← cellSchur_eq_corner hω.1.1,
      compositionMap_cellSchur hη hV, hinner]
  have hker : ∀ Q, rη Q = 0 ↔ CornerGluing.cellSchur V hV.1 ∣ Q :=
    chart_residue_kernel hη (hV := hV) f hΦ
  have hα : rω (X 1) = 0 := by
    change f.residueMap (compositionMap ω (X 1)) = 0
    rw [compositionMap_X_one, cellSchur_eq_corner hω.1.1]
    exact (f.residueMap_eq_zero_iff _).mpr dvd_rfl
  have hD := source_product_under_residue rω B hα hband
  obtain ⟨ε, hε, U, Q, hUQ, hC⟩ := retained_product_under_residue c rη hker P hB hmax
  have hK (i : I) : c.top < K i := by
    have h := c.originalHessenbergDistance_gt_top P hB i i le_rfl
    rw [← c.originalHessenbergTop_coe P hB i i le_rfl] at h
    exact_mod_cast h
  let JW (i : Fin (t + 1)) : ResidueHigherIndex f.top :=
    ⟨kω (B.length i), hLω ▸ pv_lt_pv (hlen i)⟩
  let JE (i : I) : ResidueHigherIndex f.top := ⟨kη (K i), hLη ▸ pv_lt_pv (hK i)⟩
  have hSrc (i : Fin (t + 1)) : ∃ γ : residueLowerField f.top f.top, γ ≠ 0 ∧
      ∃ A : ResidueHigherPolynomial f.top, (∀ j ∈ A.vars, j < JW i) ∧
        rω (B.diagonal i) = (γ : OtherField f.top) * residueHigherEval f.top (X (JW i) + A) := by
    let j := B.length i
    let R := B.diagonal i - X j
    have hR : R ∈ supported ℚ {k | k < j} := probe_monic_ribbon_low j (B.cuts_valid i)
    obtain ⟨γ, hγ, A, hA, he⟩ := represented_affine hω f hpω j (JW i).prop
      (f.residue_supported_mem_band _ (chart_support_lt hω hR))
    refine ⟨γ, hγ, A, hA, ?_⟩
    change rω (X j) + rω R = _ at he
    rwa [← map_add, show X j + R = B.diagonal i by dsimp only [R]; abel] at he
  have hFine (i : I) : ∃ γ : residueLowerField f.top f.top, γ ≠ 0 ∧
      ∃ A : ResidueHigherPolynomial f.top, (∀ j ∈ A.vars, j < JE i) ∧
        rη (X (K i)) + rη (U i) / rη (Q i) =
          (γ : OtherField f.top) * residueHigherEval f.top (X (JE i) + A) := by
    have hQ := low_image hη f hLη (hUQ i).2.1
    have hU := f.residue_supported_mem_band _ (chart_support_lt hη (hUQ i).1)
    have hR : rη (U i) / rη (Q i) ∈ residuePolynomialBand f.top (kη (K i)) := by
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ hU
        (residueLowerField_mem_band _ _ ((residueLowerField _ _).inv_mem hQ))
    exact represented_affine hη f hpη (K i) (JE i).prop hR
  choose γω hγω Aω hAω hρW using hSrc
  choose γη hγη Aη hAη hρE using hFine
  have hYS : cellSchur Y = P.schur := by
    rw [hYP, cellSchur_translate, skewCellSchur_eq_corner P.isSkew_cells,
      CornerGluing.cellSchur_cells]
  have hCross : f.residueMap (fullNormalizer η Y) * rω (cellSchur D) =
      f.residueMap (fullNormalizer ω D) * rη P.schur := by
    change _ * f.residueMap (compositionMap ω (cellSchur D)) =
      _ * f.residueMap (compositionMap η P.schur)
    rw [← hYS, compositionMap_cellSchur hω B.connected, compositionMap_cellSchur hη hY,
      hPar, map_mul, map_mul, mul_left_comm]
  obtain ⟨hNω, hNω0⟩ := low_residue_of_period (η := ω) f hpω
    (fullNormalizer_mem_supported hω D) (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
  obtain ⟨hNη, hNη0⟩ := low_residue_of_period (η := η) f hpη
    (fullNormalizer_mem_supported hη Y) (SkewRibbonPeriod.fullNormalizer_ne_zero hη Y)
  let F := OtherField f.top
  let S := residueLowerField f.top f.top
  let d := (originalRemovedMatrix (hD := hV) P).det
  have hdl : rη d ∈ S :=
    low_image hη f hLη (originalRemovedMatrix_det_span_le P _
      (originalBlock_span_le_of_components P _ hmax))
  have hd0 : rη d ≠ 0 := by
    intro h
    exact (not_dvd_originalRemovedMatrix (hD := hV) P) ((hker d).mp h)
  have hε0 : (ε : F) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let sω : F := ∏ i : Fin (t + 1), (-1 : F) ^ (B.cuts i).card
  have hsω : sω ∈ S := S.prod_mem (fun i _ => S.pow_mem (S.neg_mem S.one_mem) _)
  have hsω0 : sω ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  let aω : S := ⟨f.residueMap (fullNormalizer η Y) * sω, S.mul_mem hNη hsω⟩
  let aη : S := ⟨f.residueMap (fullNormalizer ω D) * (ε : F) * rη d,
    S.mul_mem (S.mul_mem hNω (S.intCast_mem ε)) hdl⟩
  have haω : aω ≠ 0 := fun h => (mul_ne_zero hNη0 hsω0) (congrArg Subtype.val h)
  have haη : aη ≠ 0 := fun h => (mul_ne_zero (mul_ne_zero hNω0 hε0) hd0) (congrArg Subtype.val h)
  have hproducts : (aω : F) * (∏ i, rω (B.diagonal i)) =
      (aη : F) * ∏ i : I, (rη (X (K i)) + rη (U i) / rη (Q i)) := by
    rw [hD, hC] at hCross
    simpa only [aω, aη, sω, d, mul_assoc] using hCross
  rw [represented_product γω _ _ hρW aω, represented_product γη _ _ hρE aη] at hproducts
  exact compare_monic_products JW JE Aω Aη hAω hAη
    (mul_ne_zero haω (Finset.prod_ne_zero_iff.mpr fun i _ => hγω i))
    (mul_ne_zero haη (Finset.prod_ne_zero_iff.mpr fun i _ => hγη i))
    (residueHigherEval_injective _ hproducts)

/-- The strict-entry grid and the maximal-component buffer of `lem:corner-spacing`,
derived before determining whether the inherited component is a ribbon. The reference
component is the actual inherited child of `prop:beta-reduction`. -/
theorem beta_grid_and_buffer {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    {a b : ℕ} {d : ℤ} (hb : 2 ≤ b) (hd : 0 < d) (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hp : ω.period = a * d) (hq : η.period = b * d) :
    (∃ (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)),
      SectionGrid W B ∧ W.a = b ∧ W.m = 1 ∧ (CornerGluing.diagramInterior D).card = W.t) ∧
    (∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y), span A = span V →
      ∀ x ∈ A, (span V : ℤ) < content x - minContent Y ∧
        content x - minContent Y + 1 < (span Y : ℤ) - span V) := by
  classical
  let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card
  have htD : (CornerGluing.diagramInterior D).card = t :=
    CornerGluing.MarkedInner.interior_card_eq_component_card hdis
  have ht' : 0 < t := htD ▸ ht
  obtain ⟨B, hBband, hBlen⟩ := ProbeOutsideGeometry.exists_source_board_of_discrete hω.1 hdis ht'
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  obtain ⟨c⟩ := exists_selectedCoordinate hV
  obtain ⟨n, P, v, hYP⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hη.1
  have hYP' : Y = CornerGluing.translate v P.cells := hYP
  have hVmem' : V ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior (CornerGluing.translate v P.cells)) := hYP' ▸ hVmem
  obtain ⟨occurrence, _⟩ := exists_originalSelectedBlock_of_translated_component
    (hD := hV) P v V hVmem' rfl
  have hSpos : 0 < originalSelectedCount (hD := hV) P := originalSelectedCount_pos P occurrence
  have hmax := LegacyProbeConsumers.maximal_component_function hω hη hPar hinner hdis hVmem
  have hmaxP (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior P.cells)) : CornerGluing.span A ≤ (c.top : ℕ) := by
    have hAt : CornerGluing.translate v A ∈
        CornerGluing.edgeComponents (CornerGluing.diagramInterior Y) := by
      rw [hYP', CornerGluing.interior_translate, CornerGluing.edgeComponents_translate]
      exact mem_image_of_mem _ hA
    have h := (hmax _ hAt).1
    change CornerGluing.span (CornerGluing.translate v A) ≤ CornerGluing.span V at h
    rwa [CornerGluing.span_translate, ← c.span_eq] at h
  have hmatch := match_tops_before_ribbons hωl hηl hV c hη.1 hPar hinner B
    (fun i j h => by rw [hBband i j h]) (fun i => hBlen i) P v hYP hSpos hmaxP
  have hInnerSpan : (span V : ℤ) * η.period + η.width = ω.period + ω.width := by
    have h := MarkedInner.span_compose hV hηl
    rw [span_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hV) hωl.1.1 hinner,
      hωl.1.span_eq] at h
    exact h.symm
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
  have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hηl.period_pos.le
  have hp' : (periodPNat ω hωl : ℤ) = a * d := hp₀.trans hp
  have hq' : (periodPNat η hηl : ℤ) = b * d := hq₀.trans hq
  have hbase : pv (periodPNat ω hωl) ω.width 1 = pv (periodPNat η hηl) η.width c.top := by
    apply PNat.eq
    simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul, c.span_eq]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rwa [hp₀, hq₀, eq_comm]
  have hma : (c.top : ℕ) < a := by
    rw [c.span_eq]
    have hw := hωl.2.2.1.2
    rw [hp] at hw
    rw [hp, hq] at hInnerSpan
    exact_mod_cast selected_span_lt hd (by exact_mod_cast hb) (Int.natCast_nonneg η.width)
      hw (Int.natCast_nonneg (span V)) hInnerSpan
  let I := Fin (originalSelectedCount (hD := hV) P + 1)
  let K (i : I) := c.originalHessenbergTop P hSpos i i le_rfl
  have hgrid : Multiset.Rel (fun (i : Fin (t + 1)) (j : I) => ∃ k : ℕ, 0 < k ∧
      (B.length i : ℕ) = 1 + b * k ∧ (K j : ℕ) = (c.top : ℕ) + a * k)
      (univ : Finset (Fin (t + 1))).val (univ : Finset I).val :=
    hmatch.mono fun i _ _ _ h =>
      probe_section_grid_of_same_pivot hcop hd (by omega) hp' hq' hbase h (hBlen i)
  let k (i : Fin (t + 1)) := ((B.length i : ℕ) - 1) / b
  have hk (i : Fin (t + 1)) : 0 < k i ∧ (B.length i : ℕ) = 1 + b * k i := by
    obtain ⟨_, _, z, hz, hi, _⟩ := Multiset.exists_mem_of_rel_of_mem hgrid
      (show i ∈ (univ : Finset (Fin (t + 1))).val from mem_univ i)
    have he : k i = z := by
      dsimp only [k]
      rw [hi, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega : 0 < b)]
    rw [he]
    exact ⟨hz, hi⟩
  let W : BandLattice :=
    { t := t
      a := b
      m := 1
      k i := if hi : i < t + 1 then k ⟨i, hi⟩ else 1
      t_pos := ht'
      m_pos := Nat.one_pos
      spacing := by omega
      k_pos i := by
        split_ifs
        · exact (hk _).1
        · exact Nat.one_pos }
  have hG : SectionGrid W B := SectionGrid.of_singletons W B rfl (fun i => by
    change (B.length i : ℕ) = 1 + b * (if hi : (i : ℕ) < t + 1 then k ⟨i, hi⟩ else 1)
    rw [dite_eq_left i.isLt]
    exact (hk i).2) (fun i => hBband _ _ rfl)
  have hcap (j : I) : 2 * (c.top : ℤ) < originalHessenbergDistance (hD := hV) P j j := by
    obtain ⟨_, _, z, hz, _, hj⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hgrid)
      (show j ∈ (univ : Finset I).val from mem_univ j)
    have h := Nat.mul_le_mul_left a (show 1 ≤ z from hz)
    rw [Nat.mul_one] at h
    rw [← c.originalHessenbergTop_coe P hSpos j j le_rfl]
    exact_mod_cast (show 2 * (c.top : ℕ) < (K j : ℕ) by omega)
  refine ⟨⟨W, B, hG, rfl, rfl, htD⟩, ?_⟩
  intro A hA hAsp x hx
  have hAf : cellSchur A = cellSchur V := (hmax A hA).2 hAsp.ge
  rw [hYP', CornerGluing.interior_translate, CornerGluing.edgeComponents_translate] at hA
  obtain ⟨Z, hZ, hZA⟩ := mem_image.mp hA
  have hZc := CornerGluing.isConnectedSkew_component P.isSkew_cells.interior hZ
  have hZA' : translate v Z = A := hZA
  have hZf : cellSchur Z = cellSchur V := by
    have h := congrArg cellSchur hZA'
    rw [cellSchur_translate] at h
    exact h.trans hAf
  have hEq : CornerGluing.cellSchur V hV.1 =
      CornerGluing.cellSchur Z hZc.1 := by
    rw [← cellSchur_eq_corner hV, ← cellSchur_eq_corner hZc, hZf]
  have hx' : x - v ∈ Z := CornerGluing.mem_translate.mp (hZA.symm ▸ hx)
  have hBuf := LegacyProbeConsumers.selected_component_buffer_of_cap_tops P hV c hSpos
    (hcap 0) (hcap (Fin.last _)) hZ hEq (x - v) hx'
  have hMin : minContent Y = content v := by
    change CornerGluing.minContent Y = CornerGluing.content v
    rw [hYP', CornerGluing.minContent_translate P.isConnectedSkew_cells.2.1,
      P.minContent_cells, zero_add]
  have hSpan : (span Y : ℤ) = P.xi 0 := by
    change (CornerGluing.span Y : ℤ) = _
    rw [hYP', CornerGluing.span_translate, P.span_cells_eq_topVar]
    exact P.topVar_coe
  rw [hMin, hSpan, ← MarkedInner.content_sub]
  have hWidth : (c.top : ℤ) = (span V : ℤ) := by exact_mod_cast c.span_eq
  rw [hWidth] at hBuf
  exact hBuf

/-- `prop:older-probe-consumers` on the supplied strict discrete-source charts.
The branch condition says either that the inners have equal functions, or that all
candidate component spans agree and the candidate has no zero row gap unless both marks
are mixed. Maximal components have the same function, so the uniform branch needs no
separate Schur-equality or ribbon hypothesis. -/
theorem older_probe_consumers_of_actual_charts {ω η : MarkedInner} {D Y : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hminω : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hminη : (GluingCore.Chart.mk Y (toCornerMark η).toGluing).IsSourceMinimal
      ((toCornerMark η).toGluing.compose Y))
    (hnlω : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hnlη : ¬ GluingCore.LineInner (toCornerMark η).toGluing)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hCase : cellSchur ω.E = cellSchur η.E ∨
      ((∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
          ∀ B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y), span A = span B) ∧
        ((∀ r, GluingCore.rowOverlap Y r ≠ 1) ∨ (ω.case.IsMixed ∧ η.case.IsMixed))))
    (hKeys : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) : False := by
  rcases hCase with hOne | ⟨hSpans, hAttach⟩
  · exact MixedAlphaProbes.alpha_not_lt hω hη hminω hnlω hPar hOne hdis ht hnd hKeys hlt
  · let χ := GluingCore.Chart.mk D (toCornerMark ω).toGluing
    let ψ := GluingCore.Chart.mk Y (toCornerMark η).toGluing
    have hωl := hω.2.2.2
    have hηl := hη.2.2.2
    have compose_eq (μ : MarkedInner) (S : Diagram) :
        (toCornerMark μ).toGluing.compose S = μ.compose S :=
      ((toCornerMark μ).toGluing_compose S).trans (toCornerMark_compose μ S)
    have bridge {G : Diagram} (hG : IsConnectedSkew G) : cellSchur G = GluingCore.cellSchur G :=
      (cellSchur_eq_corner hG).trans (CornerGluing.cellSchur_eq_gluing G hG.1)
    have hParG : GluingCore.cellSchur χ.parent = GluingCore.cellSchur ψ.parent := by
      change GluingCore.cellSchur ((toCornerMark ω).toGluing.compose D) =
        GluingCore.cellSchur ((toCornerMark η).toGluing.compose Y)
      rw [compose_eq, compose_eq]
      exact (bridge (hωl.isConnectedSkew_compose hω.1)).symm.trans
        (hPar.trans (bridge (hηl.isConnectedSkew_compose hη.1)))
    obtain ⟨V, hVmem, hVc, hAncestry, -, -⟩ :=
      GluingCore.beta_reduction (χ := χ) (ψ := ψ) hminω hminη hParG hlt hnlη hdis (card_pos.mp ht)
    have hinner : cellSchur (η.compose V) = cellSchur ω.E := by
      change GluingCore.cellSchur ω.E =
        GluingCore.cellSchur ((toCornerMark η).toGluing.compose V) at hAncestry
      rw [compose_eq] at hAncestry
      exact (bridge (hηl.isConnectedSkew_compose hVc)).trans
        (hAncestry.symm.trans (bridge hωl.1.1).symm)
    have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
    have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hηl.period_pos.le
    have hqpos : 0 < η.period.toNat := by
      have hq : (0 : ℤ) < (η.period.toNat : ℤ) := by
        rw [hq₀]
        exact hηl.period_pos
      exact_mod_cast hq
    have hlt' : η.period.toNat < ω.period.toNat := by omega
    have hnd' : ¬ η.period.toNat ∣ ω.period.toNat := fun h =>
      hnd (by simpa only [hq₀, hp₀] using Int.natCast_dvd_natCast.mpr h)
    obtain ⟨a, b, d, hp, hq, hcop, hb, -, hd⟩ := gcd_data hqpos hlt' hnd'
    have hp' : ω.period = (a : ℤ) * d := hp₀.symm.trans (by exact_mod_cast hp)
    have hq' : η.period = (b : ℤ) * d := hq₀.symm.trans (by exact_mod_cast hq)
    obtain ⟨hGrid, hBuffer⟩ := beta_grid_and_buffer hω hη hPar hinner hdis ht hVmem
      hb (by exact_mod_cast hd) hcop.isCoprime hp' hq'
    have hmax := LegacyProbeConsumers.maximal_component_function hω hη hPar hinner hdis hVmem
    have huniform (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents
        (CornerGluing.diagramInterior Y)) : cellSchur A = cellSchur V :=
      (hmax A hA).2 (hSpans V hVmem A hA).le
    have hMixed (r : ℤ) (hr : GluingCore.rowOverlap Y r = 1) :
        ω.case.IsMixed ∧ η.case.IsMixed :=
      hAttach.resolve_left fun h => h r hr
    exact LegacyProbeConsumers.older_probe_consumers hω hη hminω hnlω hPar hdis ht hlt hnd
      hVmem hinner hb (by exact_mod_cast hd) hcop.isCoprime hp' hq'
      (fun _ => hGrid) (fun _ => huniform) (fun _ => hBuffer) (fun _ => hMixed) hKeys

end SkewPeriodComparison.CornerSpacingResponses
