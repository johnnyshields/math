-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentNonribbon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentNonribbon.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentNonribbon.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptyParentCross
import SkewPeriodComparison.EmptyParentBands

/-!
# The narrow nonribbon empty-candidate obstruction

The normalized source row cross relation in `lem:empty-nonribbon` is
incompatible with the scaled residue at a transported interior component
of the inherited outer. No literal landing of the source inner is used.
-/

namespace SkewPeriodComparison.EmptyParentNonribbon

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open ProbeResidueReduction SquareCapRoot
open SkewCornerDescent.Matrix (polynomialSpan polynomialSpan_le_of_dvd
  polynomialSpan_mul_le polynomialSpan_pow_le)

private noncomputable abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)
private noncomputable abbrev Θ (ω : MarkedInner) (hω : ω.IsLegal) :=
  (toCornerMark ω).normalTheta (toCornerMark_isLegal hω)

noncomputable local instance : Algebra ℚ (FractionRing Lambda) := OreLocalization.instAlgebra

private noncomputable abbrev intoFrac : Lambda →ₐ[ℚ] FractionRing Lambda :=
  (algebraMap Lambda (FractionRing Lambda)).toRatAlgHom

/-- The exponent of a nonzero monomial which is a rational `b`-th power
must be divisible by `b`, including for negative exponents. -/
private theorem residue_power_impossible {K : Type*} [Field K] {b v : ℕ}
    (hv : 0 < v) (hvb : v < b) (u : RatFunc K) {c : K} (hc : c ≠ 0)
    (h : u ^ b = RatFunc.C c * (RatFunc.X : RatFunc K) ^ (-(v : ℤ))) : False := by
  let Q : Polynomial K := Polynomial.X ^ b
  have he : Polynomial.aeval u Q = RatFunc.C c * (RatFunc.X : RatFunc K) ^ (-(v : ℤ)) := by
    simpa only [Q, map_pow, Polynomial.aeval_X] using h
  have hvZ : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have hd := graded_residue_dvd_of_weight hc (neg_ne_zero.mpr hvZ) he
  rw [show Q.natDegree = b by simp [Q], dvd_neg] at hd
  have hd' : b ∣ v := by exact_mod_cast hd
  exact (not_le_of_gt hvb) (Nat.le_of_dvd hv hd')

/-- At a residue where the actual source middle vanishes, an image of outer
weight `N` cannot be a low multiple of the source row if its weight is
`(b + 1) * |V| - v`. Only nonzero residues of the actual row and inner are
needed; transcendence of the prospective domino ratio is unnecessary. -/
private theorem exclude_at_residue {K : Type*} [Field K] [CharZero K]
    {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V W : Diagram} (hV : IsConnectedSkew V) (hW : IsConnectedSkew W)
    (hIn : cellSchur (η.compose V) = cellSchur ω.E)
    (hChild : cellSchur (η.compose W) ∣ normalizerDiagonal ω)
    (ev : Lambda →ₐ[ℚ] K)
    (hunit : ∀ A : Lambda, IsBelow η.period.toNat A → A ≠ 0 → ev A ≠ 0)
    (hzero : ev (cellSchur (η.compose W)) = 0)
    (hf : ev (cellSchur ω.E) ≠ 0) {b v N : ℕ} (hv : 0 < v) (hvb : v < b)
    (hN : N + v = (b + 1) * V.card)
    (hRow : ev (compositionMap ω (X b.succPNat)) ≠ 0)
    {P : Lambda} (hP : P.IsWeightedHomogeneous degWeight N)
    (hEq : LowRatio η.period.toNat (compositionMap η P) (compositionMap ω (X b.succPNat))) :
    False := by
  obtain ⟨σ, hlow, hsc⟩ := actual_fine_scaling hη ev hunit
  let L := RatFunc K
  let t : L := RatFunc.X
  let e : K →+* L := algebraMap K L
  let f := cellSchur ω.E
  let S := compositionMap ω (X b.succPNat)
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hex {X₀ : Diagram} (hc : IsConnectedSkew X₀) :
      σ (cellSchur (η.compose X₀)) =
        t ^ X₀.card * e (ev (cellSchur (η.compose X₀))) := by
    let M := fullNormalizer η X₀
    have hlam := fullNormalizer_mem_supported hη X₀
    have hM := hunit M hlam (SkewRibbonPeriod.fullNormalizer_ne_zero hη X₀)
    have h := hsc (cellSchur X₀) X₀.card (isWeightedHomogeneous_cellSchur hc.1)
    rw [compositionMap_cellSchur hη hc, map_mul, hlow _ hlam, map_mul, map_mul] at h
    change e (ev M) * σ (cellSchur (η.compose X₀)) =
      t ^ X₀.card * (e (ev M) * e (ev (cellSchur (η.compose X₀)))) at h
    apply mul_left_cancel₀ ((map_ne_zero e).mpr hM)
    exact h.trans (by ring)
  have hfσ : σ f = t ^ V.card * e (ev f) := by
    simpa only [f, hIn] using hex hV
  have hfσ₀ : σ f ≠ 0 := by
    rw [hfσ]
    exact mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero e).mpr hf)
  obtain ⟨Z, hZ⟩ := hChild
  have hZσ : σ (normalizerDiagonal ω) = 0 := by rw [hZ, map_mul, hex hW, hzero, map_zero, mul_zero, zero_mul]
  let u := σ (compositionMap ω (X 2)) / (σ f) ^ 2
  have hRowσ := source_residue_row_collapse hω σ hZσ hfσ₀
    (isWeightedHomogeneous_X ℚ rowWeight b.succPNat)
  have hRowσ' : σ S = (σ f) ^ (b + 1) * u ^ b := by
    simpa only [S, f, u, rowCollapse, MvPolynomial.aeval_X, Nat.succPNat_coe,
      Nat.succ_eq_add_one, Nat.add_sub_cancel, map_pow, Polynomial.aeval_X] using hRowσ
  obtain ⟨A, B, hAl, hBl, hA₀, hB₀, hAB⟩ := hEq
  have hBe := hunit B hBl hB₀
  let C₀ := ev A * ev (compositionMap η P)
  let C₁ := ev B * (ev f) ^ (b + 1)
  have hC₀ : C₀ ≠ 0 := by
    change ev A * ev (compositionMap η P) ≠ 0
    rw [← map_mul, hAB, map_mul]
    exact mul_ne_zero hBe hRow
  have hC₁ : C₁ ≠ 0 := mul_ne_zero hBe (pow_ne_zero _ hf)
  have he : e C₀ * t ^ N = e C₁ * (t ^ (N + v) * u ^ b) := by
    have h := congrArg σ hAB
    rw [map_mul, map_mul, hlow _ hAl, hlow _ hBl, hsc P N hP, hRowσ', hfσ,
      mul_pow, ← pow_mul, Nat.mul_comm V.card, ← hN] at h
    dsimp only [C₀, C₁]
    simp only [map_mul, map_pow]
    exact (by convert h using 1 <;> ring)
  have hMon : u ^ b = RatFunc.C (C₀ / C₁) * t ^ (-(v : ℤ)) := by
    have hcc : RatFunc.C (C₀ / C₁) = e C₀ / e C₁ := by
      rw [← RatFunc.algebraMap_eq_C, map_div₀]
    rw [hcc, zpow_neg, zpow_natCast]
    have hC : e C₁ ≠ 0 := (map_ne_zero e).mpr hC₁
    apply mul_left_cancel₀ (mul_ne_zero hC (pow_ne_zero (N + v) ht))
    calc
      _ = e C₀ * t ^ N := by rw [he]; ring
      _ = _ := by
        rw [pow_add, div_eq_mul_inv]
        calc
          _ = e C₀ * t ^ N * (e C₁ * (e C₁)⁻¹) * (t ^ v * (t ^ v)⁻¹) := by
            rw [mul_inv_cancel₀ hC, mul_inv_cancel₀ (pow_ne_zero v ht), mul_one, mul_one]
          _ = _ := by ring
  exact residue_power_impossible hv hvb u (div_ne_zero hC₀ hC₁) hMon

private theorem normalized_weight (β : ℕ+ → Lambda) (K Q : Lambda) (hK : K ≠ 0)
    {w : ℕ} (hQ : Q.IsWeightedHomogeneous degWeight w) :
    intoFrac (MvPolynomial.aeval β Q) = intoFrac K ^ w * normalizedRowEval β K Q := by
  have hw (d : ℕ+ →₀ ℕ) (hd : d ∈ Q.support) : Finsupp.weight degWeight d = w :=
    hQ (mem_support_iff.mp hd)
  have he : clearedNumerator β K Q w = MvPolynomial.aeval β Q := by
    unfold clearedNumerator
    conv_rhs => rw [Q.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun d hd => ?_
    have h : Finsupp.weight (fun i : ℕ+ => (i : ℕ)) d = w := hw d hd
    rw [h, Nat.sub_self, pow_zero, one_mul]
  have h := clearedNumerator_map β K Q hK w (fun d hd => (hw d hd).le)
  change intoFrac (clearedNumerator β K Q w) = _ at h
  rwa [he] at h

private theorem image_weight (β : ℕ+ → Lambda) {c : ℕ} (hc : 0 < c)
    (hβ : ∀ j, (β j).IsWeightedHomogeneous degWeight (c * (j : ℕ)))
    {P : Lambda} {w : ℕ} (hp : P.IsWeightedHomogeneous degWeight w) :
    (MvPolynomial.aeval β P).IsWeightedHomogeneous degWeight (c * w) := by
  have hw := image_weight_projection β c w hc hβ P
  change weightedHomogeneousComponent degWeight (c * w) (MvPolynomial.aeval β P) =
    MvPolynomial.aeval β (weightedHomogeneousComponent degWeight w P) at hw
  rw [hp.weightedHomogeneousComponent_same] at hw
  rw [← hw]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

private theorem empty_normalizers {η : MarkedInner} (hη : η.IsLegalEmpty) :
    normalizerRow η = 1 ∧ normalizerColumn η = 1 ∧ normalizerDiagonal η = corner η.E := by
  have hn : ¬ (toCornerMark η).W.Nonempty := by
    change ¬ η.W.Nonempty
    simp [hη.2]
  rw [normalizerRow_eq hη.1, normalizerColumn_eq hη.1, normalizerDiagonal_eq hη.1]
  simp only [CornerGluing.MarkedInner.normalA, CornerGluing.MarkedInner.normalB,
    CornerGluing.MarkedInner.normalC, dite_eq_right hn, true_and]
  exact (skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hη.1.1.1.1)).symm

private theorem empty_fullNormalizer {η : MarkedInner} (hη : η.IsLegalEmpty)
    {D : Diagram} (hD : IsSkew D) :
    fullNormalizer η D = (corner η.E) ^ (CornerGluing.diagramInterior D).card := by
  obtain ⟨hA, hB, hK⟩ := empty_normalizers hη
  have ho : η.IsOrdinary := by simp [MarkedInner.IsOrdinary, AttachCase.IsMixed, hη.case_a]
  have hd := CornerGluing.card_eq_span_add_interior hD
  change D.card = span D + (CornerGluing.diagramInterior D).card at hd
  rw [fullNormalizer, signExponent_ordinary ho, pow_zero, one_mul, normalizationFactor,
    hA, hB, hK, one_pow, one_pow, one_mul, one_mul, hd, Nat.add_sub_cancel_left]

private theorem corner_ne_zero {D : Diagram} (hD : IsSkew D) : corner D ≠ 0 := by
  change cellSchur (CornerGluing.diagramInterior D) ≠ 0
  rw [skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hD)]
  exact CornerGluing.cellSchur_ne_zero _ _

private theorem corner_weight {D : Diagram} (hD : IsSkew D) :
    (corner D).IsWeightedHomogeneous degWeight (CornerGluing.diagramInterior D).card :=
  isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hD)

private theorem theta_weight {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty) :
    (Θ ω hω).IsWeightedHomogeneous degWeight
      ((toCornerMark ω).lowerCap.card + (toCornerMark ω).upperCap.card) := by
  let ω' := toCornerMark ω
  let hω' := toCornerMark_isLegal hω
  change (ω'.normalTheta hω').IsWeightedHomogeneous degWeight _
  have hW' : ω'.W.Nonempty := hW
  simp only [CornerGluing.MarkedInner.normalTheta, dite_eq_left hW', CornerGluing.MarkedInner.capTheta]
  rw [CornerGluing.cellSchur_eq_gluing, CornerGluing.cellSchur_eq_gluing]
  exact (GluingCore.isWeightedHomogeneous_cellSchur (hω'.isSkew_lowerCap hW)).mul
    (GluingCore.isWeightedHomogeneous_cellSchur (hω'.isSkew_upperCap hW))

private theorem K_low {η : MarkedInner} (hη : η.IsLegalEmpty) :
    polynomialSpan (corner η.E) < η.period.toNat := by
  let h := toCornerMark_isLegal hη.1
  have he := h.empty_cofactor_span_le hη.2
  change (polynomialSpan (CornerGluing.cellSchur (CornerGluing.diagramInterior η.E)
    (CornerGluing.IsSkew.interior hη.1.1.1.1)) : ℤ) ≤ max 0 (η.period - 2) at he
  rw [← skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hη.1.1.1.1)] at he
  have hp := hη.1.period_pos
  have hcast : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hp.le
  have hs : (polynomialSpan (corner η.E) : ℤ) < η.period := by
    change (polynomialSpan (corner η.E) : ℤ) ≤ max 0 (η.period - 2) at he
    omega
  exact_mod_cast (show (polynomialSpan (corner η.E) : ℤ) < (η.period.toNat : ℤ) by rwa [hcast])

private theorem source_cap_spans {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hw : ω.width < η.period.toNat) :
    polynomialSpan (Θ ω hω) < η.period.toNat ∧
      polynomialSpan (normalizerColumn ω) < η.period.toNat := by
  let h := toCornerMark_isLegal hω
  have hB := h.normal_mark_spans.2
  have hΘ := h.normalTheta_span_le
  rw [toCornerMark_width] at hΘ hB
  rw [← normalizerColumn_eq hω] at hB
  change (polynomialSpan (Θ ω hω) : ℤ) ≤ _ at hΘ
  have hp₀ := hη.period_pos
  have hp : (0 : ℤ) < η.period.toNat := by omega
  have hw' : (ω.width : ℤ) < η.period.toNat := by exact_mod_cast hw
  exact ⟨by exact_mod_cast (show (polynomialSpan (Θ ω hω) : ℤ) < η.period.toNat by omega),
    by exact_mod_cast (show (polynomialSpan (normalizerColumn ω) : ℤ) < η.period.toNat by omega)⟩

private theorem raw_preimage {n : ℕ} (U : CornerGluing.Profile n)
    (S A B : Lambda) (hS : S ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hBs : polynomialSpan B < span U.cells)
    {b w : ℕ} (hSa : (S * A).IsWeightedHomogeneous degWeight (U.cells.card * w + b))
    (hBw : B.IsWeightedHomogeneous degWeight b)
    (h : let β := (CornerGluing.emptyMarkH U.cells).rowSchur
          (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
         ∃ F G : Lambda, G ≠ 0 ∧ MvPolynomial.aeval β G * (S * A) = MvPolynomial.aeval β F * B) :
    let η := emptyMarkH U.cells
    ∃ P : Lambda, P.IsWeightedHomogeneous degWeight w ∧
      compositionMap η P * B = S * A := by
  let β := (CornerGluing.emptyMarkH U.cells).rowSchur
    (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
  let Φ : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval β
  obtain ⟨F, G, hG, hEq⟩ := h
  change Φ G * (S * A) = Φ F * B at hEq
  obtain ⟨ε, r, hr, hrB, hε⟩ := EmptyParentBands.actual_specialization_low U B hB hBs
  obtain ⟨T, hT⟩ := EmptyParentBands.low_numerator_dvd_of_cross Φ ε hε S A B F G hG r hr hrB hEq
  have hT₀ : T ≠ 0 := fun h => mul_ne_zero hS hA (by rw [hT, h, mul_zero])
  have hTwprod : (T * B).IsWeightedHomogeneous degWeight (U.cells.card * w + b) := by
    rw [mul_comm, ← hT]
    exact hSa
  obtain ⟨z, hz⟩ := exists_isWeightedHomogeneous_of_mul hT₀ hB hTwprod
  have hz' := IsWeightedHomogeneous.inj_right (mul_ne_zero hT₀ hB) (hz.mul hBw) hTwprod
  have hTwt : T.IsWeightedHomogeneous degWeight (U.cells.card * w) :=
    Nat.add_right_cancel hz' ▸ hz
  have hCross : Φ G * T = Φ F := by
    rw [hT] at hEq
    apply mul_right_cancel₀ hB
    calc
      _ = Φ G * (B * T) := by ring
      _ = _ := hEq
  have he := polynomial_preimage_of_cleared_fraction Φ ε hε T F G hG hCross
  have hc : 0 < U.cells.card := card_pos.mpr U.isConnectedSkew_cells.2.1
  let P := weightedHomogeneousComponent degWeight w (ε T)
  have hPRaw : Φ P = T := by
    have hh := image_weight_projection β U.cells.card w hc (EmptyParentBands.empty_row_weight U) (ε T)
    change weightedHomogeneousComponent degWeight (U.cells.card * w) (Φ (ε T)) = Φ P at hh
    rw [he, hTwt.weightedHomogeneousComponent_same] at hh
    exact hh.symm
  refine ⟨P, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rw [EmptyParentCross.map_empty_eq_rows U]
  change Φ P * B = S * A
  rw [hPRaw, hT, mul_comm]

private theorem span_lt_of_low {q : ℕ} (hq : 0 < q) {P : Lambda} (hP : IsBelow q P) :
    polynomialSpan P < q :=
  (Finset.sup_lt_iff hq).mpr (fun _ hj => mem_supported.mp hP hj)

private theorem schur_span {D : Diagram} (hD : IsConnectedSkew D) :
    polynomialSpan (cellSchur D) = span D := by
  rw [cellSchur_eq_corner hD]
  exact CornerGluing.polynomialSpan_cellSchur hD

private theorem not_dvd_of_distinct_spans {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (hs : span D < span E) : ¬ cellSchur D ∣ cellSchur E := by
  intro h
  have hD' := irreducible_cellSchur_connected hD
  have hE' := irreducible_cellSchur_connected hE
  have he := CornerGluing.MarkedInner.polynomialSpan_eq_of_associated hE'.ne_zero
    (hD'.associated_of_dvd hE' h)
  rw [schur_span hD, schur_span hE] at he
  exact hs.ne he

private theorem composition_span_empty {η : MarkedInner} (hη : η.IsLegalEmpty)
    {D : Diagram} (hD : IsConnectedSkew D) :
    span (η.compose D) = span D * η.period.toNat := by
  have h := MarkedInner.span_compose hD hη.1
  have hc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
  have hw : (η.width : ℤ) = 0 := hη.width_zero
  rw [hw, add_zero, ← hc] at h
  exact_mod_cast h

private theorem transported_nonribbon_child {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegalEmpty) {V : Diagram} (hV : IsConnectedSkew V)
    (hv : (CornerGluing.diagramInterior V).Nonempty)
    (hIn : cellSchur (η.compose V) = cellSchur ω.E) (hw : ω.width < η.period.toNat) :
    ∃ W : Diagram, IsConnectedSkew W ∧ IsConnectedSkew (η.compose W) ∧
      η.period.toNat ≤ span (η.compose W) ∧ span (η.compose W) < span ω.E ∧
      cellSchur (η.compose W) ∣ normalizerDiagonal ω := by
  classical
  let V₀ := CornerGluing.diagramInterior V
  have hv₁ := hv
  obtain ⟨x, hx⟩ := hv₁
  change x ∈ V₀ at hx
  rw [← CornerGluing.biUnion_edgeComponents V₀, mem_biUnion] at hx
  obtain ⟨W, hW, _⟩ := hx
  have hWo := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hW
  have hWc := hη.1.isConnectedSkew_compose hWo
  have hV₂ : 2 ≤ V.card := by
    have h := CornerGluing.card_eq_span_add_interior hV.1
    have hspan : 0 < span V := card_pos.mpr (hV.2.1.image _)
    have hi : 0 < V₀.card := card_pos.mpr hv
    change V.card = span V + V₀.card at h
    omega
  have hWp : 0 < span W := card_pos.mpr (hWo.2.1.image _)
  have hq : 0 < η.period.toNat := by have hp := hη.1.period_pos; omega
  have hl : η.period.toNat ≤ span (η.compose W) := by
    rw [composition_span_empty hη hWo]
    exact Nat.le_mul_of_pos_left _ hWp
  have hh : span (η.compose W) < span ω.E := by
    have hi := Finset.single_le_sum (f := fun C => CornerGluing.span C) (fun _ _ => Nat.zero_le _) hW
    have hj := CornerGluing.interior_component_spans_le hV hV₂
    have hk : span W < span V := by
      change span W ≤ _ at hi
      change (∑ C ∈ CornerGluing.edgeComponents V₀, CornerGluing.span C) + 2 ≤ span V at hj
      omega
    rw [← span_eq_of_cellSchur_eq (hη.1.isConnectedSkew_compose hV) hω.1.1 hIn,
      composition_span_empty hη hWo, composition_span_empty hη hV]
    exact Nat.mul_lt_mul_of_pos_right hk hq
  refine ⟨W, hWo, hWc, hl, hh, ?_⟩
  let ξ := cellSchur (η.compose W)
  have hp : Prime ξ := (irreducible_cellSchur_connected hWc).prime
  obtain ⟨A, B, hAl, _, hA₀, _, hEq⟩ := narrow_middle_ancestry hω hη.1 hV hV₂ hIn hw
  have hΓ : cellSchur W ∣ corner V := by
    have he := CornerGluing.component_cellSchur_dvd
      (CornerGluing.IsSkew.interior hV.1) hW
    rw [cornerCellSchur_eq, cornerCellSchur_eq] at he
    exact he
  have hξ : ξ ∣ compositionMap η (corner V) := by
    apply dvd_trans _ (map_dvd (compositionMap η) hΓ)
    rw [compositionMap_cellSchur hη.1 hWo]
    exact dvd_mul_left _ _
  have hξAz : ξ ∣ A * normalizerDiagonal ω := by
    rw [hEq]
    exact dvd_mul_of_dvd_right hξ B
  exact (hp.dvd_mul.mp hξAz).resolve_left (fun h => by
    have he := (polynomialSpan_le_of_dvd hA₀ h).trans_lt (span_lt_of_low hq hAl)
    rw [schur_span hWc] at he
    exact (not_lt_of_ge hl) he)

set_option maxHeartbeats 1500000 in
private theorem exclude_raw_row {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegalEmpty) {V : Diagram} (hV : IsConnectedSkew V)
    (hv₀ : (CornerGluing.diagramInterior V).Nonempty)
    (hIn : cellSchur (η.compose V) = cellSchur ω.E) (hw : ω.width < η.period.toNat)
    {P : Lambda} {b v N : ℕ} (hv : 0 < v) (hvb : v < b)
    (hN : N + v = (b + 1) * V.card) (hP : P.IsWeightedHomogeneous degWeight N)
    (hEq : LowRatio η.period.toNat (compositionMap η P) (compositionMap ω (X b.succPNat))) :
    False := by
  classical
  obtain ⟨W, hW, hWc, hl, hspan, hchild⟩ := transported_nonribbon_child hω hη hV hv₀ hIn hw
  let ξ := cellSchur (η.compose W)
  have hξ : Prime ξ := (irreducible_cellSchur_connected hWc).prime
  let I : Ideal Lambda := Ideal.span ({ξ} : Set Lambda)
  have : I.IsPrime := (Ideal.span_singleton_prime hξ.ne_zero).mpr hξ
  let S := Lambda ⧸ I
  let L := FractionRing S
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap ℚ S).injective
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective S L)
  let lift : S →ₐ[ℚ] L :=
    { toRingHom := algebraMap S L
      commutes' := fun q => DFunLike.congr_fun (Subsingleton.elim
        ((algebraMap S L).comp (algebraMap ℚ S)) (algebraMap ℚ L)) q }
  let ev := lift.comp (Ideal.Quotient.mkₐ ℚ I)
  have hker (F : Lambda) : ev F = 0 ↔ ξ ∣ F := by
    change algebraMap S L (Ideal.Quotient.mk I F) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective S L),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hq : 0 < η.period.toNat := by have hp := hη.1.period_pos; omega
  have hunit (F : Lambda) (hFl : IsBelow η.period.toNat F) (hF₀ : F ≠ 0) : ev F ≠ 0 := by
    intro he
    have hh := (polynomialSpan_le_of_dvd hF₀ ((hker F).mp he)).trans_lt (span_lt_of_low hq hFl)
    rw [schur_span hWc] at hh
    exact (not_lt_of_ge hl) hh
  have hzero : ev ξ = 0 := (hker ξ).mpr dvd_rfl
  have hf : ev (cellSchur ω.E) ≠ 0 := fun he =>
    not_dvd_of_distinct_spans hWc hω.1.1 hspan ((hker _).mp he)
  let R := rowCells 0 ((b + 1 : ℕ) : ℤ)
  have hR : IsConnectedSkew R := isConnectedSkew_rowCells (by dsimp [R]; positivity)
  have hS := hω.isConnectedSkew_compose hR
  have hSpan : span (η.compose W) < span (ω.compose R) := by
    have h := MarkedInner.span_compose hR hω
    have hr : span R = b + 1 := span_rowCells'
    rw [hr] at h
    have hE := hω.1.span_eq
    have hp := hω.period_pos
    have hb : (0 : ℤ) < b := by exact_mod_cast (show 0 < b by omega)
    have hs : (span ω.E : ℤ) < span (ω.compose R) := by
      push_cast at h
      nlinarith [mul_pos hb hp]
    exact hspan.trans (by exact_mod_cast hs)
  have hUpper : ev (cellSchur (ω.compose R)) ≠ 0 := fun he =>
    not_dvd_of_distinct_spans hWc hS hSpan ((hker _).mp he)
  have hRow : ev (compositionMap ω (X b.succPNat)) ≠ 0 := by
    have he := compositionMap_hPos ω (n := b + 1) (Nat.le_add_left 1 b)
    have hX : hPos (b + 1) = X b.succPNat := hPos_pnat b.succPNat
    rw [hX, Nat.add_sub_cancel] at he
    rw [he, map_mul, map_pow]
    have hA := (toCornerMark_isLegal hω).normal_mark_spans.1
    rw [← normalizerRow_eq hω, toCornerMark_width] at hA
    have hA' : polynomialSpan (normalizerRow ω) < η.period.toNat := by omega
    exact mul_ne_zero (pow_ne_zero _ (hunit _ (isBelow_of_polynomialSpan_lt hA')
      (normalizers_ne_zero hω.readoutLegal).1)) hUpper
  exact exclude_at_residue hω hη.1 hV hW hIn hchild ev hunit hzero hf hv hvb hN hRow hP hEq

set_option maxHeartbeats 2000000 in
/-- `lem:empty-nonribbon`, in the horizontal empty gauge. The inherited
component is connected with nonempty southeast interior. Its Schur image
equals the source inner's Schur function; no equality of cell sets is needed.
For the actual source row probe, every cleared normalized fraction witness
with nonzero denominator leads to a contradiction. -/
theorem empty_nonribbon {n b d v : ℕ} (U : CornerGluing.Profile n)
    {ω : MarkedInner} (hω : ω.IsLegal) {V : Diagram} (hV : IsConnectedSkew V)
    (hI : (CornerGluing.diagramInterior V).Nonempty)
    (hv : 0 < v) (hvb : v < b) (hd : 0 < d)
    (hq : span U.cells = b * d) (hw : ω.width = v * d)
    (hIn : cellSchur ((emptyMarkH U.cells).compose V) = cellSchur ω.E)
    (F G : Lambda) (hG : G ≠ 0)
    (hCross :
      let ω' := toCornerMark ω
      let hω' := toCornerMark_isLegal hω
      let Q := ω'.compose (CornerGluing.horizontalRow (b + 1))
      let hQ := hω'.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
      let β := (CornerGluing.emptyMarkH U.cells).rowSchur
        (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
        algebraMap Lambda (FractionRing Lambda)
          (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) *
          normalizedRowEval β K F) :
    False := by
  classical
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let β := (CornerGluing.emptyMarkH U.cells).rowSchur
    (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
  let Φ : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval β
  let K := corner η.E
  let Ψ := normalizedRowEval β K
  let R := rowCells 0 ((b + 1 : ℕ) : ℤ)
  let Q := ω.compose R
  let S := cellSchur Q
  let T := Θ ω hω
  let B := normalizerColumn ω
  let m := span V
  let i := (CornerGluing.diagramInterior V).card
  let j := (b + 1) * m - v
  let w := j + (b + 1) * i
  let P₀ := (corner V) ^ (b + 1)
  let c := U.cells.card
  let e := (CornerGluing.diagramInterior U.cells).card
  have hq' : η.period.toNat = span U.cells := by
    have hh := hη.span_eq
    exact_mod_cast ((Int.toNat_of_nonneg hη.1.period_pos.le).trans hh.symm)
  have hw' : ω.width < η.period.toNat := by
    rw [hq', hw, hq]; exact Nat.mul_lt_mul_of_pos_right hvb hd
  have hw₀ : 0 < ω.width := by rw [hw]; exact Nat.mul_pos hv hd
  have hW : ω.W.Nonempty := (card_pos.mp hw₀).of_image
  have hK : K ≠ 0 := corner_ne_zero hη.1.1.1.1
  have hT : T ≠ 0 := (toCornerMark_isLegal hω).normal_factors_ne_zero.2.2.2
  have hB : B ≠ 0 := (normalizers_ne_zero hω.readoutLegal).2.1
  have hΦ : compositionMap η = Φ := EmptyParentCross.map_empty_eq_rows U
  have hR : IsConnectedSkew R := isConnectedSkew_rowCells (by dsimp [R]; positivity)
  have hQ := hω.isConnectedSkew_compose hR
  have hS : S ≠ 0 := (irreducible_cellSchur_connected hQ).ne_zero
  have hm : 0 < m := card_pos.mpr (hV.2.1.image _)
  have hj : j + v = (b + 1) * m := by
    have h := Nat.le_mul_of_pos_right (b + 1) hm
    dsimp [j]
    omega
  have hwGrade : w + v = (b + 1) * V.card := by
    have he := CornerGluing.card_eq_span_add_interior hV.1
    change V.card = m + i at he
    rw [he, Nat.mul_add]
    dsimp only [w]
    omega
  have hQspan : span Q = span U.cells * j := by
    have hh := MarkedInner.span_compose hR hω
    have hr : span R = b + 1 := span_rowCells'
    rw [hr] at hh
    have he := hω.1.span_eq
    rw [← span_eq_of_cellSchur_eq (hη.1.isConnectedSkew_compose hV) hω.1.1 hIn,
      composition_span_empty hη hV, hq'] at he
    have hwidth : (ω.width : ℤ) = (v : ℤ) * d := by exact_mod_cast hw
    have hqZ : (span U.cells : ℤ) = (b : ℤ) * d := by exact_mod_cast hq
    have hjZ : (j : ℤ) + v = ((b : ℤ) + 1) * m := by exact_mod_cast hj
    apply Nat.cast_injective (R := ℤ)
    change (span (ω.compose R) : ℤ) = _
    rw [hh]
    push_cast at he ⊢
    have ht : (span U.cells : ℤ) * v = (b : ℤ) * ω.width := by rw [hqZ, hwidth]; ring
    linear_combination -((b : ℤ) + 1) * he - (span U.cells : ℤ) * hjZ + ht
  have hκV := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hη.1.isConnectedSkew_compose hV) hω.1.1 hIn
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hκV
  change corner (η.compose V) = corner ω.E at hκV
  obtain ⟨ε, hε, hCorner⟩ := EmptyParentCross.composition_corner hη.1 hV
  have hZ := (toCornerMark_isLegal hω).interiorSchur_single_normalization
  rw [cornerCellSchur_eq, ← normalizerDiagonal_eq hω] at hZ
  change corner ω.E = T * normalizerDiagonal ω at hZ
  obtain ⟨hEtaA, hEtaB, hEtaK⟩ := empty_normalizers hη
  change fullNormalizer η V * corner (η.compose V) =
    C ε * (K * (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^
      (m - 1) * compositionMap η (corner V)) at hCorner
  have hPow : K * K ^ (m - 1) = K ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hκV, hZ, empty_fullNormalizer hη hV.1, hEtaA, hEtaB, hEtaK, one_mul, one_mul, hPow, hΦ] at hCorner
  let A := T ^ b * K ^ ((b + 1) * i)
  let D := C (ε ^ (b + 1)) * K ^ v * B ^ b
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hK)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hε))
    (pow_ne_zero _ hK)) (pow_ne_zero _ hB)
  have hSq : corner Q = T * normalizerDiagonal ω ^ (b + 1) * B ^ b := by
    let ω' := toCornerMark ω
    let hω' := toCornerMark_isLegal hω
    have hh := SkewPeriodComparison.finite_caps_row hω' (j := b + 1) (Nat.le_add_left 1 b)
    rw [cornerCellSchur_eq, toCornerMark_compose, ← SkewPeriodComparison.rowCells_eq_horizontalRow,
      ← normalizerDiagonal_eq hω, ← normalizerColumn_eq hω, Nat.add_sub_cancel] at hh
    exact hh
  have hCornerExact : corner Q * A = K ^ j * D * Φ P₀ := by
    calc
      _ = (K ^ i * (T * normalizerDiagonal ω)) ^ (b + 1) * B ^ b := by
        rw [hSq]
        dsimp [A]
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm i, pow_succ T]
        ring
      _ = _ := by
        rw [hCorner]
        dsimp only [D, P₀]
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm m, ← hj, pow_add, map_pow, map_pow]
        ring
  have hKc : K = CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells)
      U.isSkew_cells.interior := skewCellSchur_eq_corner U.isSkew_cells.interior
  have hAspan : polynomialSpan A < η.period.toNat :=
    (polynomialSpan_mul_le _ _).trans_lt (max_lt
      ((polynomialSpan_pow_le _ _).trans_lt (source_cap_spans hω hη.1 hw').1)
      ((polynomialSpan_pow_le _ _).trans_lt (K_low hη)))
  have hDspan : polynomialSpan D < η.period.toNat :=
    (polynomialSpan_mul_le _ _).trans_lt (max_lt
      ((polynomialSpan_mul_le _ _).trans_lt (max_lt
        (by rw [SkewCornerDescent.Matrix.polynomialSpan_C]; have hp := hη.1.period_pos; omega)
        ((polynomialSpan_pow_le _ _).trans_lt (K_low hη))))
      ((polynomialSpan_pow_le _ _).trans_lt (source_cap_spans hω hη.1 hw').2))
  let a := b * ((toCornerMark ω).lowerCap.card + (toCornerMark ω).upperCap.card) + ((b + 1) * i) * e
  let dB := (SkewGluing.Plan.hatMarkFin ω).card
  let dD := v * e + b * dB
  have hKw : K.IsWeightedHomogeneous degWeight e := corner_weight U.isSkew_cells
  have hAw : A.IsWeightedHomogeneous degWeight a := ((theta_weight hω hW).pow b).mul (hKw.pow _)
  have hBw : B.IsWeightedHomogeneous degWeight dB := isWeightedHomogeneous_cellSchur hω.isSkew_hatMarkFin
  have hDw : D.IsWeightedHomogeneous degWeight dD := by
    have he := ((hKw.pow v).C_mul (ε ^ (b + 1))).mul (hBw.pow b)
    exact he
  have hP₀w : P₀.IsWeightedHomogeneous degWeight ((b + 1) * i) := (corner_weight hV.1).pow _
  have hc : 0 < c := card_pos.mpr U.isConnectedSkew_cells.2.1
  have hβ := EmptyParentBands.empty_row_weight U
  have hcornerArea : (CornerGluing.diagramInterior Q).card + a =
      j * e + dD + c * ((b + 1) * i) := by
    have hh := ((hKw.pow j).mul hDw).mul (image_weight β hc hβ hP₀w)
    change (K ^ j * D * Φ P₀).IsWeightedHomogeneous degWeight _ at hh
    rw [← hCornerExact] at hh
    exact IsWeightedHomogeneous.inj_right (mul_ne_zero (corner_ne_zero hQ.1) hA)
      ((corner_weight hQ.1).mul hAw) hh
  have hSarea : Q.card + a = c * w + dD := by
    have hQc := CornerGluing.card_eq_span_add_interior hQ.1
    change Q.card = span Q + (CornerGluing.diagramInterior Q).card at hQc
    have hUc := CornerGluing.card_eq_span_add_interior U.isSkew_cells
    change c = span U.cells + e at hUc
    rw [hQc, hQspan]
    calc
      _ = span U.cells * j + ((CornerGluing.diagramInterior Q).card + a) := by omega
      _ = _ := by rw [hcornerArea]; dsimp only [w]; rw [Nat.mul_add]; rw [hUc]; ring
  have hCross' : Ψ G * intoFrac S = intoFrac (corner Q) * Ψ F := by
    let Q' := (toCornerMark ω).compose (CornerGluing.horizontalRow (b + 1))
    have hQ' := (toCornerMark_isLegal hω).isConnectedSkew_compose_horizontalRow_all
      (Nat.le_add_left 1 b)
    have hRow : Q' = Q := by
      unfold Q'
      rw [toCornerMark_compose, ← SkewPeriodComparison.rowCells_eq_horizontalRow]
    have hs : CornerGluing.cellSchur Q' hQ'.1 = S :=
      (skewCellSchur_eq_corner hQ'.1).symm.trans (congrArg cellSchur hRow)
    have hk : CornerGluing.cellSchur (CornerGluing.diagramInterior Q') hQ'.1.interior = corner Q :=
      (skewCellSchur_eq_corner hQ'.1.interior).symm.trans (congrArg corner hRow)
    change normalizedRowEval β _ G * intoFrac (CornerGluing.cellSchur Q' hQ'.1) =
      intoFrac (CornerGluing.cellSchur (CornerGluing.diagramInterior Q') hQ'.1.interior) *
        normalizedRowEval β _ F at hCross
    rwa [hs, hk, ← hKc] at hCross
  have hCross'' : Ψ G * intoFrac (S * A) =
      intoFrac (K ^ w * D) * Ψ (F * P₀) := by
    have hh : intoFrac (Φ P₀) = intoFrac K ^ ((b + 1) * i) * Ψ P₀ :=
      normalized_weight β K P₀ hK hP₀w
    calc
      _ = (Ψ G * intoFrac S) * intoFrac A := by rw [map_mul]; ring
      _ = intoFrac (corner Q * A) * Ψ F := by
        rw [hCross']
        simp only [map_mul]
        ring
      _ = _ := by
        rw [hCornerExact]
        simp only [map_mul, map_pow, hh, show w = j + (b + 1) * i from rfl, pow_add]
        ring
  have hSa := (isWeightedHomogeneous_cellSchur hQ.1).mul hAw
  have hGrade : e < c := by
    have hc' := CornerGluing.card_eq_span_add_interior U.isSkew_cells
    have hpos : 0 < span U.cells := card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
    dsimp [e, c]
    change U.cells.card = span U.cells + _ at hc'
    omega
  have hRaw := EmptyParentBands.raw_fraction_of_multiplier_cross β K S A D (F * P₀) G
    hGrade hK hG hβ hKw (isWeightedHomogeneous_cellSchur hQ.1) hAw hDw hSarea hCross''
  obtain ⟨P, hPw, hP⟩ := raw_preimage U S A D hS hA hD
    (by simpa only [hq'] using hDspan)
    (by rwa [hSarea] at hSa) hDw hRaw
  let Z := normalizerRow ω
  have hZ : Z ≠ 0 := (normalizers_ne_zero hω.readoutLegal).1
  have hZspan : polynomialSpan Z < η.period.toNat := by
    have hh := (toCornerMark_isLegal hω).normal_mark_spans.1
    rw [← normalizerRow_eq hω, toCornerMark_width] at hh
    change (polynomialSpan Z : ℤ) ≤ ω.width at hh
    exact lt_of_le_of_lt (by exact_mod_cast hh) hw'
  have hRow : compositionMap ω (X b.succPNat) = Z ^ b * S := by
    have he := compositionMap_hPos ω (n := b + 1) (Nat.le_add_left 1 b)
    have hX : hPos (b + 1) = X b.succPNat := hPos_pnat b.succPNat
    rw [hX, Nat.add_sub_cancel] at he
    exact he
  have he : LowRatio η.period.toNat (compositionMap η P) (compositionMap ω (X b.succPNat)) := by
    refine ⟨D * Z ^ b, A, (isBelow_of_polynomialSpan_lt hDspan).mul
      ((isBelow_of_polynomialSpan_lt hZspan).pow b), isBelow_of_polynomialSpan_lt hAspan,
      mul_ne_zero hD (pow_ne_zero _ hZ), hA, ?_⟩
    rw [hRow]
    change compositionMap η P * D = S * A at hP
    linear_combination Z ^ b * hP
  exact exclude_raw_row hω hη hV hI hIn hw' hv hvb hwGrade hPw he

end SkewPeriodComparison.EmptyParentNonribbon
