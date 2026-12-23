-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryWideResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryWideResidue.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryWideResidue.lean (dependency closure of the cell admission)
import SkewPeriodComparison.Arithmetic
import SkewPeriodComparison.ProbeResidueReduction
import SkewPeriodComparison.ProbeHighRayRealization

/-!
# Wide ordinary residue

The source-mark exclusion and high-factor comparison in the `w ≥ q` branch of
`prop:oo-residue-reduction`, before any change of ordinary gauge.
-/

noncomputable section

namespace SkewPeriodComparison.OrdinaryWideResidue

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization
open SkewCornerDescent.Matrix

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)
private abbrev cap (ω : MarkedInner) (hω : ω.IsLegal) :=
  (toCornerMark ω).normalTheta (toCornerMark_isLegal hω)

/-- The wide source mark cannot be a fine child: its span is in the wrong residue class.
This uses no uniformity hypothesis on the candidate interior. -/
theorem wide_source_row_count {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : IsConnectedSkew V) (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hwide : η.period.toNat ≤ ω.width) (hnd : ¬ η.period ∣ ω.period) :
    (D.image Prod.fst).card = (CornerGluing.diagramInterior D).card + 1 := by
  let W := toCornerMark ω
  let U := toCornerMark η
  let hW := toCornerMark_isLegal hω
  let hU := toCornerMark_isLegal hη
  let A := W.normalA hW
  have hp := hω.period_pos
  have hq := hη.period_pos
  have hw : 0 < W.width := by change 0 < ω.width; omega
  obtain ⟨hA, hAs⟩ := hW.normalA_irreducible_span hw
  have hthreshold : U.period ≤ (polynomialSpan A : ℤ) := by
    change η.period ≤ _
    rw [hAs, toCornerMark_width, ← Int.toNat_of_nonneg hq.le]
    exact_mod_cast hwide
  have hL : ω.period + ω.width = (span V : ℤ) * η.period + η.width := by
    have he := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner
    have h := CornerGluing.MarkedInner.span_compose hV hU
    rw [toCornerMark_compose, toCornerMark_period, toCornerMark_width] at h
    change (span (η.compose V) : ℤ) = (span V : ℤ) * η.period + η.width at h
    rw [he, hω.1.span_eq] at h
    exact h
  have hmod : ¬ η.period ∣ (ω.width : ℤ) - η.width := wide_mark_not_dvd hL hnd
  have hcorner := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hω.isConnectedSkew_compose hD) (hη.isConnectedSkew_compose hC) hPar
  have hnot : ¬ A ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior (U.compose C))
      (hU.connected_compose hC).1.interior := by
    intro hd
    obtain ⟨Z, hZ⟩ := hU.highSpan_factor_is_child hC hC₂ hA hthreshold hd
    have hZc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) Z.2
    have hn := hU.irreducible_child hC Z.2
    have hs := CornerGluing.MarkedInner.polynomialSpan_eq_of_associated hn.ne_zero hZ
    rw [hAs, CornerGluing.polynomialSpan_cellSchur (hU.connected_compose hZc)] at hs
    have h := CornerGluing.MarkedInner.span_compose hZc hU
    rw [← hs] at h
    change (ω.width : ℤ) = (CornerGluing.span Z.val : ℤ) * η.period + η.width at h
    exact hmod ⟨CornerGluing.span Z.val, by rw [h]; ring⟩
  have hnot' : ¬ A ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior (W.compose D))
      (hW.connected_compose hD).1.interior := by
    intro hd
    apply hnot
    simpa only [W, U, toCornerMark_compose, hcorner] using hd
  let e := (D.image Prod.fst).card - 1 - ((CornerGluing.diagramInterior D).image Prod.fst).card
  have he : e = 0 := by
    by_contra hn
    apply hnot'
    rw [hW.corner_transport hD hD₂, CornerGluing.MarkedInner.transportScalar]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self A hn) _) _) _) _
  have hle := (CornerGluing.MarkedInner.IsLegal.corner_transport_exponents hD hD₂).1
  have hr := (discrete_interior_counts hD hdis).1
  omega

/-- The two exact source factors after the row count has been forced: the mark disappears
from the parent corner but not from the signed composition normalizer. -/
theorem wide_source_factors {ω : MarkedInner} (hω : ω.IsLegal)
    {D : Diagram} (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card)
    (hdis : CornerGluing.HasDiscreteInterior D) {b K t : ℕ}
    (ht : (CornerGluing.diagramInterior D).card = t)
    (hrows : (D.image Prod.fst).card = t + 1) (hspan : span D = 1 + b * K) :
    corner (ω.compose D) =
      cap ω hω * normalizerColumn ω ^ (b * K - 2 * t) *
        normalizerDiagonal ω ^ (1 + b * K - t) * cellSchur ω.E ^ t ∧
    fullNormalizer ω D = (-1) ^ signExponent ω D * normalizerRow ω ^ (b * K) *
      normalizerColumn ω ^ (2 * t) * normalizerDiagonal ω ^ t := by
  let h := toCornerMark_isLegal hω
  have hcols := span_add_one_eq_numRows_add_numCols hD
  rw [hspan, numCols_eq_image_snd] at hcols
  change ((1 + b * K : ℕ) : ℤ) + 1 =
    ((D.image Prod.fst).card : ℤ) + ((D.image Prod.snd).card : ℤ) at hcols
  have hcard := CornerGluing.card_eq_span_add_interior hD.1
  change D.card = span D + (CornerGluing.diagramInterior D).card at hcard
  rw [hspan, ht] at hcard
  obtain ⟨hirow, hicol, hispan⟩ := discrete_interior_counts hD hdis
  rw [ht] at hirow hicol hispan
  have hrow : (D.image Prod.fst).card - 1 -
      ((CornerGluing.diagramInterior D).image Prod.fst).card = 0 := by omega
  have hcol : (D.image Prod.snd).card - 1 -
      ((CornerGluing.diagramInterior D).image Prod.snd).card = b * K - 2 * t := by omega
  constructor
  · have hc := h.corner_transport hD hD₂
    rw [cornerCellSchur_eq, toCornerMark_compose] at hc
    have hchildren := h.discrete_child_product hD hdis
    rw [cornerCellSchur_eq, ht] at hchildren
    change cellSchur (CornerGluing.diagramInterior (ω.compose D)) = _
    rw [hc, hchildren, CornerGluing.MarkedInner.transportScalar, hrow, hcol,
      ← normalizerColumn_eq hω, ← normalizerDiagonal_eq hω]
    change cap ω hω * (toCornerMark ω).normalA h ^ 0 * normalizerColumn ω ^ _ *
      normalizerDiagonal ω ^ (span D - CornerGluing.span (CornerGluing.diagramInterior D)) *
      cellSchur ω.E ^ t = _
    rw [pow_zero, mul_one, hspan, hispan]
  · have heA : D.card - numRows D = b * K := by
      change D.card - (D.image Prod.fst).card = _
      omega
    have heB : D.card - numCols D = 2 * t := by rw [numCols_eq_image_snd]; omega
    have heZ : D.card - span D = t := by omega
    rw [fullNormalizer, normalizationFactor, heA, heB, heZ]
    ring

private abbrev interiorComponents (D : Diagram) :=
  CornerGluing.edgeComponents (CornerGluing.diagramInterior D)

private abbrev lowRatio := ProbeResidueReduction.LowRatio

private theorem components_product {X : Diagram} (hX : IsSkew X) :
    cellSchur X = ∏ A ∈ CornerGluing.edgeComponents X, cellSchur A := by
  rw [SkewGluing.cellSchur_eq_prod hX]
  refine prod_congr rfl fun A hA => ?_
  exact (SkewGluing.cellSchur_of_isConnectedSkew
    (CornerGluing.isConnectedSkew_component hX hA)).symm

private theorem polynomialSpan_connected {A : Diagram} (hA : IsConnectedSkew A) :
    polynomialSpan (cellSchur A) = span A := by
  rw [cellSchur_eq_corner hA]
  exact CornerGluing.polynomialSpan_cellSchur hA

/-- Split a source skew factor into its low components and the images of its actual high
ancestors. Each high component is chosen separately, so repetitions are retained. -/
private theorem actual_factor_ancestors {η : MarkedInner} (hη : η.IsLegal)
    {C X : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hX : IsSkew X)
    (hhigh : ∀ A ∈ CornerGluing.edgeComponents X, η.period.toNat ≤ span A →
      cellSchur A ∣ corner (η.compose C)) :
    ∃ ancestor : Diagram → Diagram,
      (∀ A ∈ CornerGluing.edgeComponents X, η.period.toNat ≤ span A →
        ancestor A ∈ interiorComponents C ∧
          cellSchur (η.compose (ancestor A)) = cellSchur A) ∧
      lowRatio η.period.toNat (cellSchur X)
        (compositionMap η (∏ A ∈ (CornerGluing.edgeComponents X).filter
          (fun A => η.period.toNat ≤ span A), cellSchur (ancestor A))) := by
  classical
  let U := toCornerMark η
  let hU := toCornerMark_isLegal hη
  let I := CornerGluing.edgeComponents X
  let H := I.filter (fun A => η.period.toNat ≤ span A)
  let L := I.filter (fun A => ¬ η.period.toNat ≤ span A)
  have choose_child (A : Diagram) (hA : A ∈ H) :
      ∃ B ∈ interiorComponents C, cellSchur (η.compose B) = cellSchur A := by
    obtain ⟨hAI, hAq⟩ := mem_filter.mp hA
    have hAc := CornerGluing.isConnectedSkew_component hX hAI
    have hAs : U.period ≤ (polynomialSpan (cellSchur A) : ℤ) := by
      change η.period ≤ _
      rw [polynomialSpan_connected hAc, ← Int.toNat_of_nonneg hη.period_pos.le]
      exact_mod_cast hAq
    have hd : cellSchur A ∣ CornerGluing.cellSchur
        (CornerGluing.diagramInterior (U.compose C)) (hU.connected_compose hC).1.interior := by
      rw [cornerCellSchur_eq, toCornerMark_compose]
      exact hhigh A hAI hAq
    obtain ⟨B, hB⟩ := hU.highSpan_factor_is_child hC hC₂
      (irreducible_cellSchur_connected hAc) hAs hd
    have hBc := hU.connected_compose
      (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) B.2)
    have he : CornerGluing.cellSchur A hAc.1 =
        CornerGluing.cellSchur (U.compose B.val) hBc.1 :=
      CornerGluing.cellSchur_eq_of_associated hAc.1 hBc.1 (by
        rw [cornerCellSchur_eq]
        exact hB)
    rw [cornerCellSchur_eq, cornerCellSchur_eq, toCornerMark_compose] at he
    exact ⟨B.val, B.property, he.symm⟩
  let F (A : Diagram) : Diagram := if hA : A ∈ H then (choose_child A hA).choose else ∅
  have hF (A : Diagram) (hA : A ∈ H) :
      F A ∈ interiorComponents C ∧ cellSchur (η.compose (F A)) = cellSchur A := by
    simpa only [F, dite_eq_left hA] using (choose_child A hA).choose_spec
  refine ⟨F, fun A hA hq => hF A (mem_filter.mpr ⟨hA, hq⟩), ?_⟩
  let N := ∏ A ∈ H, fullNormalizer η (F A)
  let P := ∏ A ∈ L, cellSchur A
  refine ⟨N, P, Subalgebra.prod_mem _ (fun A _ => fullNormalizer_mem_supported hη (F A)),
    Subalgebra.prod_mem _ (fun A hA => ?_), ?_, ?_, ?_⟩
  · obtain ⟨hAI, hAq⟩ := mem_filter.mp hA
    have hc := CornerGluing.isConnectedSkew_component hX hAI
    apply isBelow_of_polynomialSpan_lt
    rw [polynomialSpan_connected hc]
    exact lt_of_not_ge hAq
  · exact prod_ne_zero_iff.mpr fun A _ => SkewRibbonPeriod.fullNormalizer_ne_zero hη (F A)
  · refine prod_ne_zero_iff.mpr fun A hA => ?_
    exact (irreducible_cellSchur_connected (CornerGluing.isConnectedSkew_component hX
      (mem_filter.mp hA).1)).ne_zero
  · have he : compositionMap η (∏ A ∈ H, cellSchur (F A)) =
        N * ∏ A ∈ H, cellSchur A := by
      dsimp only [N]
      rw [map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun A hA => ?_
      rw [compositionMap_cellSchur hη (CornerGluing.isConnectedSkew_component
        (CornerGluing.IsSkew.interior hC.1) (hF A hA).1), (hF A hA).2]
    change N * cellSchur X = P * compositionMap η (∏ A ∈ H, cellSchur (F A))
    rw [he, components_product hX,
      ← prod_filter_mul_prod_filter_not I (fun A => η.period.toNat ≤ span A) cellSchur]
    change N * ((∏ A ∈ H, cellSchur A) * P) = P * (N * ∏ A ∈ H, cellSchur A)
    ring

private theorem low_mul {q : ℕ} {X Y X' Y' : Lambda}
    (h : lowRatio q X Y) (h' : lowRatio q X' Y') : lowRatio q (X * X') (Y * Y') := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  obtain ⟨A', B', hA', hB', hA'0, hB'0, he'⟩ := h'
  refine ⟨A * A', B * B', hA.mul hA', hB.mul hB', mul_ne_zero hA0 hA'0,
    mul_ne_zero hB0 hB'0, ?_⟩
  calc
    _ = (A * X) * (A' * X') := by ring
    _ = (B * Y) * (B' * Y') := by rw [he, he']
    _ = _ := by ring

private theorem low_pow {q : ℕ} {X Y : Lambda} (h : lowRatio q X Y) (n : ℕ) :
    lowRatio q (X ^ n) (Y ^ n) := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  exact ⟨A ^ n, B ^ n, hA.pow n, hB.pow n, pow_ne_zero n hA0, pow_ne_zero n hB0,
    by rw [← mul_pow, ← mul_pow, he]⟩

private theorem low_trans {q : ℕ} {X Y Z : Lambda}
    (h : lowRatio q X Y) (h' : lowRatio q Y Z) : lowRatio q X Z := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  obtain ⟨A', B', hA', hB', hA'0, hB'0, he'⟩ := h'
  refine ⟨A' * A, B * B', hA'.mul hA, hB.mul hB', mul_ne_zero hA'0 hA0,
    mul_ne_zero hB0 hB'0, ?_⟩
  calc
    _ = A' * (A * X) := by ring
    _ = B * (A' * Y) := by rw [he]; ring
    _ = _ := by rw [he']; ring

private theorem low_symm {q : ℕ} {X Y : Lambda} (h : lowRatio q X Y) : lowRatio q Y X := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  exact ⟨B, A, hB, hA, hB0, hA0, he.symm⟩

private theorem corner_transport_ratio {η : MarkedInner} (hη : η.IsLegal)
    {X : Diagram} (hX : IsConnectedSkew X) (hX₂ : 2 ≤ X.card) :
    lowRatio η.period.toNat (corner (η.compose X)) (compositionMap η (corner X)) := by
  classical
  let h := toCornerMark_isLegal hη
  let M := ∏ Z ∈ interiorComponents X, fullNormalizer η Z
  let L := (toCornerMark η).transportScalar h X
  have hMl : IsBelow η.period.toNat M :=
    Subalgebra.prod_mem _ fun Z _ => fullNormalizer_mem_supported hη Z
  have hM0 : M ≠ 0 := prod_ne_zero_iff.mpr fun Z _ =>
    SkewRibbonPeriod.fullNormalizer_ne_zero hη Z
  have hLl : IsBelow η.period.toNat L := by
    apply isBelow_of_polynomialSpan_lt
    have hp := h.transportScalar_span_lt X
    rw [toCornerMark_period, ← Int.toNat_of_nonneg hη.period_pos.le] at hp
    exact_mod_cast hp
  have he := h.corner_transport hX hX₂
  rw [cornerCellSchur_eq, toCornerMark_compose, childProduct_eq h hX.1] at he
  have hg : compositionMap η (corner X) =
      M * ∏ Z ∈ interiorComponents X, cellSchur (η.compose Z) := by
    change compositionMap η (cellSchur (CornerGluing.diagramInterior X)) = _
    dsimp only [M]
    rw [components_product (CornerGluing.IsSkew.interior hX.1), map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun Z hZ => ?_
    exact compositionMap_cellSchur hη (CornerGluing.isConnectedSkew_component
      (CornerGluing.IsSkew.interior hX.1) hZ)
  exact ⟨M, L, hMl, hLl, hM0, h.transportScalar_ne_zero X, by
    change M * cellSchur (CornerGluing.diagramInterior (η.compose X)) = _
    rw [he, hg]
    change M * (L * ∏ Z ∈ interiorComponents X, cellSchur (η.compose Z)) =
      L * (M * ∏ Z ∈ interiorComponents X, cellSchur (η.compose Z))
    exact mul_left_comm _ _ _⟩

private theorem low_ratio_outer_scalar {η : MarkedInner} (hη : η.IsLegal) {P Q : Lambda}
    (h : lowRatio η.period.toNat (compositionMap η P) (compositionMap η Q)) :
    ∃ c : ℚ, c ≠ 0 ∧ P = c • Q := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  obtain ⟨u, v, -, -, -, -, -, hΦ⟩ := compositionMap_primitive_form hη
  obtain ⟨hu, hv⟩ := freshPivotCoefficient hη
  have hX (i : ℕ+) : compositionMap η (X i) =
      u i * X (pv (periodPNat η hη) η.width i) + v i := by
    rw [hΦ, aeval_X]
  simp_rw [hX] at hu hv
  rw [hΦ P, hΦ Q] at he
  have hb : B ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη} := hB
  have ha : A ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη} := hA
  obtain ⟨c, hc, hZ⟩ := scalar_of_normalizersK hu hv hb ha hB0 hA0 he
  exact ⟨c, hc, by rw [MvPolynomial.smul_eq_C_mul]; exact hZ⟩

private def normalized (P : Lambda) : Prop :=
  IntegralPolynomial P ∧ ∃ i, coefficientOneMinimum P i

private theorem normalized_schur {D : Diagram} (hD : IsSkew D) :
    normalized (cellSchur D) :=
  ⟨integral_polynomial_cell_schur hD, _, coefficient_one_minimum_cell_schur hD⟩

private theorem normalized_mul {P Q : Lambda} (hP : normalized P) (hQ : normalized Q) :
    normalized (P * Q) := by
  obtain ⟨hiP, p, hp⟩ := hP
  obtain ⟨hiQ, q, hq⟩ := hQ
  exact ⟨integral_polynomial_mul hiP hiQ, _, coefficient_one_minimum_mul hp hq⟩

private theorem normalized_one : normalized (1 : Lambda) :=
  ⟨integral_polynomial_one, _, coefficient_one_minimum_one⟩

private theorem normalized_pow {P : Lambda} (hP : normalized P) (n : ℕ) :
    normalized (P ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using normalized_one
  | succ n ih => rw [pow_succ]; exact normalized_mul ih hP

private theorem normalized_ancestor_prod {η : MarkedInner} {C X : Diagram}
    (hC : IsConnectedSkew C) (F : Diagram → Diagram)
    (hF : ∀ A ∈ CornerGluing.edgeComponents X, η.period.toNat ≤ span A →
      F A ∈ interiorComponents C ∧ cellSchur (η.compose (F A)) = cellSchur A) :
    normalized (∏ A ∈ (CornerGluing.edgeComponents X).filter
      (fun A => η.period.toNat ≤ span A), cellSchur (F A)) := by
  classical
  let H := (CornerGluing.edgeComponents X).filter (fun A => η.period.toNat ≤ span A)
  have hs (A : Diagram) (hA : A ∈ H) : IsSkew (F A) := by
    obtain ⟨hi, hq⟩ := mem_filter.mp hA
    exact (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1)
      (hF A hi hq).1).1
  exact ⟨integral_polynomial_prod _ _ (fun A hA => integral_polynomial_cell_schur (hs A hA)), _,
    coefficient_one_minimum_prod H _ _ (fun A hA => coefficient_one_minimum_cell_schur (hs A hA))⟩

private theorem outer_eq_of_low_ratio {η : MarkedInner} (hη : η.IsLegal) {D Q : Lambda}
    (hD : normalized D) (hQ : normalized Q)
    (he : lowRatio η.period.toNat (compositionMap η D) (compositionMap η Q)) : D = Q := by
  obtain ⟨c, hc, hEq⟩ := low_ratio_outer_scalar hη he
  obtain ⟨hiD, _, hD⟩ := hD
  obtain ⟨hiQ, _, hQ⟩ := hQ
  have hD' := primitive_smul_of_coefficient_one hiD hD.1 hD.2 1 one_ne_zero
  rw [one_smul] at hD'
  exact hD'.symm.trans ((congrArg primitive hEq).trans
    (primitive_smul_of_coefficient_one hiQ hQ.1 hQ.2 c hc))

private theorem q_child_ratio {η : MarkedInner} (hη : η.IsLegal) {V : Diagram}
    (hV : IsConnectedSkew V) {f : Lambda} (hf : cellSchur (η.compose V) = f) :
    lowRatio η.period.toNat f (compositionMap η (cellSchur V)) := by
  refine ⟨fullNormalizer η V, 1, fullNormalizer_mem_supported hη V, ?_,
    SkewRibbonPeriod.fullNormalizer_ne_zero hη V, one_ne_zero, ?_⟩
  · exact Subalgebra.one_mem _
  · rw [compositionMap_cellSchur hη hV, hf, one_mul]

private theorem above_subset_component {X H : Diagram} (hX : IsConnectedSkew X) (hsub : X ⊆ H) :
    ∃ B ∈ CornerGluing.edgeComponents H, span X ≤ span B := by
  classical
  obtain ⟨x, hx⟩ := hX.2.1
  let B := H.filter (fun y => SkewGluing.DiagReach H x y)
  have hb : B ∈ SkewGluing.edgeComponents H :=
    SkewGluing.mem_edgeComponents.mpr ⟨x, hsub hx, rfl⟩
  have hXB : X ⊆ B := by
    intro y hy
    exact mem_filter.mpr ⟨hsub hy, SkewGluing.DiagReach.mono hsub (hX.2.2 x hx y hy)⟩
  have hs : span X ≤ span B := Finset.card_le_card (Finset.image_mono content hXB)
  exact ⟨B, hb, hs⟩

private theorem ancestor_product_homogeneous {η : MarkedInner} {C X : Diagram}
    (hC : IsConnectedSkew C) (F : Diagram → Diagram)
    (hF : ∀ A ∈ CornerGluing.edgeComponents X, η.period.toNat ≤ span A →
      F A ∈ interiorComponents C ∧ cellSchur (η.compose (F A)) = cellSchur A) :
    ∃ n : ℕ, (∏ A ∈ (CornerGluing.edgeComponents X).filter
      (fun A => η.period.toNat ≤ span A), cellSchur (F A)).IsWeightedHomogeneous degWeight n := by
  classical
  refine ⟨_, IsWeightedHomogeneous.prod _ _ (fun A => (F A).card) ?_⟩
  intro A hA
  obtain ⟨hi, hq⟩ := mem_filter.mp hA
  exact isWeightedHomogeneous_cellSchur (CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hC.1) (hF A hi hq).1).1

private theorem ancestor_nontrivial {η : MarkedInner} {X : Diagram} {F : Diagram → Diagram}
    (hn : (∏ A ∈ (CornerGluing.edgeComponents X).filter
      (fun A => η.period.toNat ≤ span A), cellSchur (F A)) ≠ 1) :
    ∃ A ∈ CornerGluing.edgeComponents X, η.period.toNat ≤ span A := by
  classical
  by_contra! hnone
  apply hn
  have he : (CornerGluing.edgeComponents X).filter
      (fun A => η.period.toNat ≤ span A) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun A hA => (hnone A (mem_filter.mp hA).1).not_ge (mem_filter.mp hA).2
  rw [he, prod_empty]

private theorem normalized_ne_zero {P : Lambda} (h : normalized P) : P ≠ 0 := by
  obtain ⟨_, i, hi⟩ := h
  intro h0
  have hc := hi.1
  simp [h0] at hc

/-- The two complete corner comparisons determine the three high-ancestor products.
In particular the hat product is extracted from the actual candidate outer, not from
the inherited component alone. -/
theorem wide_corner_ancestry {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : IsConnectedSkew V) (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hwide : η.period.toNat ≤ ω.width) (hnd : ¬ η.period ∣ ω.period) {b K t : ℕ}
    (ht : (CornerGluing.diagramInterior D).card = t) (hspan : span D = 1 + b * K)
    (hb : 2 ≤ b) (hK : t + 1 ≤ K) :
    ∃ (θ Δ ζ : Lambda) (dΘ dB dZ : ℕ),
      θ * ζ = corner V ∧
      corner C = cellSchur V ^ t * θ * Δ ^ (b * K - 2 * t) * ζ ^ (1 + b * K - t) ∧
      lowRatio η.period.toNat (normalizerColumn ω) (compositionMap η Δ) ∧
      lowRatio η.period.toNat (normalizerDiagonal ω) (compositionMap η ζ) ∧
      θ.IsWeightedHomogeneous degWeight dΘ ∧ Δ.IsWeightedHomogeneous degWeight dB ∧
      ζ.IsWeightedHomogeneous degWeight dZ ∧ θ ≠ 0 ∧ Δ ≠ 0 ∧ ζ ≠ 0 ∧
      ((θ ≠ 1 ∨ Δ ≠ 1 ∨ ζ ≠ 1) → ∃ A : Diagram, IsConnectedSkew A ∧
        η.period.toNat ≤ span (η.compose A) ∧ span (η.compose A) < span ω.E ∧
        cellSchur (η.compose A) ∣ normalizerColumn ω * normalizerDiagonal ω) := by
  classical
  let W := toCornerMark ω
  let hW := toCornerMark_isLegal hω
  have hWne : W.W.Nonempty := by
    by_contra hn
    have hq := hη.period_pos
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hw : W.width = 0 := by simp [CornerGluing.MarkedInner.width, he, CornerGluing.span,
      CornerGluing.contents]
    change ω.width = 0 at hw
    omega
  let Z := CornerGluing.diagramInterior W.middle
  let B := W.hatMarkWindow
  have hZ : IsSkew Z := (hW.middle_connected hWne).1.interior
  have hB : IsSkew B := hW.isSkew_hatMarkWindow hWne
  have hL : IsSkew W.lowerCap := hW.isSkew_lowerCap hWne
  have hU : IsSkew W.upperCap := hW.isSkew_upperCap hWne
  have hΘ : cap ω hω = cellSchur W.lowerCap * cellSchur W.upperCap := by
    change W.normalTheta hW = _
    rw [CornerGluing.MarkedInner.normalTheta, dite_eq_left hWne,
      CornerGluing.MarkedInner.capTheta, cornerCellSchur_eq, cornerCellSchur_eq]
  have hZZ : normalizerDiagonal ω = cellSchur Z := by
    rw [normalizerDiagonal_eq hω]
    change W.normalC hW = _
    rw [CornerGluing.MarkedInner.normalC, dite_eq_left hWne,
      CornerGluing.MarkedInner.middleCofactor, cornerCellSchur_eq]
  have hBB : normalizerColumn ω = cellSchur B := by
    rw [normalizerColumn_eq hω]
    change W.normalB hW = _
    rw [CornerGluing.MarkedInner.normalB, dite_eq_left hWne,
      CornerGluing.MarkedInner.hatMarkB, cornerCellSchur_eq]
  have hE : corner (η.compose V) = cap ω hω * normalizerDiagonal ω := by
    have he := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
      (hη.isConnectedSkew_compose hV) hω.1.1 hinner
    rw [cornerCellSchur_eq, cornerCellSchur_eq] at he
    change corner (η.compose V) = corner ω.E at he
    have hf := hW.interiorSchur_single_normalization
    rw [cornerCellSchur_eq, ← normalizerDiagonal_eq hω] at hf
    exact he.trans hf
  have hrows := wide_source_row_count hω hη hD hC hV hD₂ hC₂ hdis hPar hinner hwide hnd
  rw [ht] at hrows
  have hPC := (wide_source_factors hω hD hD₂ hdis ht hrows hspan).1
  have hcorner := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hω.isConnectedSkew_compose hD) (hη.isConnectedSkew_compose hC) hPar
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hcorner
  change corner (ω.compose D) = corner (η.compose C) at hcorner
  rw [hcorner] at hPC
  have hpos : 0 < b * K - 2 * t := by
    have hh := Nat.mul_le_mul_right K hb
    omega
  have hcomponent {X : Diagram} {P : Lambda} (hX : IsSkew X) (hXP : cellSchur X ∣ P)
      (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents X) :
      cellSchur A ∣ P := by
    apply dvd_trans _ hXP
    rw [components_product hX]
    exact dvd_prod_of_mem (fun X => cellSchur X) hA
  obtain ⟨FL, hFL, hrL⟩ := actual_factor_ancestors hη hV hV₂ hL
    (fun A hA _ => hcomponent hL (P := corner (η.compose V)) (by
      rw [hE, hΘ]
      exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)) A hA)
  obtain ⟨FU, hFU, hrU⟩ := actual_factor_ancestors hη hV hV₂ hU
    (fun A hA _ => hcomponent hU (P := corner (η.compose V)) (by
      rw [hE, hΘ]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)) A hA)
  obtain ⟨FZ, hFZ, hrZ⟩ := actual_factor_ancestors hη hV hV₂ hZ
    (fun A hA _ => hcomponent hZ (P := corner (η.compose V))
      (by rw [hE, hZZ]; exact dvd_mul_left _ _) A hA)
  obtain ⟨FB, hFB, hrB⟩ := actual_factor_ancestors hη hC hC₂ hB
    (fun A hA _ => hcomponent hB (P := corner (η.compose C)) (by
      rw [hPC, ← hBB]
      exact (dvd_pow_self _ hpos.ne').trans
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)) A hA)
  let L := ∏ A ∈ (CornerGluing.edgeComponents W.lowerCap).filter
    (fun A => η.period.toNat ≤ span A), cellSchur (FL A)
  let U := ∏ A ∈ (CornerGluing.edgeComponents W.upperCap).filter
    (fun A => η.period.toNat ≤ span A), cellSchur (FU A)
  let ζ := ∏ A ∈ (CornerGluing.edgeComponents Z).filter
    (fun A => η.period.toNat ≤ span A), cellSchur (FZ A)
  let Δ := ∏ A ∈ (CornerGluing.edgeComponents B).filter
    (fun A => η.period.toNat ≤ span A), cellSchur (FB A)
  have hθ : lowRatio η.period.toNat (cap ω hω) (compositionMap η (L * U)) := by
    rw [hΘ, map_mul]
    exact low_mul hrL hrU
  have hB' : lowRatio η.period.toNat (normalizerColumn ω) (compositionMap η Δ) := hBB ▸ hrB
  have hZ' : lowRatio η.period.toNat (normalizerDiagonal ω) (compositionMap η ζ) := hZZ ▸ hrZ
  have hθnorm := normalized_mul (normalized_ancestor_prod hV FL hFL)
    (normalized_ancestor_prod hV FU hFU)
  have hζnorm := normalized_ancestor_prod hV FZ hFZ
  have hΔnorm := normalized_ancestor_prod hC FB hFB
  have hin : lowRatio η.period.toNat (compositionMap η (corner V))
      (compositionMap η ((L * U) * ζ)) := by
    apply low_trans (low_symm (corner_transport_ratio hη hV hV₂))
    rw [hE, map_mul]
    exact low_mul hθ hZ'
  have hout : lowRatio η.period.toNat (compositionMap η (corner C))
      (compositionMap η (cellSchur V ^ t * (L * U) * Δ ^ (b * K - 2 * t) *
        ζ ^ (1 + b * K - t))) := by
    apply low_trans (low_symm (corner_transport_ratio hη hC hC₂))
    rw [hPC, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hf := low_pow (q_child_ratio hη hV hinner) t
    have hh := low_mul (low_mul (low_mul hf hθ) (low_pow hB' (b * K - 2 * t)))
      (low_pow hZ' (1 + b * K - t))
    rw [mul_comm _ (cellSchur ω.E ^ t)]
    rw [← mul_assoc, ← mul_assoc]
    exact hh
  obtain ⟨dL, hdL⟩ := ancestor_product_homogeneous hV FL hFL
  obtain ⟨dU, hdU⟩ := ancestor_product_homogeneous hV FU hFU
  obtain ⟨dB, hdB⟩ := ancestor_product_homogeneous hC FB hFB
  obtain ⟨dZ, hdZ⟩ := ancestor_product_homogeneous hV FZ hFZ
  have hElo : ω.width < span ω.E := by
    have := hω.1.span_eq
    have := hω.period_pos
    omega
  have hZlo : ∀ A ∈ CornerGluing.edgeComponents Z, span A < span ω.E := by
    intro A hA
    have hc := CornerGluing.isConnectedSkew_component hZ hA
    have hs : cellSchur A ∣ normalizerDiagonal ω :=
      hcomponent hZ (hZZ ▸ dvd_rfl) A hA
    have hl := polynomialSpan_le_of_dvd (normalizers_ne_zero hω.readoutLegal).2.2 hs
    rw [polynomialSpan_connected hc, normalizerDiagonal_eq hω] at hl
    change span A ≤ polynomialSpan (W.normalC hW) at hl
    have hb := hW.normalC_span_le
    change (polynomialSpan (W.normalC hW) : ℤ) ≤ max 0 (ω.period - ω.width - 2) at hb
    have hE := hω.1.span_eq
    have hp := hω.period_pos
    omega
  have hhat (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents B)
      (hAq : η.period.toNat ≤ span A) :
      ∃ X : Diagram, IsConnectedSkew X ∧ η.period.toNat ≤ span (η.compose X) ∧
        span (η.compose X) < span ω.E ∧
        cellSchur (η.compose X) ∣ normalizerColumn ω * normalizerDiagonal ω := by
    have hc := CornerGluing.isConnectedSkew_component hB hA
    obtain ⟨hX, hXeq⟩ := hFB A hA hAq
    have hXc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hX
    have he := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hXc) hc hXeq
    have hspanB := hW.hatMarkWindow_span_le hWne
    have hle : span A ≤ span B := Finset.card_le_card
      (Finset.image_mono content (CornerGluing.component_subset hA))
    refine ⟨FB A, hXc, he ▸ hAq, he ▸ (hle.trans_lt (hspanB.trans_lt hElo)), ?_⟩
    rw [hXeq]
    exact (hcomponent hB (hBB ▸ dvd_rfl) A hA).trans (dvd_mul_right _ _)
  have hmiddle (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents Z)
      (hAq : η.period.toNat ≤ span A) :
      ∃ X : Diagram, IsConnectedSkew X ∧ η.period.toNat ≤ span (η.compose X) ∧
        span (η.compose X) < span ω.E ∧
        cellSchur (η.compose X) ∣ normalizerColumn ω * normalizerDiagonal ω := by
    have hc := CornerGluing.isConnectedSkew_component hZ hA
    obtain ⟨hX, hXeq⟩ := hFZ A hA hAq
    have hXc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hX
    have he := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hXc) hc hXeq
    refine ⟨FZ A, hXc, he ▸ hAq, he ▸ hZlo A hA, ?_⟩
    rw [hXeq]
    exact (hcomponent hZ (hZZ ▸ dvd_rfl) A hA).trans (dvd_mul_left _ _)
  refine ⟨L * U, Δ, ζ, dL + dU, dB, dZ, (outer_eq_of_low_ratio hη
    (normalized_schur (CornerGluing.IsSkew.interior hV.1)) (normalized_mul hθnorm hζnorm) hin).symm,
    outer_eq_of_low_ratio hη (normalized_schur (CornerGluing.IsSkew.interior hC.1)) ?_ hout,
    hB', hZ',
    hdL.mul hdU, hdB, hdZ, normalized_ne_zero hθnorm, normalized_ne_zero hΔnorm,
    normalized_ne_zero hζnorm, ?_⟩
  · exact normalized_mul (normalized_mul (normalized_mul
      (normalized_pow (normalized_schur hV.1) t) hθnorm)
        (normalized_pow hΔnorm (b * K - 2 * t))) (normalized_pow hζnorm (1 + b * K - t))
  · rintro (hθn | hΔn | hζn)
    · have hcap : L ≠ 1 ∨ U ≠ 1 := by by_contra! hh; exact hθn (by rw [hh.1, hh.2, mul_one])
      have hH : B = W.lowerCap ∪ CornerGluing.translate (-W.v) W.upperCap :=
        hW.hatMarkWindow_eq_caps hWne
      rcases hcap with hLn | hUn
      · obtain ⟨A, hA, hq⟩ := ancestor_nontrivial hLn
        have hAc := CornerGluing.isConnectedSkew_component hL hA
        obtain ⟨X, hX, hXs⟩ := above_subset_component (H := B) hAc (by
          rw [hH]
          exact (CornerGluing.component_subset hA).trans Finset.subset_union_left)
        exact hhat X hX (hq.trans hXs)
      · obtain ⟨A, hA, hq⟩ := ancestor_nontrivial hUn
        have hAc := CornerGluing.isConnectedSkew_component hU hA
        obtain ⟨X, hX, hXs⟩ := above_subset_component (H := B)
          (isConnectedSkew_translate (-W.v) hAc) (by
          rw [hH]
          exact (Finset.image_mono (fun x => x + -W.v) (CornerGluing.component_subset hA)).trans
            Finset.subset_union_right)
        rw [span_translate] at hXs
        exact hhat X hX (hq.trans hXs)
    · obtain ⟨A, hA, hq⟩ := ancestor_nontrivial hΔn
      exact hhat A hA hq
    · obtain ⟨A, hA, hq⟩ := ancestor_nontrivial hζn
      exact hmiddle A hA hq

/-- Cancel the complete source mark power before passing to fine low-field proportionality.
The surviving high powers come from the actual hat and middle ancestors. -/
theorem wide_short_ratio {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {D C V : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {b K t r : ℕ} (hs : 1 ≤ b * (K - 1)) (hr : 1 ≤ r)
    (hclock : b * (K - 1) * ω.period.toNat = r * η.period.toNat)
    (heB : 2 * t ≤ b * (K - 1)) (hK : 1 ≤ K)
    (hND : fullNormalizer ω D = (-1) ^ signExponent ω D * normalizerRow ω ^ (b * K) *
      normalizerColumn ω ^ (2 * t) * normalizerDiagonal ω ^ t)
    {Δ ζ T : Lambda}
    (hB : lowRatio η.period.toNat (normalizerColumn ω) (compositionMap η Δ))
    (hZ : lowRatio η.period.toNat (normalizerDiagonal ω) (compositionMap η ζ))
    {c : ℚ} (hc : c ≠ 0)
    (hR : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) (b * (K - 1)) (cellSchur D) =
      X 1 ^ t * (c • X b.succPNat))
    (hT : mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C) = cellSchur V ^ t * T) :
    lowRatio η.period.toNat (compositionMap η T)
      (compositionMap η (Δ ^ (b * (K - 1) - 2 * t) * ζ ^ (b * (K - 1) - t)) *
        cellSchur (rowComposite ω (b + 1))) := by
  let s := b * (K - 1)
  let e := s - 2 * t
  let z := s - t
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let G := cellSchur (rowComposite ω (b + 1))
  let N := ooChi η ^ r * fullNormalizer η V ^ t
  let μ := (-1 : Lambda) ^ signExponent ω D
  obtain ⟨hA0, hB0, hZ0⟩ := normalizers_ne_zero hω.readoutLegal
  obtain ⟨⟨sgn, hsgn, hχ⟩, -⟩ := weightedCov_ordinary hω hoω
  have hμ : IsSign μ := IsSign.neg_one.pow _
  have hμl : IsBelow η.period.toNat μ := (IsSign.neg_one.pow _).mem_supported' _
  have hsgnl : IsBelow η.period.toNat sgn := hsgn.mem_supported' _
  have hχlow : IsBelow η.period.toNat (ooChi η) := (weightedCov_ordinary hη hoη).mem_supported hη
  have hVlow : IsBelow η.period.toNat (fullNormalizer η V) := fullNormalizer_mem_supported hη V
  have hN : IsBelow η.period.toNat N := (hχlow.pow r).mul (hVlow.pow t)
  have hN0 : N ≠ 0 := mul_ne_zero
    (pow_ne_zero _ ((weightedCov_ordinary hη hoη).ne_zero hη))
    (pow_ne_zero _ (SkewRibbonPeriod.fullNormalizer_ne_zero hη V))
  have hp : compositionMap ω (c • X b.succPNat) = MvPolynomial.C c * A ^ b * G := by
    rw [map_smul, compositionMap_X, modifiedGen, MvPolynomial.smul_eq_C_mul]
    simp only [Nat.succPNat_coe, Nat.succ_sub_one]
    change MvPolynomial.C c * (A ^ b * G) = _
    exact (mul_assoc _ _ _).symm
  have hEq := ProbeResidueReduction.original_short_cross_identity hω hη hoω hoη hD hC hV
    hPar hinner hs hr hclock hR hT
  simp only [hND, hχ, hp, mul_pow] at hEq
  change (μ * A ^ (b * K) * B ^ (2 * t) * Z ^ t) * ooChi η ^ r *
      fullNormalizer η V ^ t * compositionMap η T =
    fullNormalizer η C * (sgn ^ s * (A ^ s * B ^ s * Z ^ s)) * (MvPolynomial.C c * A ^ b * G) at hEq
  have hk : b * K = s + b := by
    have h := Nat.mul_le_mul_left b hK
    simp only [mul_one] at h
    dsimp only [s]
    rw [Nat.mul_sub, mul_one]
    omega
  have he : s = 2 * t + e := by dsimp [e, s]; omega
  have hz : s = t + z := by dsimp [z, s]; omega
  have heq : μ * N * compositionMap η T =
      (fullNormalizer η C * sgn ^ s * MvPolynomial.C c) * (B ^ e * Z ^ z * G) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0))
      (pow_ne_zero _ hZ0) : A ^ (b * K) * B ^ (2 * t) * Z ^ t ≠ 0)
    calc
      _ = (μ * A ^ (b * K) * B ^ (2 * t) * Z ^ t) * ooChi η ^ r *
          fullNormalizer η V ^ t * compositionMap η T := by dsimp [N]; ring
      _ = _ := hEq
      _ = _ := by
        rw [hk, pow_add, show B ^ s = B ^ (2 * t) * B ^ e by rw [← pow_add, ← he],
          show Z ^ s = Z ^ t * Z ^ z by rw [← pow_add, ← hz]]
        ring
  have hcL : IsBelow η.period.toNat (MvPolynomial.C c) := Subalgebra.algebraMap_mem _ c
  have hlow : lowRatio η.period.toNat (compositionMap η T) (B ^ e * Z ^ z * G) :=
    ⟨μ * N, fullNormalizer η C * sgn ^ s * MvPolynomial.C c, hμl.mul hN,
      ((show IsBelow η.period.toNat (fullNormalizer η C) from fullNormalizer_mem_supported hη C).mul
        (hsgnl.pow _)).mul hcL,
      mul_ne_zero hμ.ne_zero' hN0, mul_ne_zero (mul_ne_zero
        (SkewRibbonPeriod.fullNormalizer_ne_zero hη C) (pow_ne_zero _ hsgn.ne_zero'))
        (MvPolynomial.C_ne_zero.mpr hc), heq⟩
  apply low_trans hlow
  rw [map_mul, map_pow, map_pow]
  exact low_mul (low_mul (low_pow hB e) (low_pow hZ z))
    ⟨1, 1, Subalgebra.one_mem _, Subalgebra.one_mem _, one_ne_zero, one_ne_zero, rfl⟩

theorem cancel_wide_powers {η : MarkedInner} (hη : η.IsLegal)
    {P T G : Lambda} (hP0 : P ≠ 0) (hT0 : T ≠ 0)
    (h : lowRatio η.period.toNat (compositionMap η T) (compositionMap η P * G)) :
    ∃ Q : Lambda, Q ≠ 0 ∧ T = P * Q ∧
      lowRatio η.period.toNat (compositionMap η Q) G := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  have hdiv : compositionMap η P ∣ A * compositionMap η T := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨Q, hQ⟩ := dvd_of_image_dvd hη hT0 hA0 (degreeOf_pv_eq_zero_of_low hη hA) hdiv
  have hQ0 : Q ≠ 0 := by
    intro h0
    exact hT0 (by rw [hQ, h0, mul_zero])
  refine ⟨Q, hQ0, hQ, A, B, hA, hB, hA0, hB0, ?_⟩
  have hP' : compositionMap η P ≠ 0 := fun hp =>
    hP0 (compositionMap_injective hη (hp.trans (map_zero _).symm))
  apply mul_left_cancel₀ hP'
  rw [hQ, map_mul] at he
  calc
    _ = A * (compositionMap η P * compositionMap η Q) := by ring
    _ = B * (compositionMap η P * G) := he
    _ = _ := by ring

/-- The complete corner gives the remaining short quotient's weight; subtracting the
weight of the inherited component leaves `a + b * (dB + dZ)`. -/
theorem wide_quotient_weight {η : MarkedInner} {C V : Diagram} {θ Δ ζ Q : Lambda}
    (hC : IsConnectedSkew C) (hV : IsConnectedSkew V) (hQ : Q ≠ 0)
    {dΘ dB dZ a b K t r : ℕ}
    (hwΘ : θ.IsWeightedHomogeneous degWeight dΘ) (hwB : Δ.IsWeightedHomogeneous degWeight dB)
    (hwZ : ζ.IsWeightedHomogeneous degWeight dZ) (hθ0 : θ ≠ 0) (hB0 : Δ ≠ 0) (hZ0 : ζ ≠ 0)
    (hΓ : θ * ζ = corner V)
    (hcorner : corner C = cellSchur V ^ t * θ * Δ ^ (b * K - 2 * t) *
      ζ ^ (1 + b * K - t))
    (hr : 1 ≤ r) (hspan : span C = r + (a + span V))
    (hK : 1 ≤ K) (he : 2 * t ≤ b * (K - 1))
    (hT : mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C) =
      cellSchur V ^ t * ((Δ ^ (b * (K - 1) - 2 * t) * ζ ^ (b * (K - 1) - t)) * Q)) :
    Q.IsWeightedHomogeneous degWeight (V.card + (a + b * (dB + dZ))) := by
  let eB := b * (K - 1) - 2 * t
  let eZ := b * (K - 1) - t
  have hwV := isWeightedHomogeneous_cellSchur hV.1
  have hV0 := (irreducible_cellSchur_connected hV).ne_zero
  have hVi := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  change (corner V).IsWeightedHomogeneous degWeight _ at hVi
  rw [← hΓ] at hVi
  have hVweight := hVi.inj_right (mul_ne_zero hθ0 hZ0) (hwΘ.mul hwZ)
  have hCi := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hC.1)
  change (corner C).IsWeightedHomogeneous degWeight _ at hCi
  rw [hcorner] at hCi
  have hCweight := hCi.inj_right (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero t hV0) hθ0) (pow_ne_zero _ hB0)) (pow_ne_zero _ hZ0))
    ((((hwV.pow t).mul hwΘ).mul (hwB.pow (b * K - 2 * t))).mul (hwZ.pow (1 + b * K - t)))
  have hfactor := (hwV.pow t).mul ((hwB.pow eB).mul (hwZ.pow eZ))
  have hfactor0 : cellSchur V ^ t * (Δ ^ eB * ζ ^ eZ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero t hV0) (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hZ0))
  have hnum := (mixedOp_homogeneous (η.period : ℚ) (ordTheta η : ℚ) hr
    (isWeightedHomogeneous_cellSchur hC.1)).1
  rw [hT, ← mul_assoc] at hnum
  obtain ⟨k, hk⟩ := exists_isWeightedHomogeneous_of_mul hQ hfactor0 (by
    rw [mul_comm]; exact hnum)
  have hw := (hfactor.mul hk).inj_right (mul_ne_zero hfactor0 hQ) hnum
  have hVc := CornerGluing.card_eq_span_add_interior hV.1
  have hCc := CornerGluing.card_eq_span_add_interior hC.1
  change V.card = span V + (CornerGluing.diagramInterior V).card at hVc
  change C.card = span C + (CornerGluing.diagramInterior C).card at hCc
  have hBK : b * K = b * (K - 1) + b := by
    have h := Nat.mul_le_mul_left b hK
    simp only [mul_one] at h
    rw [Nat.mul_sub, mul_one]
    omega
  have hBdeg : b * K - 2 * t = eB + b := by dsimp [eB]; omega
  have hZdeg : 1 + b * K - t = eZ + (b + 1) := by dsimp [eZ]; omega
  simp only [Nat.nsmul_eq_mul] at hCweight hw
  rw [hCc, hspan, hCweight, hBdeg, hZdeg, Nat.add_mul, Nat.add_mul] at hw
  have hk' : k = V.card + (a + b * (dB + dZ)) := by
    rw [Nat.mul_add, hVc, hVweight]
    rw [Nat.add_mul b 1 dZ, one_mul] at hw
    omega
  rwa [hk'] at hk

/-- A nonzero grading-fixed multiple of a rational `b`-th power cannot have weight
`a + b*k` at a coprime grid. No transcendence hypothesis on the prospective root is needed. -/
theorem wide_residue_obstruction {K : Type*} [Field K] {a b k : ℕ} (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) {τ : RatFunc K} {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : RatFunc.C c * τ ^ b = RatFunc.C c' * (RatFunc.X : RatFunc K) ^ (a + b * k)) : False := by
  have hnot : ¬ (b : ℤ) ∣ (a : ℤ) + (b : ℤ) * (k : ℤ) := by
    intro he
    have hba : (b : ℤ) ∣ (a : ℤ) := by
      simpa using dvd_sub he (dvd_mul_right (b : ℤ) (k : ℤ))
    have hunit := hcop.symm.isUnit_of_dvd hba
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hunit
    omega
  have hn : ((a : ℤ) + (b : ℤ) * (k : ℤ)) ≠ 0 := by
    intro h0
    apply hnot
    rw [h0]
    exact dvd_zero _
  apply hnot
  let P : Polynomial K := Polynomial.C c * Polynomial.X ^ b
  have hP : Polynomial.aeval τ P =
      RatFunc.C c' * (RatFunc.X : RatFunc K) ^ ((a : ℤ) + (b : ℤ) * (k : ℤ)) := by
    simpa only [P, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      ← RatFunc.algebraMap_eq_C, ← Nat.cast_add, ← Nat.cast_mul, zpow_natCast] using h
  have hdiv := ProbeResidueReduction.graded_residue_dvd_of_weight hc' hn hP
  simpa only [P, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow] using hdiv

private theorem cancel_row_power {R : Type*} [CommRing R] [IsDomain R]
    {A B Z F G H E J ε : R} {i j k : ℕ}
    (hA : A ≠ 0) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : (A * F) * (A ^ (i - 1) * G) - E * (A ^ i * H) =
      (ε * (A ^ i * B ^ j * Z ^ k)) * J) : B * Z ∣ F * G - E * H := by
  have hpow : A * A ^ (i - 1) = A ^ i := by
    calc
      A * A ^ (i - 1) = A ^ (1 + (i - 1)) := by rw [pow_add, pow_one]
      _ = A ^ i := by rw [show 1 + (i - 1) = i by omega]
  have he : F * G - E * H = ε * B ^ j * Z ^ k * J := by
    apply mul_left_cancel₀ (pow_ne_zero i hA)
    calc
      _ = (A * F) * (A ^ (i - 1) * G) - E * (A ^ i * H) := by
        rw [mul_sub, ← hpow]
        ac_rfl
      _ = _ := by rw [h]; ac_rfl
  rw [he]
  have hd : B * Z ∣ B ^ j * Z ^ k :=
    mul_dvd_mul (dvd_pow_self _ hj.ne') (dvd_pow_self _ hk.ne')
  rw [mul_assoc ε]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd ε) J

set_option maxHeartbeats 800000 in
-- The dependent two-row profile and the composition factor are unfolded in the same proof.
private theorem source_row_difference {ω : MarkedInner} (hω : ω.IsLegal)
    (j : ℕ+) (hj : 2 ≤ (j : ℕ)) :
    normalizerColumn ω * normalizerDiagonal ω ∣
      cellSchur (rowComposite ω 2) * cellSchur (rowComposite ω j) -
        cellSchur ω.E * cellSchur (rowComposite ω ((j : ℕ) + 1)) := by
  let S : TwoRowParameters :=
    { x := 2, y := j, d := 1, w := 0, x_bound := by decide, y_bound := by omega }
  let D := twoRowInner S
  let i : ℕ+ := ⟨(j : ℕ) + 1, by omega⟩
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  have hD := twoRowInner_connected S
  have htop : (2 : ℤ) + (j : ℤ) - 1 = (i : ℤ) := by
    change (2 : ℤ) + (j : ℤ) - 1 = (((j : ℕ) + 1 : ℕ) : ℤ)
    omega
  have hschur : cellSchur D = X 2 * X j - X 1 * X i := by
    rw [twoRowInner_schur]
    change SkewGluing.hh ((2 : ℕ+) : ℤ) * SkewGluing.hh (j : ℤ) -
      SkewGluing.hh ((1 : ℕ+) : ℤ) * SkewGluing.hh ((2 : ℤ) + (j : ℤ) - 1) = _
    rw [htop]
    simp only [SkewGluing.hh_pnat]
  let x : ℤ × ℤ := (0, (j : ℤ) - 1)
  let y : ℤ × ℤ := (1, (j : ℤ) - 1)
  have hx : x ∈ D := by
    change x ∈ twoRows 2 (j : ℕ) 1 _ _
    rw [mem_twoRows]
    left
    dsimp [x]
    omega
  have hy : y ∈ D := by
    change y ∈ twoRows 2 (j : ℕ) 1 _ _
    rw [mem_twoRows]
    right
    omega
  have hrow : D.image Prod.fst = {0, 1} := by
    ext z
    constructor
    · rintro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      change u ∈ twoRows 2 (j : ℕ) 1 _ _ at hu
      obtain ⟨r, c⟩ := u
      rw [mem_twoRows] at hu
      rcases hu with hu | hu <;> simp [hu.1]
    · intro hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_image_of_mem _ hx
      · obtain rfl := mem_singleton.mp hz
        exact mem_image_of_mem _ hy
  have hAexp : D.card - numRows D = (j : ℕ) := by
    have hc : D.card = 2 + (j : ℕ) := twoRowInner_card S
    change D.card - (D.image Prod.fst).card = _
    rw [hc, hrow, show ({0, 1} : Finset ℤ).card = 2 by decide]
    omega
  have hBexp : 0 < D.card - numCols D := by
    rw [numCols_eq_image_snd]
    have hle : (D.image Prod.snd).card ≤ D.card := card_image_le
    apply Nat.sub_pos_of_lt
    apply lt_of_le_of_ne hle
    intro he
    have hinj := card_image_iff.mp he
    have hxy := hinj hx hy (show x.2 = y.2 from rfl)
    have h := congrArg Prod.fst hxy
    dsimp [x, y] at h
    omega
  have hZexp : 0 < D.card - span D := by
    have hi : (CornerGluing.diagramInterior D).Nonempty := by
      let z : ℤ × ℤ := (0, (j : ℤ) - 2)
      refine ⟨z, mem_filter.mpr ⟨?_, ?_⟩⟩
      · change z ∈ twoRows 2 (j : ℕ) 1 _ _
        rw [mem_twoRows]
        left
        dsimp [z]
        omega
      · change ((1 : ℤ), (j : ℤ) - 2 + 1) ∈ twoRows 2 (j : ℕ) 1 _ _
        rw [mem_twoRows]
        right
        omega
    have hp := card_pos.mpr hi
    have h : D.card = span D + (CornerGluing.diagramInterior D).card :=
      CornerGluing.card_eq_span_add_interior hD.1
    exact Nat.sub_pos_of_lt ((Nat.lt_add_of_pos_right hp).trans_eq h.symm)
  have h := compositionMap_cellSchur hω hD
  rw [hschur, map_sub, map_mul, map_mul, compositionMap_X_one] at h
  simp only [compositionMap_X, modifiedGen, fullNormalizer, normalizationFactor] at h
  change _ = ((-1 : Lambda) ^ signExponent ω D *
    (A ^ (D.card - numRows D) * B ^ (D.card - numCols D) * Z ^ (D.card - span D))) *
    cellSchur (ω.compose D) at h
  rw [hAexp] at h
  change A ^ 1 * cellSchur (rowComposite ω 2) *
      (A ^ ((j : ℕ) - 1) * cellSchur (rowComposite ω j)) -
      cellSchur ω.E * (A ^ ((j : ℕ) + 1 - 1) * cellSchur (rowComposite ω ((j : ℕ) + 1))) =
    ((-1 : Lambda) ^ signExponent ω D *
      (A ^ (j : ℕ) * B ^ (D.card - numCols D) * Z ^ (D.card - span D))) *
      cellSchur (ω.compose D) at h
  rw [Nat.add_sub_cancel, pow_one] at h
  exact cancel_row_power (normalizers_ne_zero hω.readoutLegal).1
    (show 0 < (j : ℕ) by omega) hBexp hZexp h

private theorem raw_row_power {K : Type*} [Field K] [Algebra ℚ K]
    {ω : MarkedInner} (hω : ω.IsLegal) (ev : Lambda →ₐ[ℚ] K)
    (hbz : ev (normalizerColumn ω * normalizerDiagonal ω) = 0)
    (hf : ev (cellSchur ω.E) ≠ 0) (b : ℕ) :
    ev (cellSchur (rowComposite ω (b + 1))) =
      ev (cellSchur ω.E) *
        (ev (cellSchur (rowComposite ω 2)) / ev (cellSchur ω.E)) ^ b := by
  let M (n : ℕ) := ev (cellSchur (rowComposite ω n))
  let f := ev (cellSchur ω.E)
  have h₁ : M 1 = f := by
    have h := compositionMap_X_one ω
    rw [compositionMap_X, modifiedGen] at h
    change normalizerRow ω ^ 0 * cellSchur (rowComposite ω 1) = cellSchur ω.E at h
    simp only [pow_zero, one_mul] at h
    exact congrArg ev h
  have hstep : ∀ j, 2 ≤ j → f * M (j + 1) = M 2 * M j := by
    intro j hj
    obtain ⟨P, hP⟩ := source_row_difference hω ⟨j, by omega⟩ hj
    have h := congrArg ev hP
    rw [map_sub, map_mul, map_mul, map_mul, hbz, zero_mul, sub_eq_zero] at h
    exact h.symm
  have h := ProbeResidueReduction.row_residue_powers M hf h₁ hstep b
  change M (b + 1) = f ^ (b + 1) * (M 2 / f ^ 2) ^ b at h
  have he : M 2 / f ^ 2 = (M 2 / f) / f := by rw [div_div, pow_two]
  change M (b + 1) = f * (M 2 / f) ^ b
  rw [h, he, div_pow, pow_succ]
  rw [← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero b hf)]

theorem wide_exclude_at_child {K : Type*} [Field K] [CharZero K]
    {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V W : Diagram} (hV : IsConnectedSkew V) (hW : IsConnectedSkew W)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdiv : cellSchur (η.compose W) ∣ normalizerColumn ω * normalizerDiagonal ω)
    (ev : Lambda →ₐ[ℚ] K)
    (hunit : ∀ P : Lambda, IsBelow η.period.toNat P → P ≠ 0 → ev P ≠ 0)
    (hzero : ev (cellSchur (η.compose W)) = 0) (hf : ev (cellSchur ω.E) ≠ 0)
    {a b k : ℕ} (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hG : ev (cellSchur (rowComposite ω (b + 1))) ≠ 0)
    {Q : Lambda} (hQ : Q.IsWeightedHomogeneous degWeight (V.card + (a + b * k)))
    (hEq : lowRatio η.period.toNat (compositionMap η Q)
      (cellSchur (rowComposite ω (b + 1)))) : False := by
  obtain ⟨σ, hlow, hsc⟩ := ProbeResidueReduction.actual_fine_scaling hη ev hunit
  let G := cellSchur (rowComposite ω (b + 1))
  let f := cellSchur ω.E
  let e : K →+* RatFunc K := algebraMap K (RatFunc K)
  let x : RatFunc K := RatFunc.X
  have hsplit {J : Diagram} (hJ : IsConnectedSkew J) :
      σ (cellSchur (η.compose J)) = x ^ J.card * e (ev (cellSchur (η.compose J))) := by
    let N := fullNormalizer η J
    have hNl := fullNormalizer_mem_supported hη J
    have hN := hunit N hNl (SkewRibbonPeriod.fullNormalizer_ne_zero hη J)
    have h := hsc (cellSchur J) J.card (isWeightedHomogeneous_cellSchur hJ.1)
    rw [compositionMap_cellSchur hη hJ, map_mul, hlow _ hNl, map_mul, map_mul] at h
    apply mul_left_cancel₀ (show e (ev N) ≠ 0 from (map_ne_zero e).2 hN)
    calc
      _ = x ^ J.card * (e (ev N) * e (ev (cellSchur (η.compose J)))) := h
      _ = _ := by ring
  have hfσ : σ f = x ^ V.card * e (ev f) := by
    have h := hsplit hV
    rw [hinner] at h
    exact h
  have hfσ0 : σ f ≠ 0 := by
    rw [hfσ]
    exact mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) ((map_ne_zero e).2 hf)
  obtain ⟨M, hM⟩ := hdiv
  have hBσ : σ (normalizerColumn ω * normalizerDiagonal ω) = 0 := by
    rw [hM, map_mul, hsplit hW, hzero, map_zero, mul_zero, zero_mul]
  let τ := σ (cellSchur (rowComposite ω 2)) / σ f
  have hpow : σ G = σ f * τ ^ b := raw_row_power hω σ hBσ hfσ0 b
  obtain ⟨A, B, hAl, hBl, hA0, hB0, hAB⟩ := hEq
  have hB := hunit B hBl hB0
  have hABev := congrArg ev hAB
  simp only [map_mul] at hABev
  have hnum : ev A * ev (compositionMap η Q) ≠ 0 := by
    rw [hABev]
    exact mul_ne_zero hB hG
  let c := (ev A * ev (compositionMap η Q)) / (ev B * ev f)
  have hc : c ≠ 0 := div_ne_zero hnum (mul_ne_zero hB hf)
  apply wide_residue_obstruction (k := k) hb hcop (one_ne_zero : (1 : K) ≠ 0) hc (τ := τ)
  rw [map_one, one_mul, ← RatFunc.algebraMap_eq_C]
  have hσ := congrArg σ hAB
  simp only [map_mul] at hσ
  rw [hlow _ hAl, hlow _ hBl, hsc Q _ hQ, hpow, hfσ, pow_add] at hσ
  dsimp only [c, e, x]
  rw [map_div₀, map_mul, map_mul]
  have hd : algebraMap K (RatFunc K) (ev B) * algebraMap K (RatFunc K) (ev f) ≠ 0 :=
    mul_ne_zero ((map_ne_zero (algebraMap K (RatFunc K))).2 hB)
      ((map_ne_zero (algebraMap K (RatFunc K))).2 hf)
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  apply mul_left_cancel₀ (pow_ne_zero V.card (RatFunc.X_ne_zero : (RatFunc.X : RatFunc K) ≠ 0))
  linear_combination -hσ

private theorem empty_cuts_of_rows {D : Diagram} {n : ℕ} (P : ProbeOutsideBoard D (n + 1))
    (hrows : (D.image Prod.fst).card = n + 1) : stripCuts P = ∅ := by
  classical
  have hn : (D.image Prod.fst).card = P.rows + 1 := by
    calc
      _ = ((translate P.translation P.profile.cells).image Prod.fst).card :=
        congrArg (fun D : Diagram => (D.image Prod.fst).card) P.diagram_eq
      _ = _ := by
        change ((CornerGluing.translate P.translation P.profile.cells).image Prod.fst).card = _
        rw [CornerGluing.rowCount_translate, P.profile.rowCount_cells]
  have hXi : (OutsideDeterminant.xiSet P.profile).card = P.rows + 1 := by
    unfold OutsideDeterminant.xiSet
    rw [card_image_of_injective _ P.profile.xi_strictAnti.injective]
    simp
  have he := card_sdiff_add_card_inter (OutsideDeterminant.xiSet P.profile)
    (OutsideDeterminant.zetaSet P.profile)
  rw [P.sink_count, hXi] at he
  have hzero : (OutsideDeterminant.xiSet P.profile ∩
      OutsideDeterminant.zetaSet P.profile).card = 0 := by omega
  change ((OutsideDeterminant.xiSet P.profile ∩
      OutsideDeterminant.zetaSet P.profile).image Int.toNat) = ∅
  rw [card_eq_zero.mp hzero, image_empty]

private theorem pencil_eq_mixedOp (p ρ : ℚ) {s : ℕ} (hs : 0 < s) :
    pencil s p ρ = mixedOp p ρ s := by
  have hV : Response.weightDer s = SkewMarkedFactor.wDeriv s := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [← SkewGluing.hh_pnat j, Response.weightDer_hh hs, SkewGluing.hh_pnat,
      SkewMarkedFactor.wDeriv_X]
    push_cast
    simp only [map_sub, map_natCast]
  have hδ : Response.hallDer s = SkewGluing.Plan.pDeriv s := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [← SkewGluing.hh_pnat j, Response.hallDer_hh hs, SkewGluing.hh_pnat,
      SkewGluing.Plan.pDeriv_X]
  rw [pencil, mixedOp, hV, hδ]

/-- A source outside grid with one row per section has a scalar row short quotient.
The pencil has its original phase, which need not be positive. -/
theorem source_row_quotient {p ρ : ℚ} (hp : 0 < p) (hρ : -p < ρ ∧ ρ < p)
    {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : B.m = 1) (hb : 2 ≤ B.a) (hrows : (D.image Prod.fst).card = B.t + 1) :
    ∃ c : ℚ, c ≠ 0 ∧ mixedOp p ρ B.shift (cellSchur D) =
      X 1 ^ B.t * (c • X B.a.succPNat) := by
  classical
  let N := B.a + B.m
  have hN : 0 < N := by dsimp [N]; omega
  let u : ℚ := (-1) ^ P.rows
  let c : ℚ := N * p + ρ -
    (if B.k 0 = 1 then B.m * p + ρ else 0) -
    (if B.k B.t = 1 then B.m * p + ρ else 0)
  have hba : (2 : ℚ) ≤ B.a := by exact_mod_cast hb
  have hc : c ≠ 0 := by
    apply ne_of_gt
    unfold c N
    rw [hm]
    push_cast
    by_cases hl : B.k 0 = 1 <;> by_cases hr : B.k B.t = 1 <;>
      simp only [hl, hr, ite_true, ite_false, one_mul, sub_zero] <;>
      nlinarith [hρ.1, hρ.2]
  have hu : u * u = 1 := by unfold u; rw [← mul_pow]; norm_num
  have hu0 : u ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hcuts := empty_cuts_of_rows P hrows
  obtain ⟨hs, hw⟩ := hG.positions hH
  have hSources : (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) =
      OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile := by
    simp_rw [← hs]
    apply image_orderEmbOfFin_univ
  have hSinks : (univ.image fun i : Fin (B.t + 1) => (B.sink i : ℤ)) =
      OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile := by
    simp_rw [← hw]
    apply image_orderEmbOfFin_univ
  have hsub : ∀ q < B.t, B.entry ((stripCuts P).image fun j : ℕ => (j : ℤ)) (q + 1) q = X 1 := by
    intro q hq
    let i : Fin B.t := ⟨q, hq⟩
    have hb := hG.band i
    have he : outsideSink P i.castSucc = outsideSource P i.succ + 1 := by
      rw [hm] at hb
      omega
    have h := P.singleton_entry i.succ i.castSucc he
    change OutsideDeterminant.stripSchur CornerGluing.hh _ (outsideSource P i.succ)
      (outsideSink P i.castSucc) = X 1 at h
    rw [hs, hw] at h
    simpa only [stripCuts_cast P, BandLattice.entry, i, Fin.val_succ, Fin.val_castSucc] using h
  obtain ⟨hFirst, hLast⟩ := (sourceEndWords hH hG hm).complements p ρ
  have h := B.pencil_schur_eq_correctedWindow P.profile hH
    (fun x => hSources ▸ OutsideDeterminant.mem_sources hH x)
    (fun x => hSinks ▸ OutsideDeterminant.mem_sinks hH x)
    (stripCuts_valid P hH hG) (stripCuts_cast P) (X 1) hsub p ρ hFirst hLast
  have hSchur : cellSchur D = P.profile.schur := by
    calc
      _ = cellSchur (translate P.translation P.profile.cells) := congrArg cellSchur P.diagram_eq
      _ = _ := by
        rw [SkewGluing.cellSchur_translate, SkewRibbonPeriod.skewCellSchur_eq_corner
          P.profile.isSkew_cells, CornerGluing.cellSchur_cells]
  have hrib : ribbonPoly (R := ℚ) N ∅ = X N := by
    have hpos : (0 : ℤ) < N := by exact_mod_cast hN
    simp [ribbonPoly, chainProd_pair (R := ℚ) (Nat.zero_le N), SkewPeriodComparison.hh,
      hpos.not_gt, hN.ne']
  have hWindow : B.correctedWindow (stripCuts P) p ρ = c • (X N : MvPolynomial ℕ ℚ) := by
    rw [hcuts]
    have hwindow := windowSum_self p ρ hN (A := ∅) (empty_subset _) false false
    dsimp only [N] at hrib hwindow
    unfold BandLattice.correctedWindow
    simp only [firstCuts, lastCuts, empty_inter, image_empty, notMem_empty, decide_false,
      hwindow, Bool.toNat_false, Nat.cast_zero, sub_zero, one_mul, hrib,
      BandLattice.firstCorrection, BandLattice.lastCorrection]
    dsimp only [c, N]
    by_cases h₁ : B.k 0 = 1 <;> by_cases h₂ : B.k B.t = 1 <;>
      simp [h₁, h₂, MvPolynomial.smul_eq_C_mul] <;> ring
  rw [← hSchur, pencil_eq_mixedOp p ρ (B.m_pos.trans B.component_lt_shift), hWindow] at h
  have hrename : windowRename (X (1 : ℕ+)) = X 1 := rename_X _ _
  have hrenameN : windowRename (X B.a.succPNat) = X N := by
    rw [windowRename, rename_X]
    simp [N, hm]
  refine ⟨u * c, mul_ne_zero hu0 hc, rename_injective _ PNat.coe_injective ?_⟩
  change windowRename (mixedOp p ρ B.shift (cellSchur D)) = _
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hu0)
  have he : MvPolynomial.C u * windowRename (mixedOp p ρ B.shift (cellSchur D)) =
      X 1 ^ B.t * (c • X N : MvPolynomial ℕ ℚ) := by
    simpa only [u, map_pow, map_neg, map_one, hrename] using h
  have hsign : (MvPolynomial.C u : MvPolynomial ℕ ℚ) *
      MvPolynomial.C (u * c) = MvPolynomial.C c := by
    rw [← C_mul, ← mul_assoc, hu, one_mul]
  calc
    _ = X 1 ^ B.t * (c • X N : MvPolynomial ℕ ℚ) := he
    _ = MvPolynomial.C u * windowRename (X 1 ^ B.t * ((u * c) • X B.a.succPNat)) := by
      have he₁ : windowRename ((X (1 : ℕ+) : Lambda) ^ B.t) =
          (X 1 : MvPolynomial ℕ ℚ) ^ B.t := (map_pow windowRename _ _).trans
        (congrArg (fun x : MvPolynomial ℕ ℚ => x ^ B.t) hrename)
      have he₂ : windowRename ((u * c) • (X B.a.succPNat : Lambda)) =
          (u * c) • (X N : MvPolynomial ℕ ℚ) :=
        (map_smul windowRename (u * c) _).trans (congrArg ((u * c) • ·) hrenameN)
      rw [map_mul, he₁, he₂, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      calc
        _ = X 1 ^ B.t * ((MvPolynomial.C u * MvPolynomial.C (u * c)) * X N) := by
          rw [hsign]
        _ = _ := by ring

/-- The source row pencil in the original supplied ordinary gauge. -/
theorem original_source_row_quotient {ω : MarkedInner} (hω : ω.IsLegal)
    {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : B.m = 1) (hb : 2 ≤ B.a) (hrows : (D.image Prod.fst).card = B.t + 1) :
    ∃ c : ℚ, c ≠ 0 ∧
      mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) B.shift (cellSchur D) =
        X 1 ^ B.t * (c • X B.a.succPNat) := by
  have hp : (0 : ℚ) < (ω.period : ℚ) := by exact_mod_cast hω.period_pos
  have h := ordTheta_bound hω
  have hρ : -(ω.period : ℚ) < (ordTheta ω : ℚ) ∧ (ordTheta ω : ℚ) < (ω.period : ℚ) :=
    ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact source_row_quotient hp hρ B P hH hG hm hb hrows

/-- The wide branch after the original source row pencil. The candidate quotient, both
ancestor identities, and the residue-field contradiction are derived from the supplied charts. -/
theorem wide_inventory_of_row_quotient {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hwide : η.period.toNat ≤ ω.width) (hnd : ¬ η.period ∣ ω.period)
    {a b K t : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hK : t + 1 ≤ K) (ht₀ : 1 ≤ t)
    (ht : (CornerGluing.diagramInterior D).card = t)
    (hDspan : span D = 1 + b * K) (hCspan : span C = span V + a * K)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    {c : ℚ} (hc : c ≠ 0)
    (hR : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) (b * (K - 1)) (cellSchur D) =
      X 1 ^ t * (c • X b.succPNat)) :
    Plan.IsRibbon V ∧ corner C = cellSchur V ^ t := by
  let s := b * (K - 1)
  let r := a * (K - 1)
  have hK₂ : 2 ≤ K := by omega
  have hs : 1 ≤ s := Nat.mul_pos (by omega) (by omega)
  have hr : 1 ≤ r := Nat.mul_pos ha (by omega)
  have hsr : s * ω.period.toNat = r * η.period.toNat := by
    dsimp only [s, r]
    rw [mul_right_comm b, mul_right_comm a, hclock]
  have hnot : ¬ (X 1 : Lambda) ∣ (c • X b.succPNat) := by
    intro hh
    have hJ : b.succPNat ≠ 1 := by
      intro h
      have hn : b + 1 = 1 := by
        simpa only [Nat.succPNat_coe, PNat.one_coe] using congrArg PNat.val h
      omega
    have hcc : (c • X b.succPNat : Lambda) ≠ 0 := smul_ne_zero hc (X_ne_zero _)
    obtain ⟨F, hF⟩ := hh
    have hF0 : F ≠ 0 := fun h => hcc (by simp [hF, h])
    have hdeg := congrArg (degreeOf (1 : ℕ+)) hF
    rw [MvPolynomial.smul_eq_C_mul, degreeOf_mul_eq (MvPolynomial.C_ne_zero.mpr hc)
      (X_ne_zero _), degreeOf_C, degreeOf_X_of_ne hJ.symm, zero_add,
      degreeOf_mul_eq (X_ne_zero _) hF0, degreeOf_X_self] at hdeg
    omega
  obtain ⟨T, hT0, -, -, hT⟩ := ProbeResidueReduction.original_candidate_short_quotient
    hω hη hoω hoη hD hC hV hPar hinner hs hr hsr hR hnot
  obtain ⟨θ, Δ, ζ, dΘ, dB, dZ, hΓ, hcorner, hB, hZ, hθw, hBw, hZw, hθ0, hB0, hZ0, hchild⟩ :=
    wide_corner_ancestry hω hη hD hC hV hD₂ hC₂ hV₂ hdis hPar hinner
      hwide hnd ht hDspan hb hK
  have hall : θ = 1 ∧ Δ = 1 ∧ ζ = 1 := by
    by_contra hn
    have hn' : θ ≠ 1 ∨ Δ ≠ 1 ∨ ζ ≠ 1 := by
      exact not_and_or.mp hn |>.imp_right not_and_or.mp
    obtain ⟨W, hW, hWq, hWE, hWdiv⟩ := hchild hn'
    have hrows := wide_source_row_count hω hη hD hC hV hD₂ hC₂ hdis hPar hinner hwide hnd
    rw [ht] at hrows
    have hND := (wide_source_factors hω hD hD₂ hdis ht hrows hDspan).2
    have he : 2 * t ≤ s := by
      have h := Nat.mul_le_mul hb (show t ≤ K - 1 by omega)
      exact h
    have hratio := wide_short_ratio hω hη hoω hoη hD hC hV hPar hinner hs hr hsr
      he (by omega) hND hB hZ hc hR hT
    obtain ⟨Q, hQ0, hQ, hQratio⟩ := cancel_wide_powers hη
      (mul_ne_zero (pow_ne_zero (s - 2 * t) hB0) (pow_ne_zero (s - t) hZ0)) hT0 hratio
    have hCspan' : span C = r + (a + span V) := by
      rw [hCspan]
      dsimp only [r]
      rw [Nat.mul_sub, mul_one]
      have h := Nat.mul_le_mul_left a (show 1 ≤ K by omega)
      rw [mul_one] at h
      omega
    have hwt := wide_quotient_weight hC hV hQ0 hθw hBw hZw hθ0 hB0 hZ0 hΓ hcorner
      hr hCspan' (by omega) he (hQ ▸ hT)
    let ξ := cellSchur (η.compose W)
    let G := rowComposite ω (b + 1)
    have hWc := hη.isConnectedSkew_compose hW
    have hξ : Prime ξ := (irreducible_cellSchur_connected hWc).prime
    have hGc : IsConnectedSkew G := (rowComposite_connected hω b.succPNat).1
    have hGspan : span ω.E < span G := by
      have he := hω.1.span_eq
      have hp := hω.period_pos
      have hp' : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hp.le
      have hspan := (rowComposite_connected hω b.succPNat).2
      change span G = (b + 1) * ω.period.toNat + ω.width at hspan
      have hm := Nat.mul_le_mul_right ω.period.toNat (show 2 ≤ b + 1 by omega)
      omega
    have not_dvd_larger {F : Diagram} (hF : IsConnectedSkew F)
        (hspan : span (η.compose W) < span F) :
        ¬ ξ ∣ cellSchur F := by
      intro hd
      have hassoc := hξ.irreducible.associated_of_dvd (irreducible_cellSchur_connected hF) hd
      have h := CornerGluing.MarkedInner.polynomialSpan_eq_of_associated
        (irreducible_cellSchur_connected hF).ne_zero hassoc
      change polynomialSpan (cellSchur (η.compose W)) = polynomialSpan (cellSchur F) at h
      rw [polynomialSpan_connected hWc, polynomialSpan_connected hF] at h
      omega
    let I : Ideal Lambda := Ideal.span ({ξ} : Set Lambda)
    let : I.IsPrime := (Ideal.span_singleton_prime hξ.ne_zero).mpr hξ
    let S := Lambda ⧸ I
    let L := FractionRing S
    let : CharZero S := charZero_of_injective_algebraMap (algebraMap ℚ S).injective
    let : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective S L)
    let lift : S →ₐ[ℚ] L :=
      { toRingHom := algebraMap S L
        commutes' := fun q => DFunLike.congr_fun (Subsingleton.elim
          ((algebraMap S L).comp (algebraMap ℚ S)) (algebraMap ℚ L)) q }
    let ev := lift.comp (Ideal.Quotient.mkₐ ℚ I)
    have hker (F : Lambda) : ev F = 0 ↔ ξ ∣ F := by
      change algebraMap S L (Ideal.Quotient.mk I F) = 0 ↔ _
      rw [← map_zero (algebraMap S L), (IsFractionRing.injective S L).eq_iff,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hunit (F : Lambda) (hFl : IsBelow η.period.toNat F) (hF0 : F ≠ 0) : ev F ≠ 0 := by
      intro hz
      let i : ℕ+ := ⟨span (η.compose W), by
        have hq := hη.period_pos
        omega⟩
      have hd := degreeOf_cellSchur_span hWc i rfl
      have hF := degreeOf_zero_of_supported hFl
        (show ¬ (i : ℕ) < η.period.toNat from not_lt.mpr hWq)
      obtain ⟨A, hA⟩ := (hker F).1 hz
      have hA0 : A ≠ 0 := fun h0 => hF0 (by rw [hA, h0, mul_zero])
      rw [hA, degreeOf_mul_eq hξ.ne_zero hA0, hd] at hF
      omega
    exact wide_exclude_at_child hω hη hV hW hinner hWdiv ev hunit ((hker ξ).2 dvd_rfl)
      (fun hz => not_dvd_larger hω.1.1 hWE ((hker _).1 hz)) hb hcop
      (fun hz => not_dvd_larger hGc (hWE.trans hGspan) ((hker _).1 hz)) hwt hQratio
  obtain ⟨hθ, hΔ, hζ⟩ := hall
  rw [hθ, hζ, mul_one] at hΓ
  rw [hθ, hΔ, hζ, one_pow, one_pow, mul_one, mul_one, mul_one] at hcorner
  exact ProbeResidueReduction.narrow_uniform_of_corner_one hV
    (n := 0) (by simpa only [pow_zero, mul_one] using hcorner) hΓ.symm

/-- The wide residue reduction on the actual supplied charts and source section grid.
No corner ancestry or short quotient is a hypothesis. -/
theorem wide_inventory {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hwide : η.period.toNat ≤ ω.width) (hnd : ¬ η.period ∣ ω.period)
    {a b K : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hG : SectionGrid B P) (hm : B.m = 1) (hBa : B.a = b)
    (ht : (CornerGluing.diagramInterior D).card = B.t) (hK : B.t + 1 ≤ K)
    (hTot : ∑ i ∈ range (B.t + 1), B.k i = K)
    (hDspan : span D = 1 + b * K) (hCspan : span C = span V + a * K)
    (hclock : b * ω.period.toNat = a * η.period.toNat) :
    Plan.IsRibbon V ∧ corner C = cellSchur V ^ B.t := by
  have hrows := wide_source_row_count hω hη hD hC hV hD₂ hC₂ hdis hPar hinner hwide hnd
  rw [ht] at hrows
  have hH : OutsideDeterminant.HeightTwo P.profile := by
    apply heightTwo_of_board_components P
    intro Z hZ
    obtain ⟨x, rfl⟩ := card_eq_one.mp (hdis Z hZ)
    exact ⟨isConnectedSkew_singleton x, by simp [span, contents]⟩
  obtain ⟨c, hc, hR⟩ := original_source_row_quotient hω B P hH hG hm (by rwa [hBa]) hrows
  rw [shift_eq_of_total B hTot, hBa] at hR
  exact wide_inventory_of_row_quotient hω hη hoω hoη hD hC hV hD₂ hC₂ hV₂ hPar hinner
    hdis hwide hnd ha hb hcop hK B.t_pos ht hDspan hCspan hclock hc hR

end SkewPeriodComparison.OrdinaryWideResidue

