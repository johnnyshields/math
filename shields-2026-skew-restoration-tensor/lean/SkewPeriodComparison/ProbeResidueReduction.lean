-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeResidueReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeResidueReduction.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeResidueReduction.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CandidateHighQuotient
import SkewPeriodComparison.RowCollapse
import SkewPeriodComparison.RationalDegree
import SkewMarkedFactor.TwoRowFormulas
import CornerGluing.CofactorAssembly
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Residue reduction in the supplied ordinary gauges

The corner and short-ray identities of `prop:oo-residue-reduction` use the original ordinary
multipliers. In the narrow-width branch the source mark and hat are below the fine period;
only the middle factor is carried into the high part of the comparison.
-/

noncomputable section

namespace SkewPeriodComparison
namespace ProbeResidueReduction

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open SkewCornerDescent.Matrix (polynomialSpan)

/-- A cleared proportionality whose two multipliers are nonzero and below the fine period. -/
def LowRatio (q : ℕ) (X Y : Lambda) : Prop :=
  ∃ A B : Lambda, IsBelow q A ∧ IsBelow q B ∧ A ≠ 0 ∧ B ≠ 0 ∧ A * X = B * Y

/-- The original weighted parent derivative retains the signed multiplier and the complete
normalizer. This law requires no positivity of the ordinary phase. -/
theorem weighted_parent_original {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : 1 ≤ k) :
    fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) =
      ooChi η ^ k * compositionMap η (mixedOp (η.period : ℚ) (ordTheta η : ℚ) k (cellSchur D)) := by
  have h := oo_weighted_covariance hη ho hk (cellSchur D)
  rw [compositionMap_cellSchur hη hD, Derivation.leibniz,
    vKilled_fullNormalizer hη D k hk] at h
  simpa only [smul_eq_mul, mul_zero, add_zero] using h

/-- The exact cleared pullback of the original short derivative in the two supplied gauges.
The complete signed `χ` and `fullNormalizer` factors remain unchanged. No uniform inventory
hypothesis or sign chosen after the comparison is used. -/
theorem original_short_cross_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {D C V : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) {s r t : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hclock : s * ω.period.toNat = r * η.period.toNat)
    {R T : Lambda}
    (hR : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hT : mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C) = cellSchur V ^ t * T) :
    (fullNormalizer ω D * ooChi η ^ r * fullNormalizer η V ^ t) * compositionMap η T =
      (fullNormalizer η C * ooChi ω ^ s) * compositionMap ω R := by
  let F := cellSchur ω.E
  let X := wDeriv (s * ω.period.toNat) (cellSchur (ω.compose D))
  have hx₁ : fullNormalizer ω D * X = ooChi ω ^ s * (F ^ t * compositionMap ω R) := by
    dsimp only [X, F]
    rw [weighted_parent_original hω hoω hD hs, hR, map_mul, map_pow, compositionMap_X_one]
  have hx₂ : fullNormalizer η C * X =
      ooChi η ^ r * ((fullNormalizer η V * F) ^ t * compositionMap η T) := by
    dsimp only [X, F]
    rw [hclock, hparent, weighted_parent_original hη hoη hC hr, hT, map_mul, map_pow,
      compositionMap_cellSchur hη hV, hinner]
  have hf : F ≠ 0 := (irreducible_cellSchur_connected hω.1.1).ne_zero
  apply mul_right_cancel₀ (pow_ne_zero t hf)
  rw [mul_pow] at hx₂
  calc
    _ = fullNormalizer ω D * (fullNormalizer η C * X) := by rw [hx₂]; ring
    _ = fullNormalizer η C * (fullNormalizer ω D * X) := by ring
    _ = _ := by rw [hx₁]; ring

private abbrev components (D : Diagram) := CornerGluing.edgeComponents (CornerGluing.diagramInterior D)

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)

private abbrev theta (ω : MarkedInner) (hω : ω.IsLegal) : Lambda :=
  (toCornerMark ω).normalTheta (toCornerMark_isLegal hω)

private abbrev transferFactor (η : MarkedInner) (hη : η.IsLegal) (D : Diagram) : Lambda :=
  (toCornerMark η).transportScalar (toCornerMark_isLegal hη) D

private def childNormalizers (η : MarkedInner) (D : Diagram) : Lambda :=
  ∏ Z ∈ components D, fullNormalizer η Z

private lemma childNormalizers_low {η : MarkedInner} (hη : η.IsLegal) (D : Diagram) :
    IsBelow η.period.toNat (childNormalizers η D) :=
  Subalgebra.prod_mem _ fun Z _ => fullNormalizer_mem_supported hη Z

private lemma childNormalizers_ne_zero {η : MarkedInner} (hη : η.IsLegal) (D : Diagram) :
    childNormalizers η D ≠ 0 :=
  prod_ne_zero_iff.mpr fun Z _ => SkewRibbonPeriod.fullNormalizer_ne_zero hη Z

private lemma transferFactor_low {η : MarkedInner} (hη : η.IsLegal) (D : Diagram) :
    IsBelow η.period.toNat (transferFactor η hη D) := by
  apply isBelow_of_polynomialSpan_lt
  have h := (toCornerMark_isLegal hη).transportScalar_span_lt D
  rw [toCornerMark_period] at h
  exact_mod_cast (show ((SkewCornerDescent.Matrix.polynomialSpan (transferFactor η hη D) : ℕ) : ℤ)
    < (η.period.toNat : ℤ) by simpa only [Int.toNat_of_nonneg hη.period_pos.le] using h)

private lemma transferFactor_ne_zero {η : MarkedInner} (hη : η.IsLegal) (D : Diagram) :
    transferFactor η hη D ≠ 0 := (toCornerMark_isLegal hη).transportScalar_ne_zero D

private lemma corner_product {D : Diagram} (hD : IsSkew D) :
    corner D = ∏ Z ∈ components D, cellSchur Z := by
  have hi := CornerGluing.IsSkew.interior hD
  change cellSchur (CornerGluing.diagramInterior D) = _
  rw [SkewRibbonPeriod.skewCellSchur_eq_corner hi, CornerGluing.cellSchur,
    ← Finset.prod_attach (components D)]
  refine prod_congr rfl fun Z _ => ?_
  have hZ := CornerGluing.isConnectedSkew_component hi Z.2
  rw [← CornerGluing.cellSchur_eq_connected hZ, ← SkewRibbonPeriod.skewCellSchur_eq_corner hZ.1]

private lemma transported_corner {η : MarkedInner} (hη : η.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card) :
    childNormalizers η D * corner (η.compose D) =
      transferFactor η hη D * compositionMap η (corner D) := by
  let h' := toCornerMark_isLegal hη
  have hc := h'.corner_transport hD hD₂
  rw [cornerCellSchur_eq, toCornerMark_compose, childProduct_eq h' hD.1] at hc
  change cellSchur (CornerGluing.diagramInterior (η.compose D)) =
    transferFactor η hη D * ∏ Z ∈ components D, cellSchur (η.compose Z) at hc
  have hp : compositionMap η (corner D) =
      childNormalizers η D * ∏ Z ∈ components D, cellSchur (η.compose Z) := by
    rw [corner_product hD.1, map_prod, childNormalizers, ← prod_mul_distrib]
    refine prod_congr rfl fun Z hZ => ?_
    exact compositionMap_cellSchur hη (CornerGluing.isConnectedSkew_component
      (CornerGluing.IsSkew.interior hD.1) hZ)
  rw [hp]
  change childNormalizers η D * cellSchur (CornerGluing.diagramInterior (η.compose D)) = _
  rw [hc]
  ring

private lemma theta_ne_zero {ω : MarkedInner} (hω : ω.IsLegal) : theta ω hω ≠ 0 :=
  (toCornerMark_isLegal hω).normal_factors_ne_zero.2.2.2

private lemma source_inner_corner {ω : MarkedInner} (hω : ω.IsLegal) :
    corner ω.E = theta ω hω * normalizerDiagonal ω := by
  have h := (toCornerMark_isLegal hω).interiorSchur_single_normalization
  rw [cornerCellSchur_eq, ← normalizerDiagonal_eq hω] at h
  exact h

private lemma source_narrow_factors {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hw : ω.width < η.period.toNat) :
    IsBelow η.period.toNat (normalizerRow ω) ∧ IsBelow η.period.toNat (normalizerColumn ω) ∧
      IsBelow η.period.toNat (theta ω hω) := by
  have h := toCornerMark_isLegal hω
  have hA := h.normal_mark_spans.1
  have hB := h.normal_mark_spans.2
  have hΘ := h.normalTheta_span_le
  change (SkewCornerDescent.Matrix.polynomialSpan (theta ω hω) : ℤ) ≤ _ at hΘ
  rw [toCornerMark_width] at hA hB hΘ
  rw [← normalizerRow_eq hω] at hA
  rw [← normalizerColumn_eq hω] at hB
  have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
  refine ⟨isBelow_of_polynomialSpan_lt ?_, isBelow_of_polynomialSpan_lt ?_,
    isBelow_of_polynomialSpan_lt ?_⟩ <;> omega

/-- The source middle factor has exactly the actual fine component-corner ancestry, up to
nonzero multipliers below the fine period. This is the first narrow corner comparison. -/
theorem narrow_middle_ancestry {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hw : ω.width < η.period.toNat) :
    LowRatio η.period.toNat (normalizerDiagonal ω) (compositionMap η (corner V)) := by
  have hc := transported_corner hη hV hV₂
  have hEq := interiorSchur_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hEq
  change corner (η.compose V) = corner ω.E at hEq
  rw [hEq, source_inner_corner hω, ← mul_assoc] at hc
  exact ⟨_, _, Subalgebra.mul_mem _ (childNormalizers_low hη V)
    (source_narrow_factors hω hη hw).2.2, transferFactor_low hη V,
    mul_ne_zero (childNormalizers_ne_zero hη V) (theta_ne_zero hω),
    transferFactor_ne_zero hη V, hc⟩

private lemma source_parent_corner {ω : MarkedInner} (hω : ω.IsLegal)
    {D : Diagram} (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card)
    (hdis : CornerGluing.HasDiscreteInterior D) {t : ℕ}
    (ht : (CornerGluing.diagramInterior D).card = t) :
    corner (ω.compose D) =
      (theta ω hω * normalizerRow ω ^ ((D.image Prod.fst).card - 1 - t) *
        normalizerColumn ω ^ ((D.image Prod.snd).card - 1 - t)) *
      normalizerDiagonal ω ^ (span D - t) * cellSchur ω.E ^ t := by
  let h' := toCornerMark_isLegal hω
  have hc := h'.corner_transport hD hD₂
  rw [cornerCellSchur_eq, toCornerMark_compose] at hc
  have hd := h'.discrete_child_product hD hdis
  rw [cornerCellSchur_eq, ht] at hd
  change cellSchur (CornerGluing.diagramInterior (ω.compose D)) = _
  rw [hc, hd]
  unfold CornerGluing.MarkedInner.transportScalar
  obtain ⟨hr, hcol, hsp⟩ := discrete_interior_counts hD hdis
  rw [ht] at hr hcol hsp
  rw [hr, hcol, hsp, ← normalizerRow_eq hω, ← normalizerColumn_eq hω,
    ← normalizerDiagonal_eq hω] <;> rfl

private lemma coefficient_one_minimum_pow_exists {P : Lambda}
    (h : ∃ j, coefficientOneMinimum P j) (n : ℕ) :
    ∃ j, coefficientOneMinimum (P ^ n) j := by
  obtain ⟨j, hj⟩ := h
  induction n with
  | zero => exact ⟨0, by simpa only [pow_zero] using coefficient_one_minimum_one⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + j, by rw [pow_succ]; exact coefficient_one_minimum_mul hk hj⟩

private lemma low_ratio_descends {η : MarkedInner} (hη : η.IsLegal) {P Q : Lambda}
    (h : LowRatio η.period.toNat (compositionMap η P) (compositionMap η Q)) :
    ∃ c : ℚ, c ≠ 0 ∧ P = c • Q := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  obtain ⟨c, d, -, -, -, -, -, hΦ⟩ := compositionMap_primitive_form hη
  obtain ⟨hd, ho⟩ := freshPivotCoefficient hη
  have hX (i : ℕ+) : compositionMap η (X i) =
      c i * X (pv (periodPNat η hη) η.width i) + d i := by
    rw [hΦ, aeval_X]
  simp_rw [hX] at hd ho
  rw [hΦ P, hΦ Q] at he
  have hb : B ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη} := hB
  have ha : A ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη} := hA
  obtain ⟨z, hz, hZ⟩ := scalar_of_normalizersK hd ho hb ha hB0 hA0 he
  exact ⟨z, hz, by rw [MvPolynomial.smul_eq_C_mul]; exact hZ⟩

/-- The second narrow corner comparison, including every actual fine child and its
multiplicity. Triangular cancellation descends a cleared low relation, and coefficient-one
normalization removes the scalar; it does not identify any component word. -/
theorem narrow_candidate_corner {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    {t : ℕ} (ht : (CornerGluing.diagramInterior D).card = t)
    (hw : ω.width < η.period.toNat) :
    corner C = cellSchur V ^ t * corner V ^ (span D - t) := by
  let g := cellSchur V
  let Γ := corner V
  let Z := normalizerDiagonal ω
  let f := cellSchur ω.E
  let n := span D - t
  let L := theta ω hω * normalizerRow ω ^ ((D.image Prod.fst).card - 1 - t) *
    normalizerColumn ω ^ ((D.image Prod.snd).card - 1 - t)
  let NV := fullNormalizer η V
  let NC := childNormalizers η C
  let LC := transferFactor η hη C
  let Φ := compositionMap η
  obtain ⟨A, B, hAl, hBl, hA0, hB0, hZ⟩ := narrow_middle_ancestry hω hη hV hV₂ hinner hw
  change A * Z = B * Φ Γ at hZ
  obtain ⟨hωA, hωB, hΘ⟩ := source_narrow_factors hω hη hw
  have hL : IsBelow η.period.toNat L := (hΘ.mul (hωA.pow _)).mul (hωB.pow _)
  obtain ⟨hωA0, hωB0, -⟩ := normalizers_ne_zero hω.readoutLegal
  have hL0 : L ≠ 0 := mul_ne_zero (mul_ne_zero (theta_ne_zero hω) (pow_ne_zero _ hωA0))
    (pow_ne_zero _ hωB0)
  have hEq := interiorSchur_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (hη.isConnectedSkew_compose hC) hparent
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hEq
  change corner (ω.compose D) = corner (η.compose C) at hEq
  have hS : corner (ω.compose D) = L * Z ^ n * f ^ t := source_parent_corner hω hD hD₂ hdis ht
  have hc : NC * (L * Z ^ n * f ^ t) = LC * Φ (corner C) := by
    rw [← hS, hEq]
    exact transported_corner hη hC hC₂
  have hg : Φ g = NV * f := by
    change compositionMap η (cellSchur V) = _
    rw [compositionMap_cellSchur hη hV, hinner]
  have hcl : LowRatio η.period.toNat (Φ (corner C)) (Φ (g ^ t * Γ ^ n)) := by
    refine ⟨A ^ n * NV ^ t * LC, NC * L * B ^ n, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((hAl.pow _).mul
        ((show IsBelow η.period.toNat NV from fullNormalizer_mem_supported hη V).pow _)).mul
        (transferFactor_low hη C)
    · exact ((childNormalizers_low hη C).mul hL).mul (hBl.pow _)
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA0)
        (pow_ne_zero _ (SkewRibbonPeriod.fullNormalizer_ne_zero hη V)))
        (transferFactor_ne_zero hη C)
    · exact mul_ne_zero (mul_ne_zero (childNormalizers_ne_zero hη C) hL0) (pow_ne_zero _ hB0)
    · rw [map_mul, map_pow, map_pow, hg]
      calc
        _ = (A ^ n * NV ^ t) * (LC * Φ (corner C)) := by ring
        _ = (A ^ n * NV ^ t) * (NC * (L * Z ^ n * f ^ t)) := by rw [hc]
        _ = NC * L * ((A * Z) ^ n) * (NV * f) ^ t := by rw [mul_pow, mul_pow]; ring
        _ = _ := by rw [hZ, mul_pow]; ring
  obtain ⟨c, hc0, heq⟩ := low_ratio_descends hη hcl
  have hi := CornerGluing.IsSkew.interior hV.1
  have hPInt : IntegralPolynomial (g ^ t * Γ ^ n) :=
    (((isPrimitiveIntegral_cellSchur hV.1).pow t).mul
      ((isPrimitiveIntegral_cellSchur hi).pow n)).1
  obtain ⟨i, hi'⟩ := coefficient_one_minimum_pow_exists
    ⟨_, coefficient_one_minimum_cell_schur hV.1⟩ t
  obtain ⟨j, hj'⟩ := coefficient_one_minimum_pow_exists
    ⟨_, coefficient_one_minimum_cell_schur hi⟩ n
  have hp := coefficient_one_minimum_mul hi' hj'
  have hnew := primitive_smul_of_coefficient_one hPInt hp.1 hp.2 c hc0
  have hold := primitive_cellSchur_scalar (CornerGluing.IsSkew.interior hC.1) 1 one_ne_zero
  rw [one_smul] at hold
  change primitive (corner C) = corner C at hold
  exact hold.symm.trans ((congrArg primitive heq).trans hnew)

/-- The narrow short prefactor after cancelling exactly `Z^t` and applying the first corner
comparison. Neither quotient is replaced by a diagram or a positive-phase ray. -/
theorem narrow_high_ratio {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {D C V : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hV₂ : 2 ≤ V.card) (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hw : ω.width < η.period.toNat)
    {s r t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hclock : s * ω.period.toNat = r * η.period.toNat)
    (ht : (CornerGluing.diagramInterior D).card = t) (hst : t ≤ s)
    {R T : Lambda}
    (hR : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hT : mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C) = cellSchur V ^ t * T) :
    LowRatio η.period.toNat (compositionMap η T)
      ((compositionMap η (corner V)) ^ (s - t) * compositionMap ω R) := by
  let Z := normalizerDiagonal ω
  let E := compositionMap η (corner V)
  let Aω := normalizerRow ω
  let Bω := normalizerColumn ω
  let L := (-1 : Lambda) ^ signExponent ω D *
    (Aω ^ (D.card - numRows D) * Bω ^ (D.card - numCols D))
  let W := L * ooChi η ^ r * fullNormalizer η V ^ t
  have hDc := CornerGluing.card_eq_span_add_interior hD.1
  change D.card = span D + (CornerGluing.diagramInterior D).card at hDc
  have hd : D.card - span D = t := by omega
  have hND : fullNormalizer ω D = L * Z ^ t := by
    unfold fullNormalizer normalizationFactor
    rw [hd]
    dsimp only [L, Z, Aω, Bω]
    ring
  obtain ⟨ε, hε, hχ⟩ := (weightedCov_ordinary hω hoω).1
  change ooChi ω = ε * (Aω * Bω * Z) at hχ
  let H := fullNormalizer η C * (ε ^ s * (Aω ^ s * Bω ^ s))
  obtain ⟨hA, hB, -⟩ := source_narrow_factors hω hη hw
  obtain ⟨hA0, hB0, hZ0⟩ := normalizers_ne_zero hω.readoutLegal
  have hSign : IsBelow η.period.toNat ((-1 : Lambda) ^ signExponent ω D) :=
    (IsSign.neg_one.pow _).mem_supported' _
  have hχlow : IsBelow η.period.toNat (ooChi η) :=
    (weightedCov_ordinary hη hoη).mem_supported hη
  have hVlow : IsBelow η.period.toNat (fullNormalizer η V) := fullNormalizer_mem_supported hη V
  have hClow : IsBelow η.period.toNat (fullNormalizer η C) := fullNormalizer_mem_supported hη C
  have hW : IsBelow η.period.toNat W :=
    ((hSign.mul ((hA.pow _).mul (hB.pow _))).mul (hχlow.pow _)).mul (hVlow.pow _)
  have hW0 : W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0)))
      (pow_ne_zero _ ((weightedCov_ordinary hη hoη).ne_zero hη)))
      (pow_ne_zero _ (SkewRibbonPeriod.fullNormalizer_ne_zero hη V))
  have hEps : IsBelow η.period.toNat ε := hε.mem_supported' _
  have hH : IsBelow η.period.toNat H :=
    hClow.mul ((hEps.pow _).mul ((hA.pow _).mul (hB.pow _)))
  have hH0 : H ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη C)
    (mul_ne_zero (pow_ne_zero _ hε.ne_zero') (mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0)))
  have hCross := original_short_cross_identity hω hη hoω hoη hD hC hV hparent hinner
    hs hr hclock hR hT
  have hχs : ooChi ω ^ s = (ε ^ s * (Aω ^ s * Bω ^ s)) * Z ^ s := by
    rw [hχ]
    simp only [mul_pow]
    ring
  rw [hND, hχs] at hCross
  have hz : Z ^ s = Z ^ t * Z ^ (s - t) := by
    rw [← pow_add, Nat.add_sub_cancel' hst]
  rw [hz] at hCross
  have h' : W * compositionMap η T = H * (Z ^ (s - t) * compositionMap ω R) := by
    apply mul_left_cancel₀ (pow_ne_zero t hZ0)
    dsimp only [W, H]
    linear_combination hCross
  obtain ⟨A, B, hAl, hBl, hAl0, hBl0, hratio⟩ := narrow_middle_ancestry hω hη hV hV₂ hinner hw
  change A * Z = B * E at hratio
  refine ⟨A ^ (s - t) * W, H * B ^ (s - t), (hAl.pow _).mul hW, hH.mul (hBl.pow _),
    mul_ne_zero (pow_ne_zero _ hAl0) hW0, mul_ne_zero hH0 (pow_ne_zero _ hBl0), ?_⟩
  calc
    _ = A ^ (s - t) * (W * compositionMap η T) := by ring
    _ = H * (A * Z) ^ (s - t) * compositionMap ω R := by rw [h', mul_pow]; ring
    _ = _ := by rw [hratio, mul_pow]; ring

private theorem not_dvd_of_low_degree {P A : Lambda} (j : ℕ+)
    (hP : P.degreeOf j = 1) (hA : A.degreeOf j = 0) (hA0 : A ≠ 0) : ¬ P ∣ A := by
  rintro ⟨Q, hQ⟩
  have hp : P ≠ 0 := by intro he; simp [he] at hP
  have hq : Q ≠ 0 := by intro he; exact hA0 (by simp [hQ, he])
  rw [hQ, degreeOf_mul_eq hp hq, hP] at hA
  omega

private theorem prime_pow_cancel {P A B : Lambda} (hP : Prime P) (hA : ¬ P ∣ A)
    (k : ℕ) : P ^ k ∣ A * B → P ^ k ∣ B := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    intro h
    have hd : P ∣ B := (hP.dvd_or_dvd
      ((dvd_pow_self P (Nat.succ_ne_zero k)).trans h)).resolve_left hA
    obtain ⟨U, rfl⟩ := hd
    rw [pow_succ', mul_left_comm A P] at h
    rw [pow_succ', mul_dvd_mul_iff_left hP.ne_zero]
    exact ih ((mul_dvd_mul_iff_left hP.ne_zero).1 h)

/-- In the supplied gauges, the candidate short quotient has exact order zero at the
inherited component. Its existence follows from the source quotient and the fixed maps. -/
theorem original_candidate_short_quotient {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {s r t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hclock : s * ω.period.toNat = r * η.period.toNat)
    {R : Lambda}
    (hR : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hRnot : ¬ X 1 ∣ R) :
    ∃ T : Lambda, T ≠ 0 ∧ ¬ cellSchur V ∣ T ∧ IntegralPolynomial T ∧
      mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C) = cellSchur V ^ t * T := by
  let f := cellSchur ω.E
  let g := cellSchur V
  let F := mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C)
  let U := fullNormalizer ω D * ooChi η ^ r
  let W := fullNormalizer η C * ooChi ω ^ s
  let ν := fullNormalizer η V
  have hp : Prime f := (irreducible_cellSchur_connected hω.1.1).prime
  have hΦg : compositionMap η g = ν * f := by
    change compositionMap η (cellSchur V) = _
    rw [compositionMap_cellSchur hη hV, hinner]
  have hΦx : compositionMap ω (X 1) = (1 : Lambda) * f := by
    rw [compositionMap_X_one, one_mul]
  have hΦR : ¬ f ∣ compositionMap ω R := by
    intro h
    exact hRnot (by
      simpa only [pow_one] using
        (pow_dvd_compositionMap_iff hω one_ne_zero (Subalgebra.one_mem _) hΦx 1).1
          (by simpa only [pow_one] using h))
  have hcross : U * compositionMap η F = W * (f ^ t * compositionMap ω R) := by
    have hx := weighted_parent_original hω hoω hD hs
    rw [hR, map_mul, map_pow, compositionMap_X_one, hclock, hparent] at hx
    have hy := weighted_parent_original hη hoη hC hr
    dsimp only [U, W, F, f]
    calc
      _ = fullNormalizer ω D * (ooChi η ^ r *
          compositionMap η (mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C))) := by ring
      _ = fullNormalizer η C * (ooChi ω ^ s *
          (cellSchur ω.E ^ t * compositionMap ω R)) := by rw [← hy, ← hx]; ring
      _ = _ := by ring
  have hLω : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hLη : span ω.E = span V * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hV hη
    rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner,
      ← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  let L : ℕ+ := ⟨span ω.E, Finset.card_pos.mpr (hω.1.1.2.1.image content)⟩
  have hL : degreeOf L f = 1 := degreeOf_cellSchur_span hω.1.1 L rfl
  have hwL : ω.period.toNat ≤ (L : ℕ) := by
    change ω.period.toNat ≤ span ω.E
    rw [hLω]
    omega
  have heL : η.period.toNat ≤ (L : ℕ) := by
    have hm : 1 ≤ span V := Finset.card_pos.mpr (hV.2.1.image content)
    have h := Nat.mul_le_mul_right η.period.toNat hm
    change η.period.toNat ≤ span ω.E
    rw [hLη]
    omega
  have hLift {q : ℕ} {B : Lambda} (hq : q ≤ (L : ℕ)) (hB : IsBelow q B) :
      IsBelow (L : ℕ) B := supported_mono (fun _ h => lt_of_lt_of_le h hq) hB
  have hU : IsBelow (L : ℕ) U := (hLift hwL (fullNormalizer_mem_supported hω D)).mul
    ((hLift heL ((weightedCov_ordinary hη hoη).mem_supported hη)).pow _)
  have hW : IsBelow (L : ℕ) W := (hLift heL (fullNormalizer_mem_supported hη C)).mul
    ((hLift hwL ((weightedCov_ordinary hω hoω).mem_supported hω)).pow _)
  have hU0 : U ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
    (pow_ne_zero _ ((weightedCov_ordinary hη hoη).ne_zero hη))
  have hW0 : W ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη C)
    (pow_ne_zero _ ((weightedCov_ordinary hω hoω).ne_zero hω))
  have hUn : ¬ f ∣ U := not_dvd_of_low_degree L hL
    (degreeOf_zero_of_supported hU (by simp)) hU0
  have hWn : ¬ f ∣ W := not_dvd_of_low_degree L hL
    (degreeOf_zero_of_supported hW (by simp)) hW0
  have hexact : f ^ t ∣ compositionMap η F ∧ ¬ f ^ (t + 1) ∣ compositionMap η F := by
    constructor
    · apply prime_pow_cancel hp hUn
      rw [hcross, mul_left_comm]
      exact dvd_mul_right _ _
    · intro h
      have h' : f ^ (t + 1) ∣ W * (f ^ t * compositionMap ω R) :=
        hcross ▸ dvd_mul_of_dvd_right h U
      have h'' := prime_pow_cancel hp hWn _ h'
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero t hp.ne_zero)] at h''
      exact hΦR h''
  have htransfer (j : ℕ) : f ^ j ∣ compositionMap η F ↔ g ^ j ∣ F :=
    pow_dvd_compositionMap_iff hη (SkewRibbonPeriod.fullNormalizer_ne_zero hη V)
      (fullNormalizer_mem_supported hη V) hΦg j
  obtain ⟨T, hT⟩ := (htransfer t).1 hexact.1
  have hTn : ¬ g ∣ T := by
    intro h
    apply hexact.2
    apply (htransfer (t + 1)).2
    rw [hT, pow_succ]
    exact mul_dvd_mul_left _ h
  have hT0 : T ≠ 0 := fun h => hTn (h.symm ▸ dvd_zero g)
  have hInt : IntegralPolynomial F := by
    have h := isInt_of_integral (integral_polynomial_cell_schur hC.1)
    have hw := (isInt_weightDer (s := r) h).smul_int η.period
    have hh := (isInt_hallDer (s := r) h).smul_int (ordTheta η)
    rw [← wDeriv_eq_weightDer hr] at hw
    rw [← pDeriv_eq_hallDer r] at hh
    simpa only [IntegralPolynomial, F, mixedOp, Derivation.add_apply, Derivation.smul_apply]
      using (hw.add hh).coeff
  refine ⟨T, hT0, hTn, ?_, hT⟩
  apply integral_of_mul_primitive ((isPrimitiveIntegral_cellSchur hV.1).pow t)
  rw [← hT]
  exact hInt

/-- A nontrivial narrow ancestor supplies an actual transported connected child. Its prime
divides the source middle factor, but it does not divide the common inner Schur function. -/
theorem narrow_residue_prime {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card) (hu : 0 < η.width)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hw : ω.width < η.period.toNat) (hΓ : corner V ≠ 1) :
    ∃ W ∈ components V,
      IsConnectedSkew (η.compose W) ∧ η.period.toNat < span (η.compose W) ∧
      span (η.compose W) < span ω.E ∧
      cellSchur (η.compose W) ∣ normalizerDiagonal ω ∧
      ¬ cellSchur (η.compose W) ∣ cellSchur ω.E := by
  have hI : (CornerGluing.diagramInterior V).Nonempty := by
    by_contra hn
    apply hΓ
    change cellSchur (CornerGluing.diagramInterior V) = 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, SkewGluing.cellSchur_empty]
  obtain ⟨x, hx⟩ := hI
  have hux : x ∈ (components V).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]
    exact hx
  obtain ⟨W, hW, -⟩ := Finset.mem_biUnion.mp hux
  have hwc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hW
  have hcomp := hη.isConnectedSkew_compose hwc
  have hwp : 0 < span W := Finset.card_pos.mpr (hwc.2.1.image content)
  have hwv : span W < span V := by
    have hle := Finset.single_le_sum (f := fun Z => CornerGluing.span Z)
      (fun Z _ => Nat.zero_le _) hW
    have hb := CornerGluing.interior_component_spans_le hV hV₂
    change span W ≤ ∑ Z ∈ components V, span Z at hle
    change (∑ Z ∈ components V, span Z) + 2 ≤ span V at hb
    omega
  have hspan (S : Diagram) (hS : IsConnectedSkew S) :
      span (η.compose S) = span S * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hS hη
    rw [← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hql : η.period.toNat < span (η.compose W) := by
    rw [hspan W hwc]
    have h := Nat.mul_le_mul_right η.period.toNat (show 1 ≤ span W by omega)
    simp only [one_mul] at h
    omega
  have hwl : span (η.compose W) < span ω.E := by
    rw [← span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner,
      hspan W hwc, hspan V hV]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hwv hq) _
  let ξ := cellSchur (η.compose W)
  have hp : Prime ξ := (irreducible_cellSchur_connected hcomp).prime
  have hξ : ξ ∣ compositionMap η (corner V) := by
    rw [corner_product hV.1, map_prod]
    apply dvd_trans _ (dvd_prod_of_mem (fun Z => compositionMap η (cellSchur Z)) hW)
    rw [compositionMap_cellSchur hη hwc]
    exact dvd_mul_left _ _
  obtain ⟨A, B, hA, _, hA0, _, hEq⟩ := narrow_middle_ancestry hω hη hV hV₂ hinner hw
  let j : ℕ+ := ⟨span (η.compose W), lt_trans hq hql⟩
  have hdeg : ξ.degreeOf j = 1 := degreeOf_cellSchur_span hcomp j rfl
  have hdiv : ξ ∣ normalizerDiagonal ω := by
    have h := dvd_mul_of_dvd_right hξ B
    rw [← hEq] at h
    exact (hp.dvd_or_dvd h).resolve_left
      (not_dvd_of_low_degree j hdeg
        (degreeOf_zero_of_supported hA
          (show ¬ (j : ℕ) < η.period.toNat from not_lt.mpr hql.le)) hA0)
  refine ⟨W, hW, hcomp, hql, hwl, hdiv, ?_⟩
  intro hf
  obtain ⟨u, he⟩ := hp.irreducible.associated_of_dvd (irreducible_cellSchur_connected hω.1.1) hf
  obtain ⟨c, hc, huC⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  let L : ℕ+ := ⟨span ω.E, lt_trans (lt_trans hq hql) hwl⟩
  have hfL : (cellSchur ω.E).degreeOf L = 1 := degreeOf_cellSchur_span hω.1.1 L rfl
  rw [← he, huC, degreeOf_mul_eq hp.ne_zero (by simpa using hc.ne_zero),
    degreeOf_cellSchur_gt hcomp.1 L hwl, degreeOf_C] at hfL
  omega

/-- Once the residue obstruction rules out a nontrivial narrow ancestor, the inherited outer
is a ribbon and the candidate corner is the required pure power. -/
theorem narrow_uniform_of_corner_one {V C : Diagram} (hV : IsConnectedSkew V)
    {n t : ℕ} (hcorner : corner C = cellSchur V ^ t * corner V ^ n)
    (hΓ : corner V = 1) : Plan.IsRibbon V ∧ corner C = cellSchur V ^ t := by
  have hW := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  change (corner V).IsWeightedHomogeneous degWeight (CornerGluing.diagramInterior V).card at hW
  rw [hΓ] at hW
  have hsize := hW.inj_right (one_ne_zero : (1 : Lambda) ≠ 0)
    (isWeightedHomogeneous_one ℚ (degWeight : ℕ+ → ℕ))
  have hc := CornerGluing.card_eq_span_add_interior hV.1
  change V.card = span V + (CornerGluing.diagramInterior V).card at hc
  exact ⟨⟨hV, by omega⟩, by simpa only [hΓ, one_pow, mul_one] using hcorner⟩

/-- The apparent high denominator divides before taking a residue. Triangular reflection
removes the low prefactor and makes the candidate quotient an actual polynomial. -/
theorem cancel_narrow_ancestor {ω η : MarkedInner} (hη : η.IsLegal) {V : Diagram}
    (hV : IsConnectedSkew V) {R T : Lambda} (hT0 : T ≠ 0) (e : ℕ)
    (h : LowRatio η.period.toNat (compositionMap η T)
      ((compositionMap η (corner V)) ^ e * compositionMap ω R)) :
    ∃ P : Lambda, P ≠ 0 ∧ T = corner V ^ e * P ∧
      LowRatio η.period.toNat (compositionMap η P) (compositionMap ω R) := by
  obtain ⟨A, B, hA, hB, hA0, hB0, hEq⟩ := h
  have hdiv : compositionMap η (corner V ^ e) ∣ A * compositionMap η T := by
    rw [hEq, map_pow, mul_left_comm]
    exact dvd_mul_right _ _
  obtain ⟨P, hP⟩ := dvd_of_image_dvd hη hT0 hA0 (degreeOf_pv_eq_zero_of_low hη hA) hdiv
  have hP0 : P ≠ 0 := by intro h0; exact hT0 (by simp [hP, h0])
  have hΓ0 : corner V ≠ 0 := by
    rw [corner_product hV.1]
    exact prod_ne_zero_iff.mpr fun Z hZ => (irreducible_cellSchur_connected
      (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hZ)).ne_zero
  have hΦ0 : compositionMap η (corner V) ≠ 0 := fun he =>
    hΓ0 (compositionMap_injective hη (he.trans (map_zero _).symm))
  refine ⟨P, hP0, hP, A, B, hA, hB, hA0, hB0, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero e hΦ0)
  rw [hP, map_mul, map_pow] at hEq
  simpa only [mul_left_comm] using hEq

/-- The candidate corner inventory determines the homogeneous weight after exact high
division. The difference with `g^(b+1)` is the signed residual weight `a - b*span V`. -/
theorem narrow_candidate_residue_weight {η : MarkedInner} {C V : Diagram}
    (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    {a b n e t r : ℕ} (hr : 1 ≤ r) (hn : n = e + (b + 1))
    (hspan : span C = r + (a + span V))
    (hcorner : corner C = cellSchur V ^ t * corner V ^ n)
    {P : Lambda} (hP0 : P ≠ 0)
    (hP : mixedOp (η.period : ℚ) (ordTheta η : ℚ) r (cellSchur C) =
      cellSchur V ^ t * (corner V ^ e * P)) :
    P.IsWeightedHomogeneous degWeight
      (a + span V + (b + 1) * (CornerGluing.diagramInterior V).card) := by
  let g := cellSchur V
  let Γ := corner V
  let d := (CornerGluing.diagramInterior V).card
  have hg := isWeightedHomogeneous_cellSchur hV.1
  have hΓ : Γ.IsWeightedHomogeneous degWeight d :=
    isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  have hg0 : g ≠ 0 := (irreducible_cellSchur_connected hV).ne_zero
  have hΓ0 : Γ ≠ 0 := by
    change corner V ≠ 0
    rw [corner_product hV.1]
    exact prod_ne_zero_iff.mpr fun Z hZ => (irreducible_cellSchur_connected
      (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hZ)).ne_zero
  have hc := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hC.1)
  change (corner C).IsWeightedHomogeneous degWeight (CornerGluing.diagramInterior C).card at hc
  rw [hcorner] at hc
  have hcard := hc.inj_right (mul_ne_zero (pow_ne_zero t hg0) (pow_ne_zero n hΓ0))
    ((hg.pow t).mul (hΓ.pow n))
  simp only [Nat.nsmul_eq_mul] at hcard
  have hCcard := CornerGluing.card_eq_span_add_interior hC.1
  change C.card = span C + (CornerGluing.diagramInterior C).card at hCcard
  have hnum := (mixedOp_homogeneous (η.period : ℚ) (ordTheta η : ℚ) hr
    (isWeightedHomogeneous_cellSchur hC.1)).1
  rw [hP] at hnum
  have hfactor0 := mul_ne_zero (pow_ne_zero t hg0) (pow_ne_zero e hΓ0)
  rw [← mul_assoc] at hnum
  obtain ⟨k, hk⟩ := exists_isWeightedHomogeneous_of_mul hP0 hfactor0 (by
    rw [mul_comm]; exact hnum)
  have hwt := (((hg.pow t).mul (hΓ.pow e)).mul hk).inj_right
    (mul_ne_zero hfactor0 hP0) hnum
  simp only [Nat.nsmul_eq_mul] at hwt
  have heq : k = a + span V + (b + 1) * d := by
    rw [hCcard, hspan, hcard, hn, Nat.add_mul] at hwt
    omega
  rwa [heq] at hk

/-- The actual two-row composition identity gives the row-product recurrence modulo the
source middle factor. The outer has overlap two, so its interior is nonempty. -/
theorem source_middle_dvd_row_difference {ω : MarkedInner} (hω : ω.IsLegal)
    (i j : ℕ+) (hi : 2 ≤ (i : ℕ)) (hj : 2 ≤ (j : ℕ)) :
    normalizerDiagonal ω ∣
      compositionMap ω (X i) * compositionMap ω (X j) -
        cellSchur ω.E * compositionMap ω
          (X (⟨(i : ℕ) + (j : ℕ) - 1, by omega⟩ : ℕ+)) := by
  let k : ℕ+ := ⟨(i : ℕ) + (j : ℕ) - 1, by omega⟩
  let S : TwoRowParameters :=
    { x := i
      y := j
      d := 1
      w := 0
      x_bound := by omega
      y_bound := by omega }
  let D := twoRowInner S
  have hD : IsConnectedSkew D := twoRowInner_connected S
  have htop : (i : ℤ) + (j : ℤ) - 1 = (k : ℤ) := by
    change (i : ℤ) + (j : ℤ) - 1 = (((i : ℕ) + (j : ℕ) - 1 : ℕ) : ℤ)
    omega
  have hschur : cellSchur D = X i * X j - X 1 * X k := by
    rw [twoRowInner_schur]
    change SkewGluing.hh (i : ℤ) * SkewGluing.hh (j : ℤ) -
      SkewGluing.hh ((1 : ℕ+) : ℤ) * SkewGluing.hh ((i : ℤ) + (j : ℤ) - 1) = _
    rw [htop]
    simp only [SkewGluing.hh_pnat]
  have hI : 0 < (CornerGluing.diagramInterior D).card := by
    apply Finset.card_pos.mpr
    let z : ℤ × ℤ := (0, (j : ℤ) - 2)
    refine ⟨z, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · change z ∈ twoRows (i : ℕ) (j : ℕ) 1 _ _
      rw [mem_twoRows]
      left
      omega
    · change z + CornerGluing.eCell ∈ twoRows (i : ℕ) (j : ℕ) 1 _ _
      change ((1 : ℤ), (j : ℤ) - 2 + 1) ∈ twoRows (i : ℕ) (j : ℕ) 1 _ _
      rw [mem_twoRows]
      right
      omega
  have he : 0 < D.card - span D := by
    have h := CornerGluing.card_eq_span_add_interior hD.1
    change D.card = span D + (CornerGluing.diagramInterior D).card at h
    omega
  change normalizerDiagonal ω ∣
    compositionMap ω (X i) * compositionMap ω (X j) -
      cellSchur ω.E * compositionMap ω (X k)
  have h := compositionMap_cellSchur hω hD
  rw [hschur, map_sub, map_mul, map_mul, compositionMap_X_one] at h
  rw [h, fullNormalizer, normalizationFactor]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.ne_of_gt he)) _) _) _

private theorem actual_domino_moments {ω : MarkedInner} (hω : ω.IsLegal) :
    ∃ U V : Diagram, IsConnectedSkew U ∧ IsConnectedSkew V ∧
      span ω.E < span U ∧ span ω.E < span V ∧
      compositionMap ω (X 2) = normalizerRow ω * cellSchur U ∧
      ∃ z : ℕ, cellSchur ω.E ^ 2 - compositionMap ω (X 2) =
        (-1 : Lambda) ^ z * (normalizerColumn ω * cellSchur V) := by
  let S : TwoRowParameters := ⟨1, 1, 0, 0, by decide, by decide⟩
  let D := twoRowInner S
  have hD : IsConnectedSkew D := twoRowInner_connected S
  have hc : cellSchur D = X 1 ^ 2 - X 2 := by
    rw [twoRowInner_schur]
    change SkewGluing.hh ((1 : ℕ+) : ℤ) * SkewGluing.hh ((1 : ℕ+) : ℤ) -
      SkewGluing.hh 0 * SkewGluing.hh ((2 : ℕ+) : ℤ) = _
    simp only [SkewGluing.hh_pnat, SkewGluing.hh_zero, one_mul, pow_two]
  have hcells : D = {(0, 0), (1, 0)} := by
    ext ⟨a, b⟩
    change (a, b) ∈ twoRows 1 1 0 _ _ ↔ _
    rw [mem_twoRows]
    simp only [Nat.cast_one, Nat.cast_zero, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  have hcard : D.card = 2 := by rw [hcells]; decide
  have hnrows : numRows D = 2 := by rw [hcells]; decide
  have hncols : numCols D = 1 := by rw [hcells, numCols_eq_card_image_snd]; decide
  have hspan : span D = 2 := by rw [hcells]; decide
  have hVE : span (ω.compose D) = 2 * ω.period.toNat + ω.width := by
    have h := MarkedInner.span_compose hD hω
    rw [hspan, ← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hE : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hp : 0 < ω.period.toNat := by have := hω.period_pos; omega
  obtain ⟨hU, hUspan⟩ := rowComposite_connected hω 2
  change span (rowComposite ω 2) = 2 * ω.period.toNat + ω.width at hUspan
  refine ⟨rowComposite ω 2, ω.compose D, hU, hω.isConnectedSkew_compose hD,
    by omega, by omega, ?_, signExponent ω D, ?_⟩
  · rw [compositionMap_X, modifiedGen]
    change normalizerRow ω ^ 1 * cellSchur (rowComposite ω 2) = _
    rw [pow_one]
  · have h := compositionMap_cellSchur hω hD
    rw [hc, map_sub, map_pow, compositionMap_X_one, fullNormalizer, normalizationFactor,
      hcard, hnrows, hncols, hspan] at h
    simpa only [show 2 - 2 = (0 : ℕ) from rfl, show 2 - 1 = (1 : ℕ) from rfl,
      pow_zero, pow_one, one_mul, mul_one, mul_assoc] using h

private noncomputable def reduceCoeffs (J : Type*) [CommRing J] (P : Lambda) :
    MvPolynomial ℕ+ J :=
  MvPolynomial.map (Int.castRingHom J) (liftZ P)

private theorem liftZ_cellSchur {D : Diagram} (hD : IsSkew D) :
    liftZ (cellSchur D) = CornerGluing.integralCellSchur D hD := by
  apply map_intCast_injective
  exact (map_liftZ (integral_polynomial_cell_schur hD)).trans
    ((skewCellSchur_eq_corner hD).trans (CornerGluing.map_integralCellSchur D hD).symm)

private theorem reduce_connected_irreducible {J : Type*} [Field J] {D : Diagram}
    (hD : IsConnectedSkew D) : Irreducible (reduceCoeffs J (cellSchur D)) := by
  rw [reduceCoeffs, liftZ_cellSchur hD.1]
  exact CornerGluing.irreducible_integralCellSchur hD

private theorem reduce_degree_zero {J : Type*} [CommRing J] {P : Lambda}
    (hP : IntegralPolynomial P) {j : ℕ+} (h : P.degreeOf j = 0) :
    (reduceCoeffs J P).degreeOf j = 0 := by
  by_contra hn
  have hj := MvPolynomial.vars_map (liftZ P) (Int.castRingHom J)
    (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  rw [vars_liftZ hP] at hj
  exact (mem_vars_iff_degreeOf_ne_zero.mp hj) h

private theorem reduce_connected_top {J : Type*} [Field J] {D : Diagram}
    (hD : IsConnectedSkew D) (j : ℕ+) (hj : (j : ℕ) = span D) :
    (reduceCoeffs J (cellSchur D)).degreeOf j = 1 := by
  have hd : CornerGluing.IsConnectedSkew D := hD
  obtain ⟨n, P, v, hp⟩ := hd.exists_profile_cells
  have hjP : j = P.topVar := by
    apply PNat.eq
    rw [hj, hp]
    change CornerGluing.span (CornerGluing.translate v P.cells) = (P.topVar : ℕ)
    rw [CornerGluing.span_translate, P.span_cells_eq_topVar]
  subst j
  have hI : liftZ (cellSchur D) = P.integralSchur := by
    apply map_intCast_injective
    exact (map_liftZ (integral_polynomial_cell_schur hD.1)).trans
      ((skewCellSchur_eq_corner hD.1).trans
        ((CornerGluing.cellSchur_eq_profile hd P v hp).trans P.map_integralSchur.symm))
  let φ : MvPolynomial ℕ+ ℤ →+* MvPolynomial ℕ+ J := MvPolynomial.map (Int.castRingHom J)
  obtain ⟨R, hR, he⟩ := P.integralSchur_corner
  let I := CornerGluing.integralCellSchur (CornerGluing.diagramInterior P.cells)
    (CornerGluing.IsSkew.interior P.isSkew_cells)
  have hf (Q : MvPolynomial ℕ+ ℤ) (hQ : Q ∈ supported ℤ {k : ℕ+ | k < P.topVar}) :
      (φ Q).degreeOf P.topVar = 0 := by
    by_contra hn
    have hm := MvPolynomial.vars_map Q (Int.castRingHom J) (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    have hh : P.topVar < P.topVar := mem_supported.mp hQ hm
    exact (lt_irrefl _) hh
  have hI0 : φ I ≠ 0 := CornerGluing.map_integralCellSchur_ne_zero _ _
  have hsgn : ((-1 : MvPolynomial ℕ+ J) ^ n) = C ((-1 : J) ^ n) := by simp
  have hsgn0 : (-1 : J) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hlead : (C ((-1 : J) ^ n) * φ I * X P.topVar).degreeOf P.topVar = 1 := by
    rw [degreeOf_mul_eq (mul_ne_zero (by simpa using hsgn0) hI0) (X_ne_zero _),
      degreeOf_C_mul _ _ (by simpa using hsgn0), hf I P.integralInterior_mem_below,
      degreeOf_X_self, zero_add]
  rw [reduceCoeffs, hI, he, map_add, map_mul, map_mul, map_pow, map_neg, map_one, map_X, hsgn]
  change (C ((-1 : J) ^ n) * X P.topVar * φ I + φ R).degreeOf P.topVar = 1
  rw [mul_right_comm, degreeOf_add_eq_of_degreeOf_lt (by rw [hlead, hf R hR]; decide), hlead]

private theorem reduce_connected_not_dvd {J : Type*} [Field J] {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hs : span D < span E) :
    ¬ reduceCoeffs J (cellSchur D) ∣ reduceCoeffs J (cellSchur E) := by
  intro h
  have hd := reduce_connected_irreducible (J := J) hD
  have he := reduce_connected_irreducible (J := J) hE
  obtain ⟨u, hu⟩ := hd.associated_of_dvd he h
  obtain ⟨c, hc, hC⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  let j : ℕ+ := ⟨span E, lt_of_le_of_lt (Nat.zero_le _) hs⟩
  have h0 := reduce_degree_zero (J := J) (integral_polynomial_cell_schur hD.1)
    (degreeOf_cellSchur_gt hD.1 j hs)
  have h1 := reduce_connected_top (J := J) hE j rfl
  rw [← hu, hC, mul_comm, degreeOf_C_mul _ _ (by simpa using hc.ne_zero), h0] at h1
  omega

private theorem prime_for_ratio (q : ℚ) :
    ∃ p : ℕ, p.Prime ∧
      (((p : ℤ) ∣ (q.den : ℤ)) ∧ ¬ (p : ℤ) ∣ q.num ∨
        ((p : ℤ) ∣ q.num) ∧ ¬ (p : ℤ) ∣ (q.den : ℤ) ∨
        ((p : ℤ) ∣ (q.den : ℤ) - q.num) ∧ ¬ (p : ℤ) ∣ (q.den : ℤ)) := by
  by_cases hd : q.den = 1
  · by_cases hn : q.num.natAbs = 1
    · refine ⟨2, Nat.prime_two, Or.inr (Or.inr ⟨?_, by simp [hd]⟩)⟩
      rcases Int.natAbs_eq q.num with h | h
      · rw [hn] at h
        norm_num [hd, h]
      · rw [hn] at h
        norm_num [hd, h]
    · exact ⟨q.num.natAbs.minFac, Nat.minFac_prime hn, Or.inr (Or.inl
        ⟨Int.natCast_dvd.mpr (Nat.minFac_dvd _), by
          rw [Int.natCast_dvd_natCast, hd]
          exact fun h => (Nat.minFac_prime hn).ne_one (Nat.dvd_one.mp h)⟩)⟩
  · refine ⟨q.den.minFac, Nat.minFac_prime hd, Or.inl
      ⟨Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _), ?_⟩⟩
    intro h
    have h' := Nat.dvd_gcd (Int.natCast_dvd.mp h) (Nat.minFac_dvd q.den)
    rw [q.reduced.gcd_eq_one] at h'
    exact (Nat.minFac_prime hd).ne_one (Nat.dvd_one.mp h')

private theorem reduce_cleared_relation {ξ M F : Lambda} (hξ : IsPrimitiveIntegral ξ)
    (hM : IntegralPolynomial M) (hF : IntegralPolynomial F) (q : ℚ)
    (h : ξ ∣ C (q.den : ℚ) * M - C (q.num : ℚ) * F ^ 2) (p : ℕ) :
    reduceCoeffs (ZMod p) ξ ∣
      C (q.den : ZMod p) * reduceCoeffs (ZMod p) M -
        C (q.num : ZMod p) * reduceCoeffs (ZMod p) F ^ 2 := by
  let N : MvPolynomial ℕ+ ℤ := C (q.den : ℤ) * liftZ M - C q.num * (liftZ F) ^ 2
  have hN : MvPolynomial.map (Int.castRingHom ℚ) N =
      C (q.den : ℚ) * M - C (q.num : ℚ) * F ^ 2 := by
    simp [N, map_sub, map_mul, map_pow, map_C, map_liftZ hM, map_liftZ hF]
  obtain ⟨B, hB⟩ := h
  have hBi : IntegralPolynomial B :=
    integral_of_mul_primitive hξ (by rw [← hB, ← hN]; exact integral_map N)
  have hZ : N = liftZ ξ * liftZ B := by
    apply map_intCast_injective
    rw [hN, map_mul, map_liftZ hξ.1, map_liftZ hBi, hB]
  have hmod := map_dvd (MvPolynomial.map (Int.castRingHom (ZMod p)))
    (show liftZ ξ ∣ N from ⟨liftZ B, hZ⟩)
  simpa [N, reduceCoeffs, map_sub, map_mul, map_pow, map_C] using hmod

/-- The two actual domino comparisons and reduction in prime characteristic rule out every
rational residue value, including zero and one. The prime only needs to divide one of the
three integers consisting of the numerator, denominator, and their difference. -/
theorem domino_residue_nonrational {K : Type*} [Field K] [CharZero K]
    {ω : MarkedInner} (hω : ω.IsLegal) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hAY : polynomialSpan (normalizerRow ω) < span Y)
    (hBY : polynomialSpan (normalizerColumn ω) < span Y)
    (hYE : span Y < span ω.E)
    (ev : Lambda →ₐ[ℚ] K) (hker : ∀ F : Lambda, ev F = 0 ↔ cellSchur Y ∣ F) :
    ¬ ∃ q : ℚ, ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2 = algebraMap ℚ K q := by
  rintro ⟨q, hq⟩
  let ξ := cellSchur Y
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let F := cellSchur ω.E
  let M := compositionMap ω (X 2)
  obtain ⟨U, V, hU, hV, hEU, hEV, hM, z, hFM⟩ := actual_domino_moments hω
  have hFi := integral_polynomial_cell_schur hω.1.1.1
  have hAi : IntegralPolynomial A := integral_polynomial_cell_schur hω.isSkew_W
  have hBi : IntegralPolynomial B := integral_polynomial_cell_schur hω.isSkew_hatMarkFin
  have hUi := integral_polynomial_cell_schur hU.1
  have hVi := integral_polynomial_cell_schur hV.1
  have hMi : IntegralPolynomial M := by
    change IntegralPolynomial (compositionMap ω (X 2))
    rw [hM]
    exact integral_polynomial_mul hAi hUi
  have hf : ev F ≠ 0 := fun h => (reduce_connected_not_dvd (J := ℚ) hY hω.1.1 hYE)
    (by simpa [reduceCoeffs, map_liftZ (integral_polynomial_cell_schur hY.1), map_liftZ hFi]
      using (hker F).mp h)
  have hRat := congrArg (algebraMap ℚ K) q.num_div_den
  simp only [map_div₀, map_intCast, map_natCast] at hRat
  have hcleared : ξ ∣ C (q.den : ℚ) * M - C (q.num : ℚ) * F ^ 2 := by
    apply (hker _).1
    have hq' := (div_eq_iff (pow_ne_zero 2 hf)).1 hq
    have hnd := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).1 hRat
    change ev M = algebraMap ℚ K q * ev F ^ 2 at hq'
    simp only [map_sub, map_mul, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      map_intCast, map_natCast, hq']
    linear_combination -(ev F ^ 2) * hnd
  obtain ⟨p, hp, casesP⟩ := prime_for_ratio q
  letI : Fact p.Prime := ⟨hp⟩
  let J := ZMod p
  let Xi := reduceCoeffs J ξ
  let f := reduceCoeffs J F
  let m := reduceCoeffs J M
  let d : MvPolynomial ℕ+ J := C (q.den : J)
  let n : MvPolynomial ℕ+ J := C (q.num : J)
  have hmod : Xi ∣ d * m - n * f ^ 2 :=
    reduce_cleared_relation (isPrimitiveIntegral_cellSchur hY.1) hMi hFi q hcleared p
  have hXi : Prime Xi := (reduce_connected_irreducible (J := J) hY).prime
  let j : ℕ+ := ⟨span Y, card_pos.mpr (hY.2.1.image _)⟩
  have hXiD := reduce_connected_top (J := J) hY j rfl
  have hlow (G : Lambda) (hl : polynomialSpan G < span Y) (hi : IntegralPolynomial G)
      (hs : reduceCoeffs J G ≠ 0) :
      ¬ Xi ∣ reduceCoeffs J G := by
    intro h
    have hDeg : G.degreeOf j = 0 := by
      by_contra hn
      have hle := Finset.le_sup (f := fun k : ℕ+ => (k : ℕ))
        (mem_vars_iff_degreeOf_ne_zero.mpr hn)
      exact (not_le_of_gt hl) hle
    have hG := reduce_degree_zero (J := J) hi hDeg
    obtain ⟨H, hH⟩ := h
    have hH0 : H ≠ 0 := fun he => hs (by simp [hH, he])
    rw [hH, degreeOf_mul_eq hXi.ne_zero hH0, hXiD] at hG
    omega
  have hA0 : reduceCoeffs J A ≠ 0 := by
    change reduceCoeffs J (cellSchur ω.W) ≠ 0
    rw [reduceCoeffs, liftZ_cellSchur hω.isSkew_W]
    exact CornerGluing.map_integralCellSchur_ne_zero _ _
  have hB0 : reduceCoeffs J B ≠ 0 := by
    change reduceCoeffs J (cellSchur (hatMarkFin ω)) ≠ 0
    rw [reduceCoeffs, liftZ_cellSchur hω.isSkew_hatMarkFin]
    exact CornerGluing.map_integralCellSchur_ne_zero _ _
  have hM' : m = reduceCoeffs J A * reduceCoeffs J (cellSchur U) := by
    change reduceCoeffs J M = _
    rw [show M = A * cellSchur U from hM, reduceCoeffs, liftZ_mul hAi hUi, map_mul] <;> rfl
  have hFM' : f ^ 2 - m =
      (-1 : MvPolynomial ℕ+ J) ^ z * (reduceCoeffs J B * reduceCoeffs J (cellSchur V)) := by
    have hZ : (liftZ F) ^ 2 - liftZ M =
        (-1 : MvPolynomial ℕ+ ℤ) ^ z * (liftZ B * liftZ (cellSchur V)) := by
      apply map_intCast_injective
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_liftZ hMi,
        map_liftZ hBi, map_liftZ hVi]
      rw [show MvPolynomial.map (Int.castRingHom ℚ) (liftZ F) = F from map_liftZ hFi]
      exact hFM
    simpa only [map_sub, map_mul, map_pow, map_neg, map_one, reduceCoeffs, f, m] using
      congrArg (MvPolynomial.map (Int.castRingHom J)) hZ
  have hunF : ¬ Xi ∣ f := reduce_connected_not_dvd hY hω.1.1 hYE
  have hunM : ¬ Xi ∣ m := by
    rw [hM']
    intro h
    rcases hXi.dvd_or_dvd h with h | h
    · exact hlow A hAY hAi hA0 h
    · exact reduce_connected_not_dvd hY hU (lt_trans hYE hEU) h
  have hunFM : ¬ Xi ∣ f ^ 2 - m := by
    rw [hFM']
    intro h
    have hs : IsUnit ((-1 : MvPolynomial ℕ+ J) ^ z) := (isUnit_one.neg).pow _
    rcases hXi.dvd_or_dvd (hs.dvd_mul_left.mp h) with h | h
    · exact hlow B hBY hBi hB0 h
    · exact reduce_connected_not_dvd hY hV (lt_trans hYE hEV) h
  have unpack (a : ℤ) : (a : J) = 0 ↔ (p : ℤ) ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  rcases casesP with ⟨hd, hn⟩ | ⟨hn, hd⟩ | ⟨he, hd⟩
  · have hd' : (q.den : J) = 0 := by exact_mod_cast (unpack (q.den : ℤ)).2 hd
    have hd0 : d = 0 := by simp [d, hd']
    have hnU : IsUnit n := (isUnit_iff_ne_zero.2 ((unpack q.num).not.2 hn)).map C
    rw [hd0, zero_mul, zero_sub, dvd_neg] at hmod
    exact hunF (hXi.dvd_of_dvd_pow (hnU.dvd_mul_left.mp hmod))
  · have hn0 : n = 0 := by simp [n, (unpack q.num).2 hn]
    have hdU : IsUnit d := by
      apply IsUnit.map C
      exact isUnit_iff_ne_zero.2 (by exact_mod_cast ((unpack (q.den : ℤ)).not.2 hd))
    rw [hn0, zero_mul, sub_zero] at hmod
    exact hunM (hdU.dvd_mul_left.mp hmod)
  · have he' := (unpack ((q.den : ℤ) - q.num)).2 he
    push_cast at he'
    have hdn : d = n := congrArg C (sub_eq_zero.1 he')
    have hdU : IsUnit d := by
      apply IsUnit.map C
      exact isUnit_iff_ne_zero.2 (by exact_mod_cast ((unpack (q.den : ℤ)).not.2 hd))
    rw [← hdn, ← mul_sub] at hmod
    have h := hdU.dvd_mul_left.mp hmod
    rw [← neg_sub, dvd_neg] at h
    exact hunFM h

/-- The narrow comparison supplies the two cap-span inequalities for the general
connected-prime arithmetic obstruction. -/
theorem narrow_domino_residue_nonrational {K : Type*} [Field K] [CharZero K]
    {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hw : ω.width < η.period.toNat) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hqY : η.period.toNat < span Y) (hYE : span Y < span ω.E)
    (ev : Lambda →ₐ[ℚ] K) (hker : ∀ F : Lambda, ev F = 0 ↔ cellSchur Y ∣ F) :
    ¬ ∃ q : ℚ, ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2 = algebraMap ℚ K q := by
  obtain ⟨hA, hB, -⟩ := source_narrow_factors hω hη hw
  have low_span {F : Lambda} (hF : IsBelow η.period.toNat F) : polynomialSpan F < span Y := by
    apply (Finset.sup_lt_iff (Nat.zero_lt_of_lt hqY)).mpr
    intro k hk
    exact (show (k : ℕ) < η.period.toNat from mem_supported.mp hF hk).trans hqY
  exact domino_residue_nonrational hω hY (low_span hA) (low_span hB) hYE ev hker

section GradedResidue

variable {K : Type*} [Field K]

private theorem agrees_on_support {S : Type*} [CommRing S] [Algebra ℚ S]
    {f g : Lambda →ₐ[ℚ] S} {T : Set ℕ+} (h : ∀ j ∈ T, f (X j) = g (X j))
    {P : Lambda} (hP : P ∈ supported ℚ T) : f P = g P := by
  have hle : supported ℚ T ≤ AlgHom.equalizer f g := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  exact hle hP

private theorem affine_clear {ξ A B : Lambda} {j : ℕ+}
    (hξ : ξ = A * X j + B)
    (hA : A ∈ supported ℚ {i : ℕ+ | i ≠ j})
    (hB : B ∈ supported ℚ {i : ℕ+ | i ≠ j}) (F : Lambda) :
    ∃ k : ℕ, ∃ U ∈ supported ℚ {i : ℕ+ | i ≠ j}, ξ ∣ A ^ k * F - U := by
  classical
  let S := supported ℚ {i : ℕ+ | i ≠ j}
  induction F using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, C a, S.algebraMap_mem a, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨k, U, hU, R, hR⟩ := hP
    obtain ⟨l, V, hV, T, hT⟩ := hQ
    refine ⟨k + l, A ^ l * U + A ^ k * V,
      S.add_mem (S.mul_mem (S.pow_mem hA _) hU) (S.mul_mem (S.pow_mem hA _) hV),
      A ^ l * R + A ^ k * T, ?_⟩
    rw [pow_add]
    linear_combination A ^ l * hR + A ^ k * hT
  | mul_X P i hP =>
    obtain ⟨k, U, hU, R, hR⟩ := hP
    by_cases hi : i = j
    · subst i
      refine ⟨k + 1, -(B * U), S.neg_mem (S.mul_mem hB hU), R * (A * X j) + U, ?_⟩
      rw [pow_succ]
      linear_combination (A * X j) * hR - U * hξ
    · refine ⟨k, U * X i, S.mul_mem hU (X_mem_supported.mpr hi), R * X i, ?_⟩
      linear_combination X i * hR

/-- A connected prime's affine top equation has a rational point away from any
polynomial it does not divide. This uses only finite denominator clearing. -/
theorem connected_rational_point {Y : Diagram} (hY : IsConnectedSkew Y) {F : Lambda}
    (hF : ¬ cellSchur Y ∣ F) :
    ∃ ev : Lambda →ₐ[ℚ] ℚ, ev (cellSchur Y) = 0 ∧ ev F ≠ 0 := by
  classical
  let ξ := cellSchur Y
  have hpr : Prime ξ := (irreducible_cellSchur_connected hY).prime
  obtain ⟨j, hj, hI, R, hR, he⟩ := CornerGluing.cellSchur_corner hY
  let A := (-1 : Lambda) ^ ((Y.image Prod.fst).card - 1) * corner Y
  let B := MvPolynomial.map (Int.castRingHom ℚ) R
  have hξ : ξ = A * X j + B := by
    change cellSchur Y = _
    rw [skewCellSchur_eq_corner hY.1, he, cornerCellSchur_eq (CornerGluing.IsSkew.interior hY.1)]
    dsimp only [A, B]
    ring
  have hA0 : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (by rwa [cornerCellSchur_eq] at hI)
  have hB : B ∈ supported ℚ {i : ℕ+ | i ≠ j} := by
    apply mem_supported.mpr
    intro i hi
    exact (show i < j from (mem_supported.mp hR) (MvPolynomial.vars_map R _ hi)).ne
  have hjB : B.degreeOf j = 0 := degreeOf_zero_of_supported hB (by simp)
  have hjξ : ξ.degreeOf j = 1 := degreeOf_cellSchur_span hY j hj
  have hjAX : (A * X j).degreeOf j = A.degreeOf j + 1 := by
    rw [degreeOf_mul_eq hA0 (X_ne_zero _), degreeOf_X_self]
  have hjA : A.degreeOf j = 0 := by
    rw [hξ, degreeOf_add_eq_of_degreeOf_lt (by rw [hjB, hjAX]; omega), hjAX] at hjξ
    omega
  have hA : A ∈ supported ℚ {i : ℕ+ | i ≠ j} := by
    apply mem_supported.mpr
    intro i hi heq
    subst i
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hjA
  obtain ⟨k, U, hU, Q, hQ⟩ := affine_clear hξ hA hB F
  have hU0 : U ≠ 0 := by
    intro hu
    have hdv : ξ ∣ A ^ k * F := ⟨Q, by simpa only [hu, sub_zero] using hQ⟩
    exact not_dvd_of_low_degree j hjξ hjA hA0
      (hpr.dvd_of_dvd_pow ((hpr.dvd_or_dvd hdv).resolve_right hF))
  obtain ⟨x, hx⟩ : ∃ x : ℕ+ → ℚ, MvPolynomial.eval x (A * U) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hA0 hU0
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using h x
  let e : Lambda →ₐ[ℚ] ℚ := MvPolynomial.aeval x
  change e (A * U) ≠ 0 at hx
  rw [map_mul] at hx
  have heA := left_ne_zero_of_mul hx
  have heU := right_ne_zero_of_mul hx
  let y (i : ℕ+) := if i = j then -e B / e A else x i
  let ev : Lambda →ₐ[ℚ] ℚ := MvPolynomial.aeval y
  have hagree {P : Lambda} (hP : P ∈ supported ℚ {i : ℕ+ | i ≠ j}) : ev P = e P := by
    apply agrees_on_support _ hP
    intro i hi
    change i ≠ j at hi
    simp only [ev, e, MvPolynomial.aeval_X, y, if_neg hi]
  have hzero : ev ξ = 0 := by
    rw [hξ, map_add, map_mul, hagree hA, hagree hB]
    have hyj : ev (X j) = -e B / e A := by simp [ev, y]
    rw [hyj]
    field_simp [heA] <;> ring
  refine ⟨ev, hzero, ?_⟩
  intro hf
  have hh := congrArg ev hQ
  rw [map_sub, map_mul, map_mul, map_pow, hzero, zero_mul, hf, mul_zero,
    zero_sub, neg_eq_zero, hagree hU] at hh
  exact heU hh

private theorem clear_univariate {L : Type*} [Field L] [CharZero L]
    (ev : Lambda →ₐ[ℚ] L) (ρ : Lambda →ₐ[ℚ] ℚ) (M F : Lambda)
    (hF : ev F ≠ 0) (hFρ : ρ F ≠ 0) (P : Polynomial ℚ) :
    ∃ k : ℕ, ∃ N : Lambda,
      ev N = (ev F) ^ k * Polynomial.aeval (ev M / ev F) P ∧
      ρ N = (ρ F) ^ k * Polynomial.aeval (ρ M / ρ F) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨k, N, hN, hNρ⟩ := hP
    obtain ⟨l, U, hU, hUρ⟩ := hQ
    refine ⟨k + l, F ^ l * N + F ^ k * U, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, hN, hU, pow_add]
      ring
    · simp only [map_add, map_mul, map_pow, hNρ, hUρ, pow_add]
      ring
  | monomial n a =>
    refine ⟨n, C a * M ^ n, ?_, ?_⟩
    all_goals
      rw [map_mul, map_pow, Polynomial.aeval_monomial, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, div_pow]
      field_simp [hF, hFρ]

/-- No algebraic constants are introduced in the rational expressions of the connected
prime residue. Clearing a minimal-polynomial relation and specializing once at a rational
point shows that the minimal polynomial already has a rational root. -/
theorem connected_residue_algebraic_constant {L : Type*} [Field L] [CharZero L]
    {Y : Diagram} (hY : IsConnectedSkew Y) (ev : Lambda →ₐ[ℚ] L)
    (hker : ∀ F : Lambda, ev F = 0 ↔ cellSchur Y ∣ F)
    {M F : Lambda} (hF : ev F ≠ 0) (h : IsAlgebraic ℚ (ev M / ev F)) :
    ∃ q : ℚ, ev M / ev F = algebraMap ℚ L q := by
  let v := ev M / ev F
  let P := minpoly ℚ v
  have hp : Polynomial.aeval v P = 0 := minpoly.aeval ℚ v
  obtain ⟨ρ, hρ, hFρ⟩ := connected_rational_point hY
    (show ¬ cellSchur Y ∣ F from fun h => hF ((hker F).2 h))
  obtain ⟨k, N, hN, hN₀⟩ := clear_univariate ev ρ M F hF hFρ P
  have hN0 : ev N = 0 := by rw [hN, hp, mul_zero]
  have hNρ : ρ N = 0 := by
    obtain ⟨Q, hQ⟩ := (hker N).1 hN0
    rw [hQ, map_mul, hρ, zero_mul]
  rw [hN₀, mul_eq_zero] at hNρ
  have hroot : P.IsRoot (ρ M / ρ F) := by
    simpa only [Polynomial.IsRoot, Polynomial.coe_aeval_eq_eval] using
      hNρ.resolve_left (pow_ne_zero _ hFρ)
  exact ⟨_, (minpoly.root (isAlgebraic_iff_isIntegral.mp h) hroot).symm⟩

/-- The actual transported child has the arithmetic transcendence required by the narrow
ordinary residue argument. The modular and algebraic-constant steps are independent. -/
theorem narrow_domino_residue_transcendental [CharZero K]
    {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hw : ω.width < η.period.toNat) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hqY : η.period.toNat < span Y) (hYE : span Y < span ω.E)
    (ev : Lambda →ₐ[ℚ] K) (hker : ∀ F : Lambda, ev F = 0 ↔ cellSchur Y ∣ F)
    (hf : ev (cellSchur ω.E) ≠ 0) :
    Transcendental ℚ (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2) := by
  intro h
  have hF : ev (cellSchur ω.E ^ 2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hf
  have he := connected_residue_algebraic_constant hY ev hker hF
    (by rwa [map_pow] : IsAlgebraic ℚ (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E ^ 2)))
  rw [map_pow] at he
  exact narrow_domino_residue_nonrational hω hη hw hY hqY hYE ev hker he

private theorem eval_scaled_weight {S : Type*} [CommRing S] [Algebra ℚ S]
    {P : Lambda} {n : ℕ} (hP : P.IsWeightedHomogeneous degWeight n)
    (u : S) (y : ℕ+ → S) :
    MvPolynomial.aeval (fun j : ℕ+ => u ^ (j : ℕ) * y j) P =
      u ^ n * MvPolynomial.aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← he]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, degWeight]
  rw [show (∑ j ∈ d.support, (j : ℕ) * d j) = ∑ j ∈ d.support, d j * (j : ℕ) by
    exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _]
  ring

/-- In actual fine coordinates, scale each new generator by its own weight while holding the
nonpivot coordinates fixed in the residue field. The only inverses are the nonzero low pivot
coefficients. The original generator values are solved in strictly increasing index order. -/
theorem actual_fine_scaling [CharZero K] {η : MarkedInner} (hη : η.IsLegal)
    (ev : Lambda →ₐ[ℚ] K)
    (hunit : ∀ P : Lambda, IsBelow η.period.toNat P → P ≠ 0 → ev P ≠ 0) :
    ∃ σ : Lambda →ₐ[ℚ] RatFunc K,
      (∀ P : Lambda, IsBelow η.period.toNat P → σ P = algebraMap K (RatFunc K) (ev P)) ∧
      ∀ (P : Lambda) (n : ℕ), P.IsWeightedHomogeneous degWeight n →
        σ (compositionMap η P) =
          (RatFunc.X : RatFunc K) ^ n * algebraMap K (RatFunc K) (ev (compositionMap η P)) := by
  classical
  obtain ⟨c, d, hc0, hc, hd, _, _, hform⟩ := compositionMap_primitive_form hη
  let p := pv (periodPNat η hη) η.width
  let κ : K →ₐ[ℚ] RatFunc K :=
    { toRingHom := algebraMap K (RatFunc K)
      commutes' := fun q => DFunLike.congr_fun (Subsingleton.elim
        ((algebraMap K (RatFunc K)).comp (algebraMap ℚ K))
        (algebraMap ℚ (RatFunc K))) q }
  let lift := κ.comp ev
  let E (k : ℕ+) (x : ∀ i : ℕ+, i < k → RatFunc K) : ℕ+ → RatFunc K :=
    fun i => if hi : i < k then x i hi else 0
  let F (k : ℕ+) (x : ∀ i : ℕ+, i < k → RatFunc K) : RatFunc K :=
    if h : ∃ j, p j = k then
      ((RatFunc.X : RatFunc K) ^ (h.choose : ℕ) * lift (compositionMap η (X h.choose)) -
        MvPolynomial.aeval (E k x) (d h.choose)) / lift (c h.choose)
    else lift (X k)
  let wf : WellFounded (α := ℕ+) (· < ·) := wellFounded_lt
  let x : ℕ+ → RatFunc K := wf.fix F
  let σ : Lambda →ₐ[ℚ] RatFunc K := MvPolynomial.aeval x
  have hfix (k : ℕ+) : x k = F k (fun i _ => x i) := WellFounded.fix_eq _ _ _
  have hlow : ∀ P : Lambda, IsBelow η.period.toNat P → σ P = lift P := by
    intro P hP
    apply agrees_on_support _ hP
    intro k hk
    have hno : ¬ ∃ j, p j = k := by
      rintro ⟨j, rfl⟩
      have hj := le_pv (periodPNat η hη) η.width j
      rw [periodPNat_coe] at hj
      change (p j : ℕ) < η.period.toNat at hk
      change η.period.toNat + η.width ≤ (p j : ℕ) at hj
      omega
    change MvPolynomial.aeval x (X k) = _
    rw [aeval_X, hfix k]
    exact dif_neg hno
  have hpiv (j : ℕ+) :
      σ (compositionMap η (X j)) =
        (RatFunc.X : RatFunc K) ^ (j : ℕ) * lift (compositionMap η (X j)) := by
    have hgoal := hfix (p j)
    let h : ∃ k, p k = p j := ⟨j, rfl⟩
    have hu : h.choose = j := pv_injective _ _ h.choose_spec
    have hx : x (p j) =
        ((RatFunc.X : RatFunc K) ^ (j : ℕ) * lift (compositionMap η (X j)) -
          MvPolynomial.aeval (E (p j) (fun i _ => x i)) (d j)) / lift (c j) := by
      simpa only [F, dif_pos h, hu] using hgoal
    have hdj : MvPolynomial.aeval (E (p j) (fun i _ => x i)) (d j) = σ (d j) := by
      apply agrees_on_support _ (hd j)
      intro i hi
      change i < p j at hi
      simp only [σ, MvPolynomial.aeval_X, E, dif_pos hi]
    rw [hdj] at hx
    have hclow : IsBelow η.period.toNat (c j) := by
      unfold IsBelow
      simpa only [periodPNat_coe] using hc j
    have hcn : lift (c j) ≠ 0 := (map_ne_zero κ).2 (hunit _ hclow (hc0 j))
    have hΦ : compositionMap η (X j) = c j * X (p j) + d j := by
      rw [hform, MvPolynomial.aeval_X]
    conv_lhs => rw [hΦ, map_add, map_mul, hlow _ hclow]
    rw [show σ (X (p j)) = x (p j) from MvPolynomial.aeval_X _ _]
    rw [hx]
    field_simp <;> ring
  refine ⟨σ, hlow, ?_⟩
  intro P n hP
  have hσ : σ.comp (compositionMap η) =
      MvPolynomial.aeval (fun j : ℕ+ => (RatFunc.X : RatFunc K) ^ (j : ℕ) *
        lift (compositionMap η (X j))) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hpiv j
  have hlift : lift.comp (compositionMap η) =
      MvPolynomial.aeval (fun j => lift (compositionMap η (X j))) :=
    MvPolynomial.aeval_unique _
  change (σ.comp (compositionMap η)) P = _ * (lift.comp (compositionMap η)) P
  rw [hσ, hlift]
  exact eval_scaled_weight hP _ _

private theorem degree_polynomial_image (P : Polynomial K) :
    ratMapDegree (algebraMap (Polynomial K) (RatFunc K) P) = P.natDegree := by
  simp [ratMapDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

private theorem degree_inverse {v : RatFunc K} (hv : v ≠ 0) :
    ratMapDegree v⁻¹ = ratMapDegree v := by
  have h₁ : (v⁻¹).num.natDegree = v.denom.natDegree :=
    le_antisymm
      (Polynomial.natDegree_le_of_dvd (RatFunc.num_inv_dvd hv) v.denom_ne_zero)
      (Polynomial.natDegree_le_of_dvd (RatFunc.associated_num_inv hv).dvd'
        (RatFunc.num_ne_zero (inv_ne_zero hv)))
  have h₂ : (v⁻¹).denom.natDegree = v.num.natDegree :=
    le_antisymm
      (Polynomial.natDegree_le_of_dvd (RatFunc.denom_inv_dvd hv) (RatFunc.num_ne_zero hv))
      (Polynomial.natDegree_le_of_dvd (RatFunc.associated_denom_inv hv).dvd' (v⁻¹).denom_ne_zero)
  simp only [ratMapDegree, h₁, h₂, max_comm]

private theorem degree_monomial {c : K} (hc : c ≠ 0) (d : ℤ) :
    ratMapDegree (RatFunc.C c * (RatFunc.X : RatFunc K) ^ d) = d.natAbs := by
  have h (a : K) (ha : a ≠ 0) (n : ℕ) :
      ratMapDegree (RatFunc.C a * (RatFunc.X : RatFunc K) ^ n) = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, ← RatFunc.algebraMap_C, ← map_mul,
      degree_polynomial_image, Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_pow]
  cases d with
  | ofNat n => exact h c hc n
  | negSucc n =>
      rw [zpow_negSucc]
      have hi : RatFunc.C c * ((RatFunc.X : RatFunc K) ^ (n + 1))⁻¹ =
          (RatFunc.C c⁻¹ * (RatFunc.X : RatFunc K) ^ (n + 1))⁻¹ := by
        rw [mul_inv_rev, ← map_inv₀, inv_inv, mul_comm]
      rw [hi, degree_inverse (mul_ne_zero ((map_ne_zero RatFunc.C).2 (inv_ne_zero hc))
        (pow_ne_zero _ RatFunc.X_ne_zero))]
      exact h c⁻¹ (inv_ne_zero hc) (n + 1)

/-- The signed grading obstruction. It allows a rational scale family and negative weight;
it does not assume the scale family is a polynomial. -/
theorem graded_residue_dvd {Q : Polynomial K} {v : RatFunc K}
    (hv : ¬ ∃ c : K, v = RatFunc.C c) {c : K} (hc : c ≠ 0) {d : ℤ}
    (h : Polynomial.aeval v Q = RatFunc.C c * (RatFunc.X : RatFunc K) ^ d) :
    (Q.natDegree : ℤ) ∣ d := by
  have hsubst :
      ratSubst v hv (algebraMap (Polynomial K) (RatFunc K) Q) = Polynomial.aeval v Q := by
    change RatFunc.liftRingHom (Polynomial.aeval v).toRingHom _ _ = _
    exact RatFunc.liftRingHom_algebraMap _ _ _
  have hd := ratMapDegree_subst (algebraMap (Polynomial K) (RatFunc K) Q) v hv
  rw [hsubst, h, degree_monomial hc, degree_polynomial_image] at hd
  exact Int.natCast_dvd.mpr ⟨ratMapDegree v, hd⟩

/-- A nonzero signed monomial of nonzero weight cannot be the evaluation at a
constant scale family. This derives the nonconstancy needed for rational substitution. -/
theorem graded_residue_dvd_of_weight {Q : Polynomial K} {v : RatFunc K}
    {c : K} (hc : c ≠ 0) {d : ℤ} (hd : d ≠ 0)
    (h : Polynomial.aeval v Q = RatFunc.C c * (RatFunc.X : RatFunc K) ^ d) :
    (Q.natDegree : ℤ) ∣ d := by
  apply graded_residue_dvd _ hc h
  rintro ⟨x, rfl⟩
  rw [← RatFunc.algebraMap_eq_C, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    RatFunc.algebraMap_eq_C] at h
  have hdeg : ratMapDegree (RatFunc.C (Q.eval x)) = 0 := by
    rw [← RatFunc.algebraMap_C, degree_polynomial_image, Polynomial.natDegree_C]
  rw [h, degree_monomial hc] at hdeg
  omega

/-- The row-product recurrence gives the stated residue powers without a nonvanishing
assumption on `M₂`. Only the common inner function `f` is inverted. -/
theorem row_residue_powers (M : ℕ → K) {f : K} (hf : f ≠ 0) (h₁ : M 1 = f)
    (hstep : ∀ j, 2 ≤ j → f * M (j + 1) = M 2 * M j) (n : ℕ) :
    M (n + 1) = f ^ (n + 1) * (M 2 / f ^ 2) ^ n := by
  let v := M 2 / f ^ 2
  have h₂ : M 2 = f ^ 2 * v := by
    dsimp only [v]
    field_simp <;> ring
  change M (n + 1) = f ^ (n + 1) * v ^ n
  induction n with
  | zero => simpa using h₁
  | succ n ih =>
    cases n with
    | zero => simpa using h₂
    | succ n =>
      apply mul_left_cancel₀ hf
      change f * M ((n.succ + 1) + 1) = _
      rw [hstep (n.succ + 1) (by omega), h₂, ih]
      simp only [pow_succ]
      ring

/-- A source image specializes to the exact row-collapse expression whenever the middle
vanishes. The recurrence is supplied by the actual two-row composition, not by coordinates. -/
theorem source_residue_row_collapse [CharZero K] {ω : MarkedInner} (hω : ω.IsLegal)
    (ev : Lambda →ₐ[ℚ] K) (hZ : ev (normalizerDiagonal ω) = 0)
    (hf : ev (cellSchur ω.E) ≠ 0) {R : Lambda} {n : ℕ+}
    (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ)) :
    ev (compositionMap ω R) = ev (cellSchur ω.E) ^ (n : ℕ) *
      Polynomial.aeval
        (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2) (rowCollapse R) := by
  let M (j : ℕ) := ev (compositionMap ω (X j.toPNat'))
  let f := ev (cellSchur ω.E)
  let v := M 2 / f ^ 2
  have h₁ : M 1 = f := by
    change ev (compositionMap ω (X 1)) = _
    rw [compositionMap_X_one]
  have hstep : ∀ j, 2 ≤ j → f * M (j + 1) = M 2 * M j := by
    intro j hj
    let j' : ℕ+ := ⟨j, by omega⟩
    have hnj : Nat.toPNat' j = j' := by
      apply PNat.eq
      simp [Nat.toPNat'_coe, j', show 0 < j by omega]
    have hnk : Nat.toPNat' (j + 1) =
        (⟨(2 : ℕ) + (j' : ℕ) - 1, by change 0 < 2 + j - 1; omega⟩ : ℕ+) := by
      apply PNat.eq
      rw [Nat.toPNat'_coe]
      change (if 0 < j + 1 then j + 1 else 1) = 2 + j - 1
      rw [if_pos (by omega)]
      omega
    obtain ⟨F, hF⟩ := source_middle_dvd_row_difference hω 2 j' (by decide) hj
    have h := congrArg ev hF
    rw [map_sub, map_mul, map_mul, map_mul, hZ, zero_mul, sub_eq_zero] at h
    dsimp only [f, M]
    rw [hnj, hnk]
    exact h.symm
  have hM (j : ℕ+) : ev (compositionMap ω (X j)) = f ^ (j : ℕ) * v ^ ((j : ℕ) - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
    have hj : Nat.toPNat' (k + 1) = j := by
      apply PNat.eq
      simp [Nat.toPNat'_coe, hk]
    have he := row_residue_powers M hf h₁ hstep k
    change ev (compositionMap ω (X (Nat.toPNat' (k + 1)))) = f ^ (k + 1) * v ^ k at he
    rw [hj] at he
    simpa only [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel] using he
  have he : ev.comp (compositionMap ω) =
      MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * v ^ ((j : ℕ) - 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hM j
  change (ev.comp (compositionMap ω)) R = f ^ (n : ℕ) * Polynomial.aeval v (rowCollapse R)
  rw [he]
  exact rowCollapse_specialize hR f v

/-- At degree `b + 1`, the exact row-collapse top excludes the narrow weight `a - b*m`
once the actual residue is realized by a scaling family. -/
theorem narrow_residue_obstruction [CharZero K] {R : Lambda} {n : ℕ+}
    (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ))
    (hTop : R.coeff (Finsupp.single n 1) ≠ 0)
    {a b m : ℕ} (hn : (n : ℕ) = b + 1) (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) {v : RatFunc K} {c : K} (hc : c ≠ 0)
    (hscale : Polynomial.aeval v (Polynomial.map (algebraMap ℚ K) (rowCollapse R)) =
      RatFunc.C c * (RatFunc.X : RatFunc K) ^ ((a : ℤ) - (b : ℤ) * (m : ℤ))) :
    False := by
  have hbmul : (b : ℤ) ∣ (b : ℤ) * (m : ℤ) := dvd_mul_right _ _
  have hbd (h : (b : ℤ) ∣ (a : ℤ) - (b : ℤ) * (m : ℤ)) : False := by
    have ha : (b : ℤ) ∣ (a : ℤ) := by
      convert dvd_add h hbmul using 1 <;> ring
    have hu := hcop.symm.isUnit_of_dvd ha
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
    omega
  have hd : (a : ℤ) - (b : ℤ) * (m : ℤ) ≠ 0 := by
    intro he
    apply hbd
    rw [he]
    exact dvd_zero _
  apply hbd
  have h := graded_residue_dvd_of_weight hc hd hscale
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
    rowCollapse_natDegree hR hTop, hn, Nat.add_sub_cancel] at h

/-- An actual transported child gives the narrow obstruction as soon as its residue has the
arithmetic transcendence property. The signed scale identity follows from the actual fine map,
the cleared ratio, and the actual source two-row relations. -/
theorem narrow_exclude_at_child [CharZero K] {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) {V W : Diagram} (hV : IsConnectedSkew V)
    (hW : IsConnectedSkew W) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hchild : cellSchur (η.compose W) ∣ normalizerDiagonal ω)
    (ev : Lambda →ₐ[ℚ] K)
    (hunit : ∀ A : Lambda, IsBelow η.period.toNat A → A ≠ 0 → ev A ≠ 0)
    (hzero : ev (cellSchur (η.compose W)) = 0) (hf : ev (cellSchur ω.E) ≠ 0)
    (htrans : Transcendental ℚ
      (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2))
    {R P : Lambda} {n : ℕ+} {a b : ℕ} (hn : (n : ℕ) = b + 1) (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) (hR : R.IsWeightedHomogeneous rowWeight (n : ℕ))
    (hTop : R.coeff (Finsupp.single n 1) ≠ 0)
    (hP : P.IsWeightedHomogeneous degWeight
      (a + span V + (b + 1) * (CornerGluing.diagramInterior V).card))
    (hEq : LowRatio η.period.toNat (compositionMap η P) (compositionMap ω R)) :
    False := by
  obtain ⟨σ, hlow, hsc⟩ := actual_fine_scaling hη ev hunit
  let F := RatFunc K
  let x : F := RatFunc.X
  let k := a + span V + (b + 1) * (CornerGluing.diagramInterior V).card
  let f := cellSchur ω.E
  let e : K →+* F := algebraMap K F
  have hex {J : Diagram} (hJ : IsConnectedSkew J) :
      σ (cellSchur (η.compose J)) =
      x ^ J.card * e (ev (cellSchur (η.compose J))) := by
    let N := fullNormalizer η J
    have hN := fullNormalizer_mem_supported hη J
    have hN0 := hunit N hN (SkewRibbonPeriod.fullNormalizer_ne_zero hη J)
    have h := hsc (cellSchur J) J.card (isWeightedHomogeneous_cellSchur hJ.1)
    rw [compositionMap_cellSchur hη hJ, map_mul, hlow _ hN, map_mul, map_mul] at h
    change e (ev N) * σ (cellSchur (η.compose J)) =
      x ^ J.card * (e (ev N) * e (ev (cellSchur (η.compose J)))) at h
    apply mul_left_cancel₀ (show e (ev N) ≠ 0 from (map_ne_zero e).2 hN0)
    calc
      _ = x ^ J.card * (e (ev N) * e (ev (cellSchur (η.compose J)))) := h
      _ = _ := by ring
  have hfσ : σ f = x ^ V.card * e (ev f) := by
    change σ (cellSchur ω.E) = x ^ V.card * e (ev (cellSchur ω.E))
    rw [← hinner]
    exact hex hV
  have hfσ0 : σ f ≠ 0 := by
    rw [hfσ]
    exact mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) ((map_ne_zero e).2 hf)
  obtain ⟨Z', hZ'⟩ := hchild
  have hZev : ev (normalizerDiagonal ω) = 0 := by rw [hZ', map_mul, hzero, zero_mul]
  have hZσ : σ (normalizerDiagonal ω) = 0 := by
    rw [hZ', map_mul, hex hW, hzero, map_zero, mul_zero, zero_mul]
  have hRnz : ev (compositionMap ω R) ≠ 0 := by
    rw [source_residue_row_collapse hω ev hZev hf hR]
    apply mul_ne_zero (pow_ne_zero _ hf)
    have hQ : rowCollapse R ≠ 0 := by
      intro hQ
      have hz := rowCollapse_coeff_top hR
      rw [hQ, Polynomial.coeff_zero] at hz
      exact hTop hz.symm
    intro he
    apply hQ
    apply transcendental_iff_injective.mp htrans
    simpa only [map_zero] using he
  obtain ⟨A, B, hAl, hBl, hA0, hB0, hAB⟩ := hEq
  have hBe := hunit B hBl hB0
  let c := ev A * ev (compositionMap η P) / (ev B * ev f ^ (n : ℕ))
  have hEval := congrArg ev hAB
  rw [map_mul, map_mul] at hEval
  have hcn : c ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero hBe (pow_ne_zero _ hf))
    rw [hEval]
    exact mul_ne_zero hBe hRnz
  let v : F := σ (compositionMap ω (X 2)) / (σ f) ^ 2
  have hRσ := source_residue_row_collapse hω σ hZσ hfσ0 hR
  have hσ := congrArg σ hAB
  simp only [map_mul] at hσ
  rw [hlow _ hAl, hlow _ hBl, hsc P k hP, hRσ] at hσ
  change e (ev A) * (x ^ k * e (ev (compositionMap η P))) =
    e (ev B) * ((σ f) ^ (n : ℕ) * Polynomial.aeval v (rowCollapse R)) at hσ
  rw [hfσ, mul_pow, ← pow_mul] at hσ
  have hw : (a : ℤ) - (b : ℤ) * (span V : ℤ) = (k : ℤ) - ((V.card * (n : ℕ) : ℕ) : ℤ) := by
    have hVcard := CornerGluing.card_eq_span_add_interior hV.1
    change V.card = span V + (CornerGluing.diagramInterior V).card at hVcard
    dsimp only [k]
    rw [hn, hVcard]
    push_cast
    ring
  apply narrow_residue_obstruction hR hTop hn hb hcop hcn (v := v)
  rw [Polynomial.aeval_map_algebraMap, hw, zpow_sub₀ (show x ≠ 0 from RatFunc.X_ne_zero),
    zpow_natCast, zpow_natCast, ← RatFunc.algebraMap_eq_C]
  dsimp only [c]
  change Polynomial.aeval v (rowCollapse R) =
    e (ev A * ev (compositionMap η P) / (ev B * ev f ^ (n : ℕ))) *
      (x ^ k / x ^ (V.card * (n : ℕ)))
  rw [map_div₀, map_mul, map_mul, map_pow, div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero ((map_ne_zero e).2 hBe)
    (pow_ne_zero _ ((map_ne_zero e).2 hf)))
    (pow_ne_zero _ (show x ≠ 0 from RatFunc.X_ne_zero)))).2
  linear_combination -hσ

end GradedResidue

/-- The original short quotients force the narrow inventory to be uniform. The proof uses
arithmetic transcendence in the residue of an actual transported child. -/
theorem narrow_inventory_of_residue_arithmetic {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hw : ω.width < η.period.toNat)
    (hu : 0 < η.width) {a b s r t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hst : t ≤ s)
    (hclock : s * ω.period.toNat = r * η.period.toNat)
    (ht : (CornerGluing.diagramInterior D).card = t)
    (hspanD : span D - t = (s - t) + (b + 1))
    (hspanC : span C = r + (a + span V)) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    {R : Lambda} {n : ℕ+} (hn : (n : ℕ) = b + 1)
    (hR : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hRnot : ¬ X 1 ∣ R)
    (hTop : R.coeff (Finsupp.single n 1) ≠ 0) :
    Plan.IsRibbon V ∧ corner C = cellSchur V ^ t := by
  have hcorner := narrow_candidate_corner hω hη hD hC hV hD₂ hC₂ hV₂ hparent hinner hdis ht hw
  apply narrow_uniform_of_corner_one hV hcorner
  by_contra hΓ
  obtain ⟨W, hWmem, hWc, hq, hspan, hchild, hnot⟩ :=
    narrow_residue_prime hω hη hV hV₂ hu hinner hw hΓ
  have hW := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hWmem
  let ξ := cellSchur (η.compose W)
  have hξ : Prime ξ := (irreducible_cellSchur_connected hWc).prime
  let I : Ideal Lambda := Ideal.span ({ξ} : Set Lambda)
  letI : I.IsPrime := (Ideal.span_singleton_prime hξ.ne_zero).mpr hξ
  let S := Lambda ⧸ I
  let L := FractionRing S
  letI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℚ S).injective
  letI : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective S L)
  let lift : S →ₐ[ℚ] L :=
    { toRingHom := algebraMap S L
      commutes' := fun q => DFunLike.congr_fun (Subsingleton.elim
        ((algebraMap S L).comp (algebraMap ℚ S)) (algebraMap ℚ L)) q }
  let ev := lift.comp (Ideal.Quotient.mkₐ ℚ I)
  have hker (F : Lambda) : ev F = 0 ↔ ξ ∣ F := by
    change algebraMap S L (Ideal.Quotient.mk I F) = 0 ↔ _
    constructor
    · intro h
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact IsFractionRing.injective S L (h.trans (map_zero (algebraMap S L)).symm)
    · intro h
      have hz : Ideal.Quotient.mk I F = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
      rw [hz, map_zero]
  have hunit (F : Lambda) (hFl : IsBelow η.period.toNat F) (hF0 : F ≠ 0) : ev F ≠ 0 := by
    let j : ℕ+ := ⟨span (η.compose W), by omega⟩
    have hd : degreeOf j ξ = 1 := degreeOf_cellSchur_span hWc j rfl
    have hdF : degreeOf j F = 0 := degreeOf_zero_of_supported hFl
      (show ¬ (j : ℕ) < η.period.toNat from not_lt.mpr hq.le)
    exact fun h => not_dvd_of_low_degree j hd hdF hF0 ((hker F).1 h)
  have hzero : ev ξ = 0 := (hker ξ).2 dvd_rfl
  have hf : ev (cellSchur ω.E) ≠ 0 := fun h => hnot ((hker _).1 h)
  have hRwt : R.IsWeightedHomogeneous rowWeight (n : ℕ) := by
    have hcard := CornerGluing.card_eq_span_add_interior hD.1
    change D.card = span D + (CornerGluing.diagramInterior D).card at hcard
    have hsize : D.card - s = t + (n : ℕ) := by omega
    have hR0 : R ≠ 0 := fun h => hTop (by simp [h])
    have hX0 : (X (1 : ℕ+) : Lambda) ^ t ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    have hx := (isWeightedHomogeneous_X ℚ degWeight (1 : ℕ+)).pow t
    have hx' : ((X (1 : ℕ+) : Lambda) ^ t).IsWeightedHomogeneous degWeight t := by
      simpa [degWeight, Nat.nsmul_eq_mul] using hx
    have hy := (mixedOp_homogeneous (ω.period : ℚ) (ordTheta ω : ℚ) hs
      (isWeightedHomogeneous_cellSchur hD.1)).1
    rw [hR, hsize] at hy
    obtain ⟨j, hj⟩ := exists_isWeightedHomogeneous_of_mul hR0 hX0 (by rw [mul_comm]; exact hy)
    have h := (hx'.mul hj).inj_right (mul_ne_zero hX0 hR0) hy
    rw [Nat.add_left_cancel h] at hj
    exact hj
  obtain ⟨T, hT0, _, _, hT⟩ := original_candidate_short_quotient hω hη hoω hoη hD hC hV
    hparent hinner hs hr hclock hR hRnot
  have hray := narrow_high_ratio hω hη hoω hoη hD hC hV hV₂ hparent hinner hw hs hr hclock
    ht hst hR hT
  obtain ⟨P, hP0, hTP, hratio⟩ := cancel_narrow_ancestor hη hV hT0 (s - t) hray
  rw [hTP] at hT
  have hP := narrow_candidate_residue_weight hC hV hr hspanD hspanC hcorner hP0 hT
  exact narrow_exclude_at_child hω hη hV hW hinner hchild ev hunit hzero hf
    (narrow_domino_residue_transcendental hω hη hw hWc hq hspan ev hker hf)
    hn hb hcop hRwt hTop hP hratio

end ProbeResidueReduction
end SkewPeriodComparison
