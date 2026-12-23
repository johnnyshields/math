-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentEntry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentEntry.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentEntry.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptyParentSkewAssembly
import SkewPeriodComparison.EmptyParentWide
import SkewPeriodComparison.EmptyParentNonribbon
import SkewPeriodComparison.OrdinaryWideResidue
import SkewPeriodComparison.NarrowSquareCapAssembly
import SkewPeriodComparison.RootedTransport
import SkewCornerDescent.FullWindowProper
import SkewCornerDescent.FullWindowInheritedBoundary

/-!
# Empty-candidate beta entry

The actual inherited child comes from `prop:beta-reduction`. The wide and narrow ribbon-child
branches of `prop:empty-parent-entry` use lower restoration and key invariance to land that child.
The empty ribbon inner instead produces smaller rooted probes without a literal landing.
-/

noncomputable section

namespace SkewPeriodComparison.EmptyParentEntry

section Current

open Finset SkewGluing SkewMarkedFactor SkewRibbonPeriod MvPolynomial
open SkewCornerDescent.Matrix OutsideHighRay ProbeHighRayRealization

private abbrev κ (D : Diagram) : Lambda := cellSchur (CornerGluing.diagramInterior D)

private theorem empty_factors {η : MarkedInner} (hη : η.IsLegalEmpty) :
    normalizerRow η = 1 ∧ normalizerColumn η = 1 ∧ normalizerDiagonal η = κ η.E := by
  have he : ¬ (toCornerMark η).W.Nonempty := by
    change ¬ η.W.Nonempty
    simp [hη.2]
  rw [normalizerRow_eq hη.1, normalizerColumn_eq hη.1, normalizerDiagonal_eq hη.1]
  simp only [CornerGluing.MarkedInner.normalA, CornerGluing.MarkedInner.normalB,
    CornerGluing.MarkedInner.normalC, dite_eq_right he]
  exact ⟨trivial, trivial,
    (skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hη.1.1.1.1)).symm⟩

private theorem empty_full_normalizer {η : MarkedInner} (hη : η.IsLegalEmpty) (Y : Diagram) :
    fullNormalizer η Y = κ η.E ^ (Y.card - span Y) := by
  have ho : η.IsOrdinary := by simp [MarkedInner.IsOrdinary, hη.case_a, AttachCase.IsMixed]
  obtain ⟨hA, hB, hZ⟩ := empty_factors hη
  rw [fullNormalizer, signExponent_ordinary ho, pow_zero, one_mul, normalizationFactor,
    hA, hB, hZ, one_pow, one_pow, one_mul, one_mul]

private theorem order_empty_corner {η : MarkedInner} (hη : η.IsLegalEmpty)
    {Y : Diagram} (hY : IsConnectedSkew Y) {A : Lambda} (hA : Prime A) :
    let α := (primeOrder A (κ η.E) : ℤ)
    ((Y.card - span Y : ℕ) : ℤ) * α + (primeOrder A (κ (η.compose Y)) : ℤ) =
      (span Y : ℤ) * α + (primeOrder A (compositionMap η (κ Y)) : ℤ) := by
  let K := κ η.E
  obtain ⟨e, he, h⟩ := EmptyParentCross.composition_corner hη.1 hY
  change fullNormalizer η Y * κ (η.compose Y) =
    C e * (K * (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ (span Y - 1) *
      compositionMap η (κ Y)) at h
  obtain ⟨hRow, hCol, hDiag⟩ := empty_factors hη
  have hSpan : 1 ≤ span Y := Finset.card_pos.mpr (hY.2.1.image content)
  rw [empty_full_normalizer hη, hRow, hCol, hDiag, one_mul, one_mul, ← pow_succ',
    Nat.sub_add_cancel hSpan] at h
  have hK : K ≠ 0 := Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hη.1.1.1.1)
  have hYc : κ Y ≠ 0 := Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hY.1)
  have hΦY : compositionMap η (κ Y) ≠ 0 := fun h =>
    hYc (compositionMap_injective hη.1 (h.trans (map_zero _).symm))
  have hYn : κ (η.compose Y) ≠ 0 := Plan.MarkFacts.cellSchur_ne_zero
    (CornerGluing.IsSkew.interior (hη.1.isConnectedSkew_compose hY).1)
  have hUnit : IsUnit (C e : Lambda) := (IsUnit.mk0 e he).map C
  have hNo : ¬ A ∣ C e := fun hd => hA.not_isUnit (isUnit_of_dvd_unit hd hUnit)
  have hOrd := congrArg (primeOrder A) h
  rw [primeOrder_mul hA (pow_ne_zero _ hK) hYn,
    primeOrder_mul hA (C_ne_zero.mpr he) (mul_ne_zero (pow_ne_zero _ hK) hΦY),
    primeOrder_mul hA (pow_ne_zero _ hK) hΦY,
    primeOrder_pow hA, primeOrder_pow hA, primeOrder_eq_zero_of_not_dvd hNo, zero_add] at hOrd
  dsimp only
  exact_mod_cast hOrd

private theorem narrow_source_rows {ω η : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    (hη : η.IsLegalEmpty) {D Y V : Diagram} (hD : IsConnectedSkew D)
    (hY : IsConnectedSkew Y) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hY₂ : 2 ≤ Y.card) (hV₂ : 2 ≤ V.card)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hw₀ : 0 < ω.width) (hw : ω.width < η.period.toNat)
    (hSpan : span Y ≤ span V * span D)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hIn : cellSchur (η.compose V) = cellSchur ω.E) :
    (D.image Prod.fst).card = (CornerGluing.diagramInterior D).card + 1 := by
  let μ := toCornerMark ω
  let hμ := toCornerMark_isLegal hω
  let A := μ.normalA hμ
  let B := μ.normalB hμ
  let Θ := μ.normalTheta hμ
  let Z := μ.normalC hμ
  let f := cellSchur ω.E
  let K := κ η.E
  let Φ := compositionMap η
  let t := (CornerGluing.diagramInterior D).card
  let r := (D.image Prod.fst).card - 1 - t
  let c := (D.image Prod.snd).card - 1 - t
  let N := span D - t
  let ν (P : Lambda) : ℤ := primeOrder A P
  let α := ν K
  obtain ⟨hA, hAs⟩ := hμ.normalA_irreducible_span hw₀
  obtain ⟨_, hB₀, hZ₀, hΘ₀⟩ := hμ.normal_factors_ne_zero
  have hF₀ : f ≠ 0 := Plan.MarkFacts.cellSchur_ne_zero hω.1.1.1
  have hK₀ : K ≠ 0 := Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hη.1.1.1.1)
  have hφnz {P : Lambda} (hP : P ≠ 0) : Φ P ≠ 0 := fun he =>
    hP (compositionMap_injective hη.1 (he.trans (map_zero _).symm))
  have hφV₀ := hφnz (P := cellSchur V) (Plan.MarkFacts.cellSchur_ne_zero hV.1)
  have hφΓ₀ := hφnz (P := κ V)
    (Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hV.1))
  have hmul {P Q : Lambda} (hP : P ≠ 0) (hQ : Q ≠ 0) : ν (P * Q) = ν P + ν Q := by
    dsimp [ν]
    rw [primeOrder_mul hA.prime hP hQ, Nat.cast_add]
  have hpow (P : Lambda) (i : ℕ) : ν (P ^ i) = (i : ℤ) * ν P := by
    dsimp [ν]
    rw [primeOrder_pow hA.prime, Nat.cast_mul]
  have hAone : ν A = 1 := by
    change (primeOrder A A : ℤ) = 1
    exact_mod_cast (primeOrder_self (show Prime A from hA.prime))
  have hΘnot : ¬ A ∣ Θ := by
    intro hh
    have he := polynomialSpan_le_of_dvd hΘ₀ hh
    rw [hAs] at he
    have hle : (μ.width : ℤ) ≤ (polynomialSpan Θ : ℤ) := by exact_mod_cast he
    have hθ : (polynomialSpan Θ : ℤ) ≤ max 0 ((μ.width : ℤ) - 1) := hμ.normalTheta_span_le
    have hpos : (0 : ℤ) < μ.width := by exact_mod_cast (show 0 < μ.width from hw₀)
    omega
  have hOrd : μ.case = .a ∨ μ.case = .b := by
    have he : ω.case = .a ∨ ω.case = .b := by
      cases he : ω.case <;> simp_all [MarkedInner.IsOrdinary, AttachCase.IsMixed]
    rcases he with he | he
    · exact Or.inl (by simp [μ, toCornerMark, toCornerCase, he])
    · exact Or.inr (by simp [μ, toCornerMark, toCornerCase, he])
  have hΘzero : ν Θ = 0 := by simp [ν, primeOrder_eq_zero_of_not_dvd hΘnot]
  have hBzero : ν B = 0 := by
    have he : ¬ A ∣ B := EmptyParentBands.mark_not_dvd_hat hμ hw₀ hOrd
    change (primeOrder A B : ℤ) = 0
    exact_mod_cast (primeOrder_eq_zero_of_not_dvd he)
  have hE : κ ω.E = Θ * Z := by
    have he := hμ.interiorSchur_single_normalization
    rw [cornerCellSchur_eq] at he
    exact he
  have hEqE := interiorSchur_eq_of_cellSchur_eq (hη.1.isConnectedSkew_compose hV) hω.1.1 hIn
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hEqE
  change κ (η.compose V) = κ ω.E at hEqE
  rw [hE] at hEqE
  have hEqPar := interiorSchur_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (hη.1.isConnectedSkew_compose hY) hPar
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hEqPar
  have hs := SkewPeriodComparison.corner_transport hμ hD hD₂
  rw [hμ.discrete_child_product hD hdis, cornerCellSchur_eq, toCornerMark_compose,
    cornerCellSchur_eq, CornerGluing.MarkedInner.transportScalar] at hs
  obtain ⟨hRows, hCols, hInt⟩ := SkewPeriodComparison.discrete_interior_counts hD hdis
  rw [hRows, hCols, hInt] at hs
  change κ (ω.compose D) = Θ * A ^ r * B ^ c * Z ^ N * f ^ t at hs
  have hsOrd := congrArg ν (hEqPar.symm.trans hs)
  have nz₁ := mul_ne_zero hΘ₀ (pow_ne_zero r hA.ne_zero)
  have nz₂ := mul_ne_zero nz₁ (pow_ne_zero c hB₀)
  rw [hmul (mul_ne_zero nz₂ (pow_ne_zero N hZ₀)) (pow_ne_zero t hF₀),
    hmul nz₂ (pow_ne_zero N hZ₀), hmul nz₁ (pow_ne_zero c hB₀),
    hmul hΘ₀ (pow_ne_zero r hA.ne_zero), hpow, hpow, hpow, hpow,
    hΘzero, hAone, hBzero, mul_one, mul_zero, zero_add, add_zero] at hsOrd
  change ν (κ (η.compose Y)) = (r : ℤ) + (N : ℤ) * ν Z + (t : ℤ) * ν f at hsOrd
  have hVord := order_empty_corner hη hV hA.prime
  have hYord := order_empty_corner hη hY hA.prime
  change (((V.card - span V : ℕ) : ℤ) * α) + ν (κ (η.compose V)) =
    (span V : ℤ) * α + ν (Φ (κ V)) at hVord
  change (((Y.card - span Y : ℕ) : ℤ) * α) + ν (κ (η.compose Y)) =
    (span Y : ℤ) * α + ν (Φ (κ Y)) at hYord
  rw [hEqE, hmul hΘ₀ hZ₀, hΘzero, zero_add] at hVord
  have hRaw : Φ (cellSchur V) = K ^ (V.card - span V) * f := by
    rw [compositionMap_cellSchur hη.1 hV, empty_full_normalizer hη, hIn]
  have hg := congrArg ν hRaw
  rw [hmul (pow_ne_zero _ hK₀) hF₀, hpow] at hg
  change ν (Φ (cellSchur V)) = ((V.card - span V : ℕ) : ℤ) * α + ν f at hg
  have hPr := ProbeResidueReduction.narrow_candidate_corner hω hη.1 hD hY hV
    hD₂ hY₂ hV₂ hPar hIn hdis (t := t) rfl hw
  change κ Y = cellSchur V ^ t * κ V ^ N at hPr
  have hOrdY : ν (Φ (κ Y)) = (t : ℤ) * ν (Φ (cellSchur V)) + (N : ℤ) * ν (Φ (κ V)) := by
    rw [hPr, map_mul, map_pow, map_pow,
      hmul (pow_ne_zero _ hφV₀) (pow_ne_zero _ hφΓ₀), hpow, hpow]
  rw [hOrdY, hg, hsOrd] at hYord
  have hwtY := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hY.1)
  have hwtV := isWeightedHomogeneous_cellSchur hV.1
  have hwti := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  change (κ Y).IsWeightedHomogeneous degWeight _ at hwtY
  rw [hPr] at hwtY
  have hArea := hwtY.inj_right
    (mul_ne_zero (pow_ne_zero _ (Plan.MarkFacts.cellSchur_ne_zero hV.1))
      (pow_ne_zero _ (Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hV.1))))
    ((hwtV.pow t).mul (hwti.pow N))
  have hYarea := CornerGluing.card_eq_span_add_interior hY.1
  have hVarea := CornerGluing.card_eq_span_add_interior hV.1
  change Y.card = span Y + (CornerGluing.diagramInterior Y).card at hYarea
  change V.card = span V + (CornerGluing.diagramInterior V).card at hVarea
  have hA₁ : Y.card - span Y = V.card * t + (V.card - span V) * N := by
    have hy : Y.card - span Y = (CornerGluing.diagramInterior Y).card := by omega
    have hv : V.card - span V = (CornerGluing.diagramInterior V).card := by omega
    rw [hy, hv]
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_comm] using hArea
  have hExp := (SkewPeriodComparison.corner_transport_exponents hD hD₂).1
  have hDt : t ≤ span D := by
    have h := (SkewPeriodComparison.corner_transport_exponents hD hD₂).2.2
    change CornerGluing.span (CornerGluing.diagramInterior D) = t at hInt
    rw [hInt] at h
    change t + 2 ≤ span D at h
    omega
  have hh : (t : ℤ) + N = span D := by dsimp [N]; omega
  have hvA : (V.card : ℤ) = ((V.card - span V : ℕ) : ℤ) + span V := by omega
  rw [hA₁, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hvA] at hYord
  have hz : (r : ℤ) + ((span D : ℤ) * span V) * α = (span Y : ℤ) * α := by
    linear_combination hYord - (N : ℤ) * hVord - (span V : ℤ) * α * hh
  have hle : (span Y : ℤ) ≤ (span D : ℤ) * span V := by
    rw [mul_comm]
    exact_mod_cast hSpan
  have ha : 0 ≤ α := by dsimp [α, ν]; positivity
  have hle' := mul_le_mul_of_nonneg_right hle ha
  have hr : r = 0 := by omega
  rw [hRows] at hExp
  dsimp [r, t] at hr
  omega

end Current

open Finset SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private abbrev coreMark (ω : MarkedInner) : GluingCore.MarkedInner :=
  (toCornerMark ω).toGluing

private theorem compose_core (ω : MarkedInner) (D : Diagram) :
    (coreMark ω).compose D = ω.compose D :=
  ((toCornerMark ω).toGluing_compose D).trans (toCornerMark_compose ω D)

private theorem schur_core {D : Diagram} (hD : IsConnectedSkew D) :
    cellSchur D = GluingCore.cellSchur D :=
  (cellSchur_eq_corner hD).trans (CornerGluing.cellSchur_eq_gluing D hD.1)

private abbrev coreChart (D : Diagram) (ω : MarkedInner) : GluingCore.Chart :=
  ⟨D, coreMark ω⟩

/-- The lower assertions used to land an already rooted inherited child. -/
abbrev LowerLanding (n : ℕ) : Prop :=
  ∀ E : Diagram, GluingCore.IsConnectedSkew E → E.card < n →
    RootRestoration (GluingCore.cellSchur E) ∧
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur E)

private theorem land_empty_child {ω η : MarkedInner} {V : Diagram} {n : ℕ}
    (hE : IsConnectedSkew ω.E) (hV : IsConnectedSkew V)
    (hmin : (coreChart V η).IsSourceMinimal (coreChart V η).parent)
    (hEq : GluingCore.cellSchur (coreChart V η).parent = GluingCore.cellSchur ω.E)
    (hArea : ω.E.card < n) (hLower : LowerLanding n) :
    ∃ V' : Diagram, IsConnectedSkew V' ∧ cellSchur V' = cellSchur V ∧
      ((∃ z, ω.E = SkewGluing.translate z (η.compose V')) ∨
        (∃ z, ω.rotate.E = SkewGluing.translate z (η.compose (SkewGluing.rotate V')))) := by
  let χ := coreChart V η
  have hχ : GluingCore.connectedClass (GluingCore.cellSchur ω.E) χ.parent :=
    ⟨hmin.1.2.2.2.isConnectedSkew_compose hmin.1.1, hEq⟩
  have hEC : GluingCore.connectedClass (GluingCore.cellSchur ω.E) ω.E := ⟨hE, rfl⟩
  have hf := (restoration_and_key_iff (GluingCore.cellSchur ω.E)).mp (hLower ω.E hE hArea)
  obtain ⟨ψ, hψ, ⟨z, hz⟩, hmark, hS, -⟩ :=
    GluingCore.exists_transfer_chart hmin.1 ((hf χ.parent χ hχ hmin ω.E).mp hEC)
  have hψc : IsConnectedSkew ψ.D := hψ.1
  have hS' : cellSchur ψ.D = cellSchur V :=
    (schur_core hψc).trans (hS.trans (schur_core hV).symm)
  refine ⟨ψ.D, hψc, hS', ?_⟩
  change ω.E = GluingCore.translate z (ψ.ω.compose ψ.D) at hz
  change ψ.ω = coreMark η ∨ ψ.ω = (coreMark η).rotate at hmark
  rcases hmark with h | h
  · left
    rw [h, compose_core] at hz
    exact ⟨z, hz⟩
  · right
    rw [h] at hz
    have hr := congrArg GluingCore.rotate hz
    rw [GluingCore.rotate_translate_eq,
      ← GluingCore.MarkedInner.rotate_compose hψ.1.2.1 (coreMark η).rotate,
      GluingCore.MarkedInner.rotate_rotate, compose_core] at hr
    exact ⟨-z, hr⟩

private theorem rotate_ordinary {ω : MarkedInner} (h : ω.IsOrdinary) : ω.rotate.IsOrdinary := by
  cases he : ω.case <;>
    simp_all [SkewGluing.MarkedInner.IsOrdinary, MarkedInner.rotate_case,
      AttachCase.rotate, AttachCase.IsMixed]

private theorem rotate_parent {ω η : MarkedInner} {D C : Diagram}
    (hD : IsConnectedSkew D)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C)) :
    cellSchur (ω.rotate.compose (SkewGluing.rotate D)) = cellSchur (η.compose C) := by
  rw [MarkedInner.rotate_compose hD.2.1 ω, cellSchur_rotate]
  exact hPar

private theorem rotate_discrete {D : Diagram} (hD : IsConnectedSkew D)
    (hdis : CornerGluing.HasDiscreteInterior D) :
    CornerGluing.HasDiscreteInterior (SkewGluing.rotate D) := by
  have hr := isConnectedSkew_rotate hD
  apply CornerGluing.discrete_of_cellSchur_interior hr
  have hs : CornerGluing.span (SkewGluing.rotate D) = CornerGluing.span D := span_rotate
  rw [Chart.card_rotate, hs, ← CornerGluing.cellSchur_interior_of_discrete hD hdis]
  exact interiorSchur_eq_of_cellSchur_eq hr hD (cellSchur_rotate D)

private theorem rotate_interior_card (D : Diagram) (hD : IsConnectedSkew D) :
    (CornerGluing.diagramInterior (SkewGluing.rotate D)).card =
      (CornerGluing.diagramInterior D).card := by
  have h := CornerGluing.card_eq_span_add_interior hD.1
  have h' := CornerGluing.card_eq_span_add_interior (isConnectedSkew_rotate hD).1
  have hs : CornerGluing.span (SkewGluing.rotate D) = CornerGluing.span D := span_rotate
  rw [Chart.card_rotate, hs] at h'
  omega

private theorem ribbon_carries {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (he : cellSchur V' = cellSchur V) (h : CornerGluing.diagramInterior V = ∅) :
    CornerGluing.diagramInterior V' = ∅ := by
  apply Finset.card_eq_zero.mp
  have hcard := card_eq_of_cellSchur_eq hV hV'.1 he
  have hspan := span_eq_of_cellSchur_eq hV' hV he
  change CornerGluing.span V' = CornerGluing.span V at hspan
  have ho := CornerGluing.card_eq_span_add_interior hV.1
  have hn := CornerGluing.card_eq_span_add_interior hV'.1
  rw [h, card_empty] at ho
  omega

private theorem ribbon_rotates {V : Diagram} (hV : IsConnectedSkew V)
    (h : CornerGluing.diagramInterior V = ∅) :
    CornerGluing.diagramInterior (SkewGluing.rotate V) = ∅ :=
  ribbon_carries hV (isConnectedSkew_rotate hV) (cellSchur_rotate V) h

private theorem empty_period {n : ℕ} (U : CornerGluing.Profile n) :
    (emptyMarkH U.cells).period = (CornerGluing.span U.cells : ℤ) :=
  (show (emptyMarkH U.cells).IsLegalEmpty from
    ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩).span_eq.symm

private theorem exclude_empty_root {n : ℕ} (U : CornerGluing.Profile n) {Y O T : Diagram}
    (hmin : (coreChart Y (emptyMarkH U.cells)).IsSourceMinimal
      (coreChart Y (emptyMarkH U.cells)).parent)
    (hnl : ¬ GluingCore.LineInner (coreMark (emptyMarkH U.cells)))
    (hT : IsConnectedSkew T) (hT₂ : 2 ≤ T.card) (hO : IsConnectedSkew O) (hO₂ : 2 ≤ O.card)
    {z : ℤ × ℤ} (hroot : U.cells = SkewGluing.translate z ((emptyMarkH T).compose O))
    {d : ℕ} (hd : 0 < d) (hs : span T = d)
    (hdiv : (d : ℤ) ∣ (emptyMarkH U.cells).period)
    (hlt : (d : ℤ) < (emptyMarkH U.cells).period) : False := by
  let ξ := coreMark (emptyMarkH T)
  have hξ : ξ.IsLegal := (toCornerMark_isLegal (emptyMarkH_isLegal hT)).toGluing
  have hξE : ξ.E = T := rfl
  have hξper : ξ.period = (d : ℤ) := by
    have he : (emptyMarkH T).IsLegalEmpty := ⟨emptyMarkH_isLegal hT, rfl⟩
    change (emptyMarkH T).period = _
    rw [← he.span_eq]
    change (span T : ℤ) = _
    exact_mod_cast hs
  have hE : (coreChart Y (emptyMarkH U.cells)).ω.E = GluingCore.translate z (ξ.compose O) := by
    change U.cells = GluingCore.translate z ((coreMark (emptyMarkH T)).compose O)
    rw [compose_core]
    exact hroot
  obtain ⟨γ, hγ, cγ, hperiod⟩ := hmin.1.lift_inner_root hξ (hξE.symm ▸ hT₂) hO hO₂ hE
    (by rwa [hξper])
  have hq := hmin.period_dvd hnl hγ cγ
  change (emptyMarkH U.cells).period ∣ γ.period at hq
  rw [hperiod, hξper] at hq
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  exact (not_lt_of_ge (Int.le_of_dvd hd' hq)) hlt

private theorem wide_landed_false {n : ℕ} (U : CornerGluing.Profile n)
    {ω : MarkedInner} {Y V : Diagram} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    (hmin : (coreChart Y (emptyMarkH U.cells)).IsSourceMinimal
      (coreChart Y (emptyMarkH U.cells)).parent)
    (hnl : ¬ GluingCore.LineInner (coreMark (emptyMarkH U.cells)))
    (hV : IsConnectedSkew V) {z : ℤ × ℤ}
    (hLanding : ω.E = SkewGluing.translate z ((emptyMarkH U.cells).compose V))
    (hpq : (emptyMarkH U.cells).period < ω.period)
    (hnd : ¬ (emptyMarkH U.cells).period ∣ ω.period) (hw : span U.cells ≤ ω.width) :
    False := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hq : η.period.toNat = span U.cells := by rw [empty_period U]; rfl
  have hw' : η.period.toNat ≤ ω.width := hq.symm ▸ hw
  obtain ⟨O, hI, hIs, hO, hOs, -, ⟨t, hroot⟩, hline⟩ :=
    EmptyParentWide.wide_ordinary hω ho hη hV hLanding hpq hnd hw'
  let p := ω.period.toNat
  let q := η.period.toNat
  let d := Nat.gcd p q
  have hp₀ : 0 < p := by have := hω.period_pos; omega
  have hq₀ : 0 < q := period_toNat_pos_of_empty hη
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp₀
  have hdq : d ∣ q := Nat.gcd_dvd_right p q
  have hdl : d < q := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hq₀ hdq) fun he => hnd ?_
    have hd' : d ∣ p := Nat.gcd_dvd_left p q
    rw [he] at hd'
    rw [← hη.1.period_toNat_cast, ← hω.period_toNat_cast]
    exact_mod_cast hd'
  by_cases hd1 : d = 1
  · exact hnl (hline hd1)
  let I := (SkewGluing.normalize U.cells).filter (fun x => 0 ≤ content x ∧ content x < (d : ℤ))
  have hIs' : span I = d := hIs
  have hI₂ : 2 ≤ I.card := calc
    _ ≤ d := by omega
    _ = span I := hIs'.symm
    _ ≤ _ := Finset.card_image_le
  have hO₂ : 2 ≤ O.card := by
    obtain ⟨k, hk⟩ := hdq
    have hk₂ : 2 ≤ k := by
      by_contra! hn
      have h := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
      rw [mul_one, ← hk] at h
      omega
    have he : 2 ≤ span O := by
      change span O = q / d at hOs
      rwa [hOs, hk, Nat.mul_div_cancel_left k hd]
    exact he.trans Finset.card_image_le
  exact exclude_empty_root U hmin hnl hI hI₂ hO hO₂ hroot hd hIs
    (by rw [← hη.1.period_toNat_cast]; exact_mod_cast hdq)
    (by rw [← hη.1.period_toNat_cast]; exact_mod_cast hdl)

section Narrow

open CornerGluing (diagramInterior)

/-- The complete marked bands and their two exact corner powers in a landed reading. -/
abbrev NarrowCaps {n : ℕ} (U : CornerGluing.Profile n) (ω : MarkedInner) (hω : ω.IsLegal)
    (hW : ω.W.Nonempty) (b v : ℕ) : Prop :=
  let μ := toCornerMark ω
  let hμ := toCornerMark_isLegal hω
  (μ.E.filter (fun x => CornerGluing.minContent μ.E ≤ content x ∧
    content x < CornerGluing.minContent μ.E + μ.width) = μ.W) ∧
  (μ.E.filter (fun x => CornerGluing.minContent μ.E + μ.period ≤ content x ∧
    content x < CornerGluing.minContent μ.E + μ.period + μ.width) = μ.upper) ∧
  μ.normalTheta hμ = (μ.normalB hμ) ^ 2 ∧
  μ.normalB hμ = CornerGluing.cellSchur (diagramInterior μ.W) (hμ.isSkew_mark hW).interior ∧
  ∃ L : Lambda, CornerGluing.cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b ∧
    μ.normalB hμ = L ^ v

private theorem span_compose_nat {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) :
    span (ω.compose D) = span D * ω.period.toNat + ω.width := by
  have he := MarkedInner.span_compose hD h
  rw [← h.period_toNat_cast] at he
  exact_mod_cast he

private theorem section_sums {D : Diagram} (hdis : CornerGluing.HasDiscreteInterior D)
    (W : BandLattice) (P : ProbeOutsideBoard D (W.t + 1))
    (hGrid : SectionGrid W P) {b : ℕ} (hB : W.a = b) (hM : W.m = 1) :
    let k := ∑ i ∈ range (W.t + 1), W.k i
    W.t + 1 ≤ k ∧ span D = 1 + b * k := by
  constructor
  · simpa using (Finset.sum_le_sum (s := range (W.t + 1)) (f := fun _ => 1)
      (g := W.k) (fun i _ => W.k_pos i))
  · have he := OrdinaryNarrowFinish.source_span_on_grid W P
      (OutsideDeterminant.heightTwo_of_discrete P.translation P.diagram_eq hdis) hGrid
    simpa only [BandLattice.span, BandLattice.sink, BandLattice.source, hB, hM] using he

/-- The narrow ribbon-child caps are square after literal landing. The section grid and the
actual two parents supply the normalized row witness and the cap balance. -/
theorem narrow_caps_of_landing {n a b d v : ℕ} (U : CornerGluing.Profile n)
    {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary) (hW : ω.W.Nonempty)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card)
    (hY : IsConnectedSkew Y) (hY₂ : 2 ≤ Y.card)
    (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hrib : diagramInterior V = ∅)
    {z : ℤ × ℤ} (hLanding : ω.E = SkewGluing.translate z ((emptyMarkH U.cells).compose V))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht₀ : 0 < (diagramInterior D).card)
    (hb : 2 ≤ b) (ha : 0 < a) (hd : 0 < d) (hv : 0 < v) (hvb : v < b)
    (hcop : a.Coprime b) (hp : ω.period = (a : ℤ) * d) (hq : span U.cells = b * d)
    (hwidth : ω.width = v * d) (hPar : cellSchur (ω.compose D) =
      cellSchur ((emptyMarkH U.cells).compose Y))
    (W : BandLattice) (P : ProbeOutsideBoard D (W.t + 1)) (hGrid : SectionGrid W P)
    (hB : W.a = b) (hM : W.m = 1) (ht : (diagramInterior D).card = W.t) :
    NarrowCaps U ω hω hW b v := by
  let η := emptyMarkH U.cells
  let μ := toCornerMark ω
  let hμ := toCornerMark_isLegal hω
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hηNat : η.period.toNat = span U.cells := by rw [empty_period U]; rfl
  have hωNat : ω.period.toNat = a * d := by
    have hh : (ω.period.toNat : ℤ) = ((a * d : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hω.period_toNat_cast, hp]
    exact Int.ofNat.inj hh
  have hclock : b * ω.period.toNat = a * η.period.toNat := by rw [hωNat, hηNat, hq]; ring
  have hwq : ω.width < span U.cells := by
    rw [hwidth, hq]
    exact Nat.mul_lt_mul_of_pos_right hvb hd
  have hw₀ : 0 < ω.width := hwidth.symm ▸ Nat.mul_pos hv hd
  have hIn : cellSchur ω.E = cellSchur (η.compose V) := by
    rw [hLanding, SkewGluing.cellSchur_translate]
  have hsE : span ω.E = span V * span U.cells := by
    rw [hLanding, span_translate, span_compose_empty hη hV, hηNat]
  have hsE' : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← hω.period_toNat_cast] at h
    exact_mod_cast h
  have hRelation : a + v = b * span V := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = ω.period.toNat + ω.width := by rw [hωNat, hwidth, Nat.add_mul]
      _ = span V * span U.cells := hsE'.symm.trans hsE
      _ = _ := by rw [hq]; ring
  have hvCoprime : v.Coprime b := by
    have hgb := Nat.gcd_dvd_right v b
    have hgv := Nat.gcd_dvd_left v b
    have h₁ : v.gcd b ∣ a + v := by rw [hRelation]; exact dvd_mul_of_dvd_left hgb _
    have hga : v.gcd b ∣ a := (Nat.dvd_add_iff_left hgv).mpr h₁
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hga hgb)
  obtain ⟨hk, hDspan⟩ := section_sums hdis W P hGrid hB hM
  let k := ∑ i ∈ range (W.t + 1), W.k i
  have hk' : W.t + 1 ≤ k := hk
  have hDspan' : span D = 1 + b * k := hDspan
  have htk : 2 * (diagramInterior D).card ≤ b * k := by
    rw [ht]
    exact (Nat.mul_le_mul_left 2 (by omega : W.t ≤ k)).trans (Nat.mul_le_mul_right k hb)
  have hCspan : span Y = span V + a * k := by
    have hPa := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
      (hη.1.isConnectedSkew_compose hY) hPar
    rw [span_compose_nat hω hD, span_compose_empty hη hY, hDspan'] at hPa
    apply Nat.eq_of_mul_eq_mul_right (period_toNat_pos_of_empty hη)
    calc
      _ = (1 + b * k) * ω.period.toNat + ω.width := hPa.symm
      _ = (ω.period.toNat + ω.width) + (b * ω.period.toNat) * k := by ring
      _ = _ := by rw [← hsE', hsE, hclock, hηNat]; ring
  have hOrd : μ.case = .a ∨ μ.case = .b := by
    have he : ω.case = .a ∨ ω.case = .b := by
      cases h : ω.case <;> simp_all [SkewGluing.MarkedInner.IsOrdinary, AttachCase.IsMixed]
    rcases he with he | he
    · exact Or.inl (by simp [μ, toCornerMark, toCornerCase, he])
    · exact Or.inr (by simp [μ, toCornerMark, toCornerCase, he])
  let η' := CornerGluing.emptyMarkH U.cells
  let hη' := CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells
  have hPar' : CornerGluing.cellSchur (μ.compose D) (hμ.connected_compose hD).1 =
      CornerGluing.cellSchur (η'.compose Y) (hη'.connected_compose hY).1 := by
    rw [cornerCellSchur_eq, cornerCellSchur_eq, show μ.compose D = ω.compose D from
      toCornerMark_compose ω D, show η'.compose Y = η.compose Y from toCornerMark_compose η Y]
    exact hPar
  obtain ⟨F, G, hG, hCross⟩ := EmptyParentCross.normalized_cross_of_sections U hω ho hw₀ hwq
    hY hY₂ hV hm hrib hIn hdis hb ha hclock W P hGrid hB hM ht hPar
  exact (EmptyParentBands.narrow_landed_parent_bands U hμ hOrd hW hD hY hD₂ hY₂ hdis
    hV hm hrib z hLanding hvb hvCoprime hRelation hq hwidth hDspan' hCspan ht₀ htk
    hPar' F G hG hCross).2

private theorem boundary_window_root {n b d v : ℕ} (U : CornerGluing.Profile (n + 1))
    {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    {V : Diagram} (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hr : diagramInterior V = ∅)
    {z : ℤ × ℤ} (hLanding : ω.E = SkewGluing.translate z ((emptyMarkH U.cells).compose V))
    (hb : 2 ≤ b) (hd : 0 < d) (hv : v + 1 = b)
    (hq : span U.cells = b * d) (hw : ω.width = v * d)
    (hI : (diagramInterior U.cells).Nonempty) (hCaps : NarrowCaps U ω hω hW b v) :
    ∃ T : Diagram, CornerGluing.IsConnectedSkew T ∧ CornerGluing.span T = d ∧
      (CornerGluing.emptyMarkH T).IsLegal ∧ 2 ≤ T.card ∧
      (∃ x ∈ T, ∃ y ∈ T, x.1 ≠ y.1 ∧ x.2 ≠ y.2) ∧
      2 ≤ (CornerGluing.horizontalRow b).card ∧ 2 ≤ (SkewCornerDescent.verticalColumn b).card ∧
      (U.cells = (CornerGluing.emptyMarkH T).compose (CornerGluing.horizontalRow b) ∨
        U.cells = (CornerGluing.emptyMarkH T).compose (SkewCornerDescent.verticalColumn b)) := by
  let μ := toCornerMark ω
  let hμ := toCornerMark_isLegal hω
  have hXi : U.xi 0 = (b : ℤ) * d := by
    rw [← U.topVar_coe, ← U.span_cells_eq_topVar]
    exact_mod_cast hq
  have hWidth : (μ.width : ℤ) = (v : ℤ) * d := by
    change (ω.width : ℤ) = _
    exact_mod_cast hw
  have hVb : (v : ℤ) + 1 = (b : ℤ) := by exact_mod_cast hv
  have hδ : (0 : ℤ) < d := by exact_mod_cast hd
  have hCut : U.xi 0 - μ.width = (d : ℤ) := by rw [hXi, hWidth, ← hVb]; ring
  have hLow : ((b : ℤ) - 1) * d = μ.width := by rw [hWidth, ← hVb]; ring
  have hNarrow : (μ.width : ℤ) < U.xi 0 := by omega
  have hCard : V.card = CornerGluing.span V := by
    rw [CornerGluing.card_eq_span_add_interior hV.1, hr, card_empty, add_zero]
  let step := SquareCapNestedChain.overlapStep U V μ
  obtain ⟨hstep, hwin, -⟩ := SquareCapNestedChain.nested_source_frames U hμ hV hCard hm z hLanding
    hNarrow hCaps.1 hCaps.2.1 b
  have hStep : CornerGluing.content step = (d : ℤ) := hstep.trans hCut
  have hWindow : SkewCornerDescent.upperFullWindow U.cells b (d : ℤ) =
      CornerGluing.translate step (SkewCornerDescent.lowerFullWindow U.cells b (d : ℤ)) := by
    unfold SkewCornerDescent.upperFullWindow SkewCornerDescent.lowerFullWindow
    rw [hLow, ← hXi, ← hCut]
    exact hwin
  have hMax : CornerGluing.maxContent U.cells = (b : ℤ) * d - 1 := by
    rw [U.maxContent_cells, hXi]
  obtain ⟨hcut, hj⟩ := SkewCornerDescent.fullWindow_period_ordinary_boundary
    U.isConnectedSkew_cells b hb (d : ℤ) hδ step hStep U.minContent_cells hMax hWindow
  obtain ⟨T, hT, hspan, hlegal, hcard, hnonline, hrow, hcol, hroot⟩ :=
    SkewCornerDescent.fullWindow_boundary_proper_root U.isConnectedSkew_cells b hb (d : ℤ)
      hδ step hStep U.minContent_cells hMax hWindow hcut hj hI
  have hmark : toCornerMark (emptyMarkH T) = CornerGluing.emptyMarkH T := rfl
  have hspan' : CornerGluing.span T = d := hspan.trans (Int.toNat_natCast d)
  exact ⟨T, hT, hspan',
    hmark ▸ toCornerMark_isLegal hlegal, hcard, hnonline, hrow, hcol,
    by simpa only [← toCornerMark_compose, hmark] using hroot⟩

set_option maxHeartbeats 1000000 in -- Elaborate the two dependent corner-profile interfaces.
private theorem narrow_landed_false {n a b d v : ℕ} (U : CornerGluing.Profile (n + 1))
    {ω : MarkedInner} {D Y V : Diagram} (hω : (Chart.mk D ω).IsProperLegal) (ho : ω.IsOrdinary)
    (hη : (Chart.mk Y (emptyMarkH U.cells)).IsProperLegal)
    (hmin : (coreChart Y (emptyMarkH U.cells)).IsSourceMinimal
      (coreChart Y (emptyMarkH U.cells)).parent)
    (hnl : ¬ GluingCore.LineInner (coreMark (emptyMarkH U.cells)))
    (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hr : diagramInterior V = ∅)
    {z : ℤ × ℤ} (hLanding : ω.E = SkewGluing.translate z ((emptyMarkH U.cells).compose V))
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht₀ : 0 < (diagramInterior D).card)
    (hI : (diagramInterior U.cells).Nonempty)
    (hb : 2 ≤ b) (ha : 0 < a) (hd : 0 < d) (hv : 0 < v) (hvb : v < b)
    (hcop : a.Coprime b) (hp : ω.period = (a : ℤ) * d) (hq : span U.cells = b * d)
    (hw : ω.width = v * d) (hPar : cellSchur (ω.compose D) =
      cellSchur ((emptyMarkH U.cells).compose Y))
    (W : BandLattice) (P : ProbeOutsideBoard D (W.t + 1)) (hGrid : SectionGrid W P)
    (hB : W.a = b) (hM : W.m = 1) (ht : (diagramInterior D).card = W.t) :
    False := by
  let hωl : ω.IsLegal := hω.2.2.2
  have hW : ω.W.Nonempty := by
    by_contra hn
    have hh := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hn)
    rw [hw] at hh
    exact (Nat.mul_pos hv hd).ne' hh
  have hpN : ω.period.toNat = a * d := by
    have hh : (ω.period.toNat : ℤ) = ((a * d : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hωl.period_toNat_cast, hp]
    exact Int.ofNat.inj hh
  have hqN : (emptyMarkH U.cells).period.toNat = b * d := by
    rw [empty_period U]
    exact hq
  have hclock : b * ω.period.toNat = a * (emptyMarkH U.cells).period.toNat := by
    rw [hpN, hqN]
    ring
  have hroot :=
    if h : v + 2 ≤ b then
      NarrowSquareCapAssembly.narrow_square_cap_root U hωl ho hW hη.1 hη.2.1 hV hm hr z
        hLanding hdis hI hd hv h ha hcop hclock hq hw W P hGrid hB hM ht hPar
    else
      boundary_window_root U hωl hW hV hm hr hLanding hb hd (by omega) hq hw hI
        (narrow_caps_of_landing U hωl ho hW hω.1 hω.2.1 hη.1 hη.2.1 hV hm hr hLanding hdis
          ht₀ hb ha hd hv hvb hcop hp hq hw hPar W P hGrid hB hM ht)
  obtain ⟨T, hT, hs, -, hT₂, -, hRow₂, hCol₂, hR⟩ := hroot
  have hqZ : (emptyMarkH U.cells).period = (b : ℤ) * d := by
    rw [empty_period U]
    exact_mod_cast hq
  have hdiv : (d : ℤ) ∣ (emptyMarkH U.cells).period := by rw [hqZ]; exact dvd_mul_left _ _
  have hlt : (d : ℤ) < (emptyMarkH U.cells).period := by
    calc
      (d : ℤ) = 1 * d := (one_mul _).symm
      _ < (b : ℤ) * d := mul_lt_mul_of_pos_right
        (by exact_mod_cast (show 1 < b by omega)) (by exact_mod_cast hd)
      _ = _ := hqZ.symm
  rcases hR with hR | hR
  · exact exclude_empty_root U hmin hnl hT hT₂
      (CornerGluing.isConnectedSkew_horizontalRow (by omega)) hRow₂
      (z := 0) (by
        rw [SkewGluing.translate_zero]
        exact hR.trans (toCornerMark_compose (emptyMarkH T) _)) hd hs hdiv hlt
  · exact exclude_empty_root U hmin hnl hT hT₂
      (SkewCornerDescent.verticalColumn_isConnectedSkew (by omega)) hCol₂
      (z := 0) (by
        rw [SkewGluing.translate_zero]
        exact hR.trans (toCornerMark_compose (emptyMarkH T) _)) hd hs hdiv hlt

end Narrow

/-- A normalized source-row fraction witness, in the cleared form used by the residue
and square-cap arguments. -/
abbrev NormalizedProbe {n : ℕ} (U : CornerGluing.Profile n) (ω : MarkedInner)
    (hω : ω.IsLegal) (b : ℕ) : Prop :=
  let Q := (toCornerMark ω).compose (CornerGluing.horizontalRow (b + 1))
  let hQ := (toCornerMark_isLegal hω).isConnectedSkew_compose_horizontalRow_all
    (Nat.le_add_left 1 b)
  let β := (CornerGluing.emptyMarkH U.cells).rowSchur
    (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
  let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
  ∃ F G : Lambda, G ≠ 0 ∧
    SquareCapRoot.normalizedRowEval β K G *
        algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
      algebraMap Lambda (FractionRing Lambda)
        (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) *
        SquareCapRoot.normalizedRowEval β K F

/-- The normalized source-row probe uses actual beta ancestry and sections, not literal
landing. The narrow no-zero-join argument handles nonribbon inherited components. -/
theorem normalized_probe_after_beta {n a b d : ℕ} (U : CornerGluing.Profile n)
    {ω : MarkedInner} {D Y V : Diagram}
    (hSource : (Chart.mk D ω).IsProperLegal) (hOrd : ω.IsOrdinary)
    (hCandidate : (Chart.mk Y (emptyMarkH U.cells)).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur ((emptyMarkH U.cells).compose Y))
    (hIn : cellSchur ω.E = cellSchur ((emptyMarkH U.cells).compose V))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht₀ : 0 < (CornerGluing.diagramInterior D).card)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hm : 2 ≤ span V) (hw₀ : 0 < ω.width) (hb : 2 ≤ b) (ha : 0 < a) (hd : 0 < d)
    (hcop : a.Coprime b) (hp : ω.period.toNat = a * d)
    (hq : (emptyMarkH U.cells).period.toNat = b * d)
    (hnd : ¬ (emptyMarkH U.cells).period ∣ ω.period) :
    NormalizedProbe U ω hSource.2.2.2 b := by
  classical
  let η := emptyMarkH U.cells
  let p := ω.period.toNat
  let q := η.period.toNat
  have hω : ω.IsLegal := hSource.2.2.2
  have hη : η.IsLegalEmpty := ⟨hCandidate.2.2.2, rfl⟩
  have hV : IsConnectedSkew V :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hCandidate.1.1) hVmem
  have hqPos : 0 < q := period_toNat_pos_of_empty hη
  have hpZ : ω.period = (a : ℤ) * d := hω.period_toNat_cast.symm.trans (by exact_mod_cast hp)
  have hqZ : η.period = (b : ℤ) * d := hη.1.period_toNat_cast.symm.trans (by exact_mod_cast hq)
  have hclock : b * p = a * q := by
    rw [show p = a * d from hp, show q = b * d from hq]
    ring
  obtain ⟨⟨W, P, hGrid, hB, hM, ht⟩, -⟩ :=
    CornerSpacingResponses.beta_grid_and_buffer hSource hCandidate hPar hIn.symm hdis ht₀
      hVmem hb (by exact_mod_cast hd) hcop.isCoprime hpZ hqZ
  let k := ∑ i ∈ range (W.t + 1), W.k i
  obtain ⟨hk, hDspan⟩ := section_sums hdis W P hGrid hB hM
  have hk₂ : 2 ≤ k := by have := W.t_pos; change W.t + 1 ≤ k at hk; omega
  have hsE : p + ω.width = span V * q := by
    have h := hω.1.span_eq
    rw [← hω.period_toNat_cast] at h
    have he : span ω.E = p + ω.width := by exact_mod_cast h
    rw [← he, span_eq_of_cellSchur_eq hω.1.1 (hη.1.isConnectedSkew_compose hV) hIn,
      span_compose_empty hη hV]
  have hYspan : span Y = span V + a * k := by
    have h := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hSource.1)
      (hη.1.isConnectedSkew_compose hCandidate.1) hPar
    rw [span_compose_nat hω hSource.1, span_compose_empty hη hCandidate.1, hDspan] at h
    apply Nat.eq_of_mul_eq_mul_right hqPos
    calc
      span Y * q = (1 + b * k) * p + ω.width := h.symm
      _ = (p + ω.width) + (b * p) * k := by ring
      _ = _ := by rw [hsE, hclock]; ring
  have hRows : (D.image Prod.fst).card = (CornerGluing.diagramInterior D).card + 1 := by
    by_cases hw : q ≤ ω.width
    · exact OrdinaryWideResidue.wide_source_row_count hω hη.1 hSource.1 hCandidate.1
        hV hSource.2.1 hCandidate.2.1 hdis hPar hIn.symm hw hnd
    · have hSpan : span Y ≤ span V * span D := by
        have hA : a * d ≤ (span V * b) * d := calc
          _ = p := hp.symm
          _ ≤ p + ω.width := Nat.le_add_right _ _
          _ = span V * q := hsE
          _ = _ := by rw [show q = b * d from hq, Nat.mul_assoc]
        have h := Nat.mul_le_mul_right k (Nat.le_of_mul_le_mul_right hA hd)
        rw [hYspan, hDspan]
        calc
          _ ≤ span V + span V * b * k := Nat.add_le_add_left h _
          _ = _ := by ring
      exact narrow_source_rows hω hOrd hη hSource.1 hCandidate.1 hV hSource.2.1
        hCandidate.2.1 (hm.trans Finset.card_image_le) hdis hw₀ (lt_of_not_ge hw)
        hSpan hPar hIn.symm
  let l (i : Fin (W.t + 1)) := W.k i
  have hl (i : Fin (W.t + 1)) : 0 < l i ∧ (P.length i : ℕ) = 1 + b * l i := by
    refine ⟨W.k_pos i, ?_⟩
    rw [hGrid.diagonal, hB, hM]
  have hlSum : ∑ i, l i = k := by simp only [k, l, Fin.sum_univ_eq_sum_range]
  obtain ⟨r, hr, hLen, hSum⟩ := EmptyParentCross.source_board_row_lengths P
    (hRows.trans (congrArg (· + 1) ht)) l hl hlSum
  have hShift : a * (k - 1) ≤ Y.card := calc
    _ ≤ a * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ span Y := by rw [hYspan]; exact Nat.le_add_left _ _
    _ ≤ _ := Finset.card_image_le
  exact EmptyParentCross.normalized_source_row_cross U hω hOrd hSource.1 hCandidate.1
    hdis ht₀ hRows hb ha hk₂ hclock hDspan hShift P.profile P.translation P.diagram_eq r hr hLen
    hSum hPar

private theorem ribbon_inner_false {n a b : ℕ} (U : CornerGluing.Profile n)
    (hU : GaugeExample.IsRibbon U.cells) {ω : MarkedInner} {D Y V : Diagram}
    (hSource : (Chart.mk D ω).IsProperLegal) (hOrd : ω.IsOrdinary)
    (hCandidate : (Chart.mk Y (emptyMarkH U.cells)).IsProperLegal)
    (hmin : (coreChart D ω).IsSourceMinimal (coreChart D ω).parent)
    (hnl : ¬ GluingCore.LineInner (coreMark ω))
    (hPar : cellSchur (ω.compose D) = cellSchur ((emptyMarkH U.cells).compose Y))
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hIn : cellSchur ω.E = cellSchur ((emptyMarkH U.cells).compose V))
    (hDis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    {d : ℤ} (hba : b < a) (hb : 2 ≤ b) (hd : 0 < d) (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hp : ω.period = a * d) (hq : (emptyMarkH U.cells).period = b * d)
    (hlt : (emptyMarkH U.cells).period < ω.period)
    (hKeys : ∀ E : Diagram, GluingCore.IsConnectedSkew E → E.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur E)) : False := by
  let η := emptyMarkH U.cells
  let J := CornerGluing.horizontalRow (b + 1)
  obtain ⟨B, _, hJ, hB, -, -, -, hMate, -, -, hArea⟩ :=
    EmptyParentSkewAssembly.empty_ribbon_skew_assembly U hU hSource hOrd hCandidate
      hPar hVmem hIn hDis ht hba hb hd hcop hp hq
  let ψ := coreChart B η
  have hψ : ψ.IsProperLegal :=
    ⟨hB.1, hB.2.1, hB.2.2.1, (toCornerMark_isLegal hB.2.2.2).toGluing⟩
  have hX := hJ.2.2.2.isConnectedSkew_compose hJ.1
  have hY := hB.2.2.2.isConnectedSkew_compose hB.1
  have hSMate : GluingCore.cellSchur ((coreMark ω).compose J) = GluingCore.cellSchur ψ.parent := by
    change GluingCore.cellSchur ((coreMark ω).compose J) =
      GluingCore.cellSchur ((coreMark η).compose B)
    rw [compose_core, compose_core]
    exact (schur_core hX).symm.trans (hMate.symm.trans (schur_core hY))
  have hK := hKeys (ω.compose J) hX hArea
  have hK' : GluingCore.RootedKeyInvariance (GluingCore.cellSchur ((coreMark ω).compose J)) := by
    rwa [compose_core]
  exact (rooted_finish_not_lt hmin hnl hJ.1 hJ.2.1 hψ hSMate hK') hlt

private theorem one_row_profile_line (U : CornerGluing.Profile 0) :
    GluingCore.LineInner (coreMark (emptyMarkH U.cells)) := by
  left
  refine ⟨0, ?_⟩
  rintro ⟨r, c⟩ h
  obtain ⟨i, hi, -, -⟩ := CornerGluing.Profile.mem_cells.mp h
  have hi0 : (i : ℕ) = 0 := by have := i.isLt; omega
  exact hi.symm.trans (by exact_mod_cast hi0)

set_option maxHeartbeats 1000000 in -- Elaborate the literal and rotated section interfaces.
/-- The strict discrete-source comparison with an ordinary source and an empty candidate
is impossible. The inherited child is extracted before the case split. Lower key invariance
finishes the skew-quotient branch; restoration is needed only for literal landing. -/
theorem empty_parent_entry {n : ℕ} (U : CornerGluing.Profile n)
    {ω : MarkedInner} {D Y : Diagram}
    (hSource : (Chart.mk D ω).IsProperLegal) (hOrd : ω.IsOrdinary)
    (hCandidate : (Chart.mk Y (emptyMarkH U.cells)).IsProperLegal)
    (hminω : (coreChart D ω).IsSourceMinimal (coreChart D ω).parent)
    (hminη : (coreChart Y (emptyMarkH U.cells)).IsSourceMinimal
      (coreChart Y (emptyMarkH U.cells)).parent)
    (hnlω : ¬ GluingCore.LineInner (coreMark ω))
    (hnlη : ¬ GluingCore.LineInner (coreMark (emptyMarkH U.cells)))
    (hPar : cellSchur (ω.compose D) = cellSchur ((emptyMarkH U.cells).compose Y))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : (emptyMarkH U.cells).period < ω.period)
    (hnd : ¬ (emptyMarkH U.cells).period ∣ ω.period)
    (hLower : LowerLanding (ω.compose D).card) :
    False := by
  cases n with
  | zero => exact (hnlη (one_row_profile_line U)).elim
  | succ n =>
    let η := emptyMarkH U.cells
    let χ := coreChart D ω
    let ψ := coreChart Y η
    have hω : ω.IsLegal := hSource.2.2.2
    have hη : η.IsLegalEmpty := ⟨hCandidate.2.2.2, rfl⟩
    have hF := hω.isConnectedSkew_compose hSource.1
    have hC := hη.1.isConnectedSkew_compose hCandidate.1
    have hParG : GluingCore.cellSchur χ.parent = GluingCore.cellSchur ψ.parent := by
      change GluingCore.cellSchur ((coreMark ω).compose D) =
        GluingCore.cellSchur ((coreMark η).compose Y)
      rw [compose_core, compose_core]
      exact (schur_core hF).symm.trans (hPar.trans (schur_core hC))
    obtain ⟨V, hVmem, hV, hInnerG, hSpan, -, hBeta⟩ :=
      GluingCore.beta_reduction (χ := χ) (ψ := ψ) hminω hminη hParG hlt hnlη hdis (card_pos.mp ht)
    change GluingCore.cellSchur ω.E = GluingCore.cellSchur ((coreMark η).compose V) at hInnerG
    have hVcomp := hη.1.isConnectedSkew_compose hV
    have hIn : cellSchur ω.E = cellSchur (η.compose V) := by
      rw [compose_core] at hInnerG
      exact (schur_core hω.1.1).trans (hInnerG.trans (schur_core hVcomp).symm)
    have hPZ := hω.period_toNat_cast
    have hQZ := hη.1.period_toNat_cast
    have hqPos := period_toNat_pos_of_empty hη
    have hltNat : η.period.toNat < ω.period.toNat := by
      have h : (η.period.toNat : ℤ) < (ω.period.toNat : ℤ) := by rwa [hPZ, hQZ]
      exact_mod_cast h
    have hndNat : ¬ η.period.toNat ∣ ω.period.toNat := fun h =>
      hnd (by simpa only [hPZ, hQZ] using Int.natCast_dvd_natCast.mpr h)
    obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := gcd_data hqPos hltNat hndNat
    have hp' : ω.period = (a : ℤ) * d := hPZ.symm.trans (by exact_mod_cast hp)
    have hq' : η.period = (b : ℤ) * d := hQZ.symm.trans (by exact_mod_cast hq)
    have hUq : span U.cells = b * d := by
      rw [show η.period = (span U.cells : ℤ) from empty_period U] at hq'
      exact_mod_cast hq'
    have hL : ω.period.toNat + ω.width = span V * η.period.toNat := by
      change ω.period + (ω.width : ℤ) = (span V : ℤ) * η.period + 0 at hSpan
      rw [add_zero, ← hPZ, ← hQZ] at hSpan
      exact_mod_cast hSpan
    have hm : 2 ≤ span V := by
      by_contra! hh
      have he := Nat.mul_le_mul_right η.period.toNat (show span V ≤ 1 by omega)
      rw [one_mul, ← hL] at he
      omega
    have hw₀ : 0 < ω.width := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, add_zero] at hL
      apply hndNat
      rw [hL]
      exact dvd_mul_left _ _
    by_cases hU : CornerGluing.diagramInterior U.cells = ∅
    · have hcard := CornerGluing.card_eq_span_add_interior U.isSkew_cells
      rw [hU, card_empty, add_zero] at hcard
      have hR : GaugeExample.IsRibbon U.cells :=
        isRibbon_of_card_eq_span U.isConnectedSkew_cells hcard
      exact (ribbon_inner_false U hR hSource hOrd hCandidate hminω hnlω hPar hVmem hIn
        hdis ht hba hb (by exact_mod_cast hd) hcop.isCoprime hp' hq' hlt
        (fun E hE ha => (hLower E hE ha).2)).elim
    have hUN : (CornerGluing.diagramInterior U.cells).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hU
    have hVmin := (hBeta hm).1
    have hArea : ω.E.card < (ω.compose D).card := by
      have hr := (hBeta hm).2.2
      change ω.E.card < ((coreMark ω).compose D).card at hr
      rwa [compose_core] at hr
    have hLand : ∃ V' : Diagram, IsConnectedSkew V' ∧ cellSchur V' = cellSchur V ∧
      ((∃ z, ω.E = SkewGluing.translate z (η.compose V')) ∨
        (∃ z, ω.rotate.E = SkewGluing.translate z (η.compose (SkewGluing.rotate V')))) :=
      land_empty_child hω.1.1 hV hVmin hInnerG.symm hArea hLower
    by_cases hw : span U.cells ≤ ω.width
    · obtain ⟨V', hV', -, ⟨z, hz⟩ | ⟨z, hz⟩⟩ := hLand
      · exact (wide_landed_false U hω hOrd hminη hnlη hV' hz hlt hnd hw).elim
      · exact (wide_landed_false U (MarkedInner.isLegal_rotate hω) (rotate_ordinary hOrd)
          hminη hnlη (isConnectedSkew_rotate hV') hz
          (by simpa only [MarkedInner.period_rotate] using hlt)
          (by simpa only [MarkedInner.period_rotate] using hnd)
          (by simpa only [MarkedInner.width_rotate] using hw)).elim
    have hN : ω.width < span U.cells := lt_of_not_ge hw
    have hLd : a * d + ω.width = span V * (b * d) := by rwa [hp, hq] at hL
    have hDiv : d ∣ ω.width := by
      apply (Nat.dvd_add_iff_right (show d ∣ a * d from dvd_mul_left _ _)).mpr
      rw [hLd, ← Nat.mul_assoc]
      exact dvd_mul_left _ _
    obtain ⟨v, hvEq⟩ := hDiv
    have hwEq : ω.width = v * d := hvEq.trans (Nat.mul_comm _ _)
    have hv : 0 < v := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, zero_mul] at hwEq
      omega
    have hvb : v < b := by
      apply lt_of_not_ge
      intro hh
      have he := Nat.mul_le_mul_right d hh
      rw [← hwEq, ← hUq] at he
      exact (not_le_of_gt hN) he
    by_cases hR : CornerGluing.diagramInterior V = ∅
    · have finish {μ : MarkedInner} {S T : Diagram}
          (hμ : (Chart.mk S μ).IsProperLegal) (ho : μ.IsOrdinary)
          (hdis' : CornerGluing.HasDiscreteInterior S)
          (ht' : 0 < (CornerGluing.diagramInterior S).card)
          (hpμ : μ.period = ω.period) (hwμ : μ.width = ω.width)
          (hPar' : cellSchur (μ.compose S) = cellSchur (η.compose Y))
          (hIn' : cellSchur μ.E = cellSchur (η.compose V))
          (hT : IsConnectedSkew T) (hmT : 2 ≤ span T)
          (hrT : CornerGluing.diagramInterior T = ∅) {z : ℤ × ℤ}
          (hz : μ.E = SkewGluing.translate z (η.compose T)) : False := by
        have hpμ' := hpμ.trans hp'
        obtain ⟨⟨W, P, hGrid, hBa, hBm, htW⟩, -⟩ :=
          CornerSpacingResponses.beta_grid_and_buffer hμ hCandidate hPar' hIn'.symm
            hdis' ht' hVmem hb (by exact_mod_cast hd) hcop.isCoprime hpμ' hq'
        exact narrow_landed_false U hμ ho hCandidate hminη hnlη hT hmT hrT hz
          hdis' ht' hUN hb (by omega) hd hv hvb hcop hpμ' hUq (hwμ.trans hwEq)
          hPar' W P hGrid hBa hBm htW
      obtain ⟨V', hV', hSV, hLanding⟩ := hLand
      have hs := span_eq_of_cellSchur_eq hV' hV hSV
      have hm' : 2 ≤ span V' := hs.symm ▸ hm
      have hr' := ribbon_carries hV hV' hSV hR
      rcases hLanding with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact (finish hSource hOrd hdis ht rfl rfl hPar hIn hV' hm' hr' hz).elim
      · exact (finish hSource.rotate (rotate_ordinary hOrd) (rotate_discrete hSource.1 hdis)
          (by simpa only [rotate_interior_card D hSource.1] using ht)
          (MarkedInner.period_rotate ω) (MarkedInner.width_rotate ω)
          (rotate_parent hSource.1 hPar)
          (by simpa only [MarkedInner.rotate_E, cellSchur_rotate] using hIn)
          (isConnectedSkew_rotate hV') (by simpa only [span_rotate] using hm')
          (ribbon_rotates hV' hr') hz).elim
    obtain ⟨F, G, hG, hCross⟩ := normalized_probe_after_beta U hSource hOrd hCandidate hPar
      hIn hdis ht hVmem hm hw₀ hb (by omega) hd hcop hp hq hnd
    exact EmptyParentNonribbon.empty_nonribbon U hω hV
      (Finset.nonempty_iff_ne_empty.mpr hR) hv hvb hd hUq hwEq hIn.symm F G hG hCross

end SkewPeriodComparison.EmptyParentEntry

