/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.ChainTransfer
import SkewPeriodComparison.NarrowSquareCapAssembly

/-!
# Hook defects in the narrow square-cap comparison

`thm:chain-transfer`: the normalized cross identity gives a homogeneous preimage.
An admitted hook combination with the same polynomial specialization agrees with that
preimage modulo the entire corner. The shorter overlap modulus is not used here.
-/

namespace SkewPeriodComparison.ChainTransferPrecision

open Finset CornerGluing CornerGluing.MarkedInner MvPolynomial
open SkewCornerDescent SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open ChainTransfer SquareCapRoot
open SquareCapNestedChain (outerEdge overlapStep)

/-- The selected exponent on the narrow corner is obtained from the actual
common corner power, including its multiplicity. -/
theorem corner_power_dvd {D : Diagram} (hD : IsConnectedSkew D) (L K : Lambda)
    {r b : ℕ} (hL : L ≠ 0) (hOrder : primeOrder (cellSchur D hD.1) L = r)
    (hK : K = L ^ b) : (cellSchur D hD.1) ^ (r * b) ∣ K := by
  let ψ := cellSchur D hD.1
  have hp : Prime ψ := (irreducible_cellSchur hD).prime
  have hf := FiniteMultiplicity.of_prime_left hp hL
  have hψ : emultiplicity ψ L = (r : ℕ∞) := by
    change (emultiplicity ψ L).toNat = r at hOrder
    rw [hf.emultiplicity_eq_multiplicity, ENat.toNat_natCast] at hOrder
    rw [hf.emultiplicity_eq_multiplicity, hOrder]
  rw [hK]
  apply pow_dvd_of_le_emultiplicity
  rw [emultiplicity_pow hp, hψ]
  push_cast
  rw [mul_comm]

section Specialization

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem aeval_commute {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (g : ℕ+ → A) (P : Lambda) :
    φ (MvPolynomial.aeval g P) = MvPolynomial.aeval (φ ∘ g) P := by
  have h : φ.comp (MvPolynomial.aeval g) = MvPolynomial.aeval (φ ∘ g) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact DFunLike.congr_fun h P

private theorem aeval_geometric {P : Lambda} {J : ℕ}
    (hP : P.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J) (f u : R) :
    MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * u ^ ((j : ℕ) - 1)) P =
      f ^ J * Polynomial.aeval u (probeSpecialization P) := by
  have hSub : Polynomial.aeval u (probeSpecialization P) =
      MvPolynomial.aeval (fun j : ℕ+ => u ^ ((j : ℕ) - 1)) P := by
    unfold probeSpecialization
    rw [aeval_commute]
    have he : (Polynomial.aeval u ∘
        (fun j : ℕ+ => (Polynomial.X : Polynomial ℚ) ^ ((j : ℕ) - 1))) =
        fun j : ℕ+ => u ^ ((j : ℕ) - 1) := by
      funext j
      simp
    rw [he]
  rw [hSub]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← he]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [show (∑ j ∈ d.support, (j : ℕ) * d j) = ∑ j ∈ d.support, d j * (j : ℕ) by
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _]
  ring

private noncomputable abbrev specialize : Lambda →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval (fun j : ℕ+ => Polynomial.X ^ ((j : ℕ) - 1))

private theorem hook_polynomial {J l : ℕ} (hl : l < J) :
    probeSpecialization (hookProfile J l hl).schur =
      Polynomial.X ^ (J - 1 - l) * (1 - Polynomial.X) ^ l := by
  have hs := hook_specialization specialize.toRingHom (1 : Polynomial ℚ)
    Polynomial.X (fun j => by simp [specialize]) hl
  change probeSpecialization (hookProfile J l hl).schur = _ at hs
  simpa only [one_pow, one_mul] using hs

private theorem hook_geometric (f u : R) {J l : ℕ} (hl : l < J) :
    MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))
        (hookProfile J l hl).schur =
      f ^ J * Polynomial.aeval u (probeSpecialization (hookProfile J l hl).schur) := by
  have h := hook_specialization
    (MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))).toRingHom
    f u (fun j => MvPolynomial.aeval_X _ j) hl
  change MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))
    (hookProfile J l hl).schur = _ at h
  rw [hook_polynomial hl]
  simpa only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
    mul_assoc] using h

private theorem hook_template_geometric (J z : ℕ) (L : Finset ℤ) (c : ℤ → ℚ)
    (hRange : ∀ l ∈ L, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) (f u : R) :
    MvPolynomial.aeval (fun j : ℕ+ => f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))
        (hookTemplate J z L c hRange) =
      f ^ J * Polynomial.aeval u (probeSpecialization (hookTemplate J z L c hRange)) := by
  have hC (r : ℚ) : specialize (C r) = Polynomial.C r := by
    simp [specialize, Polynomial.algebraMap_eq]
  change _ = f ^ J * Polynomial.aeval u (specialize (hookTemplate J z L c hRange))
  unfold hookTemplate
  simp only [map_sum, Finset.mul_sum, map_mul, hC, MvPolynomial.aeval_C, Polynomial.aeval_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hook_geometric]
  change _ * (f ^ J * Polynomial.aeval u (probeSpecialization _)) =
    f ^ J * (algebraMap ℚ R (c j) * Polynomial.aeval u (probeSpecialization _))
  ring

/-- Equality of the specialized polynomials is the cleared admission identity:
for the canonical numerator from the homogeneous preimage, it suffices to
compare at `h_j = X^(j-1)`. No equality of the un-specialized polynomials is needed. -/
theorem hook_defect_dvd (K S : R) (Φ : Lambda →ₐ[ℚ] R) (f u : R)
    (hRows : ∀ j : ℕ+, K ∣ Φ (X j) - f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))
    {J z : ℕ} (L : Finset ℤ) (c : ℤ → ℚ)
    (hRange : ∀ l ∈ L, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J)
    (Q : Lambda) (hQ : Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J)
    (hS : Φ Q = S)
    (hAdmission : probeSpecialization Q = probeSpecialization (hookTemplate J z L c hRange)) :
    K ∣ S - Φ (hookTemplate J z L c hRange) := by
  let π := Ideal.Quotient.mkₐ ℚ (Ideal.span ({K} : Set R))
  have quotient_iff (x y : R) : π x = π y ↔ K ∣ x - y := by
    change Ideal.Quotient.mkₐ ℚ _ x = Ideal.Quotient.mkₐ ℚ _ y ↔ _
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      Ideal.mem_span_singleton]
  have hMap : π.comp Φ =
      MvPolynomial.aeval (fun j : ℕ+ => π f ^ (j : ℕ) * π u ^ ((j : ℕ) - 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_pow] using
      (quotient_iff _ _).mpr (hRows j)
  apply (quotient_iff _ _).mp
  calc
    π S = (π.comp Φ) Q := congrArg π hS.symm
    _ = π f ^ J * Polynomial.aeval (π u) (probeSpecialization Q) := by
      rw [hMap, aeval_geometric hQ]
    _ = (π.comp Φ) (hookTemplate J z L c hRange) := by
      rw [hAdmission, hMap, hook_template_geometric]

end Specialization

section Narrow

noncomputable local instance fractionRatAlgebra :
    Algebra ℚ (FractionRing Lambda) := OreLocalization.instAlgebra

private theorem weighted_cell {D : Diagram} (hD : IsSkew D) :
    (cellSchur D hD).IsWeightedHomogeneous GluingCore.degWeight D.card := by
  rw [cellSchur_eq_gluing]
  exact GluingCore.isWeightedHomogeneous_cellSchur hD

private theorem empty_row_weight {n : ℕ} (U : Profile n) (j : ℕ+) :
    IsWeightedHomogeneous GluingCore.degWeight
      ((emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells) j)
      (U.cells.card * (j : ℕ)) := by
  let η := SkewGluing.emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨SkewGluing.emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have he : SkewRibbonPeriod.toCornerMark η = emptyMarkH U.cells := rfl
  let T := SkewGluing.rowCells 0 (j : ℤ)
  have hTc : SkewGluing.IsConnectedSkew T :=
    SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast j.pos)
  have hTcard : T.card = (j : ℕ) := SkewGluing.card_rowCells (j : ℕ)
  have hTr : SkewGluing.GaugeExample.IsRibbon T := by
    refine ⟨hTc, ?_⟩
    intro x hx hh
    have h1 : x.1 = 0 := (SkewGluing.mem_rowCells.mp hx).1
    have h2 : x.1 + 1 = 0 := (SkewGluing.mem_rowCells.mp hh.2.1).1
    omega
  have hArea := SkewRibbonPeriod.card_compose_empty_ribbon hη.1.1.1 hη.isEmptyMark hTr
  have hRow : horizontalRow j = T := (SkewPeriodComparison.rowCells_eq_horizontalRow (j : ℕ)).symm
  have hC := (emptyMarkH_isLegal U.isConnectedSkew_cells)
    |>.isConnectedSkew_compose_horizontalRow_all j.pos
  change IsWeightedHomogeneous GluingCore.degWeight
    (cellSchur ((emptyMarkH U.cells).compose (horizontalRow j)) hC.1) _
  have hcard := congrArg Finset.card (SkewRibbonPeriod.toCornerMark_compose η T)
  rw [he, hArea, hTcard, Nat.mul_comm] at hcard
  have hcard' : ((emptyMarkH U.cells).compose (horizontalRow j)).card = U.cells.card * j.val := by
    rw [hRow, hcard]
    rfl
  rw [← hcard']
  exact weighted_cell hC.1

private theorem empty_map_eq_aeval {n : ℕ} (U : Profile n) :
    (emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells) =
      MvPolynomial.aeval ((emptyMarkH U.cells).rowSchur
        (emptyMarkH_isLegal U.isConnectedSkew_cells)) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [modifiedCompositionMap, MvPolynomial.bind₁_X_right, modifiedGenerator, MvPolynomial.aeval_X]
  change (if hW : (∅ : Diagram).Nonempty then _ else 1) ^ ((j : ℕ) - 1) * _ = _
  rw [dite_eq_right Finset.not_nonempty_empty, one_pow, one_mul]

/-- The narrow assembly's square corner and normalized cross certificate
produce a homogeneous preimage of the actual source row, not just a rational one. -/
theorem weighted_probe_preimage {n : ℕ} (U : Profile n) {ω : MarkedInner} (hω : ω.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hRibbon : diagramInterior V = ∅)
    (t₀ : ℤ × ℤ) (hLanding : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    {b v d : ℕ} (hvb : v ≤ b) (hUspan : span U.cells = b * d) (hWidth : ω.width = v * d)
    (L F G : Lambda) (hG : G ≠ 0)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b)
    (hHat : ω.normalB hω = L ^ v) (hΘ : ω.normalTheta hω = (ω.normalB hω) ^ 2)
    (hCross :
      let S := ω.compose (horizontalRow (b + 1))
      let hS := hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
      let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * algebraMap Lambda (FractionRing Lambda) (cellSchur S hS.1) =
        algebraMap Lambda (FractionRing Lambda) (cellSchur (diagramInterior S) hS.1.interior) *
          normalizedRowEval β K F) :
    ∃ Q : Lambda, Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) ((b + 1) * span V - v) ∧
      (emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells) Q =
        ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩ := by
  let J := (b + 1) * span V - v
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let S := ω.compose (horizontalRow (b + 1))
  have hS := hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
  have hvm : v ≤ (b + 1) * span V := hvb.trans ((Nat.le_succ b).trans
    (Nat.le_mul_of_pos_right _ (by omega)))
  have hJ : J + v = (b + 1) * span V := Nat.sub_add_cancel hvm
  have hInner := EmptyParentBands.source_inner_corner_of_landing U hω hV
    (hm.trans card_image_le) hRibbon t₀ hLanding
  have hκ : cellSchur (diagramInterior S) hS.1.interior = K ^ J :=
    square_probe_corner hω L K hvm hK hHat hΘ hInner
  have hSpan : span S = span U.cells * J :=
    EmptyParentBands.source_probe_span U hω hV t₀ hLanding hUspan hWidth hJ
  have hArea : S.card = U.cells.card * J := by
    have hh := (weighted_cell U.isSkew_cells.interior).pow J
    rw [← hκ] at hh
    have he := IsWeightedHomogeneous.inj_right (cellSchur_ne_zero _ _)
      (weighted_cell hS.1.interior) hh
    have he' : (diagramInterior S).card = J * (diagramInterior U.cells).card := he
    rw [card_eq_span_add_interior hS.1, hSpan, he',
      card_eq_span_add_interior U.isSkew_cells]
    ring
  have hGrade : (diagramInterior U.cells).card < U.cells.card := by
    have hh := card_eq_span_add_interior U.isSkew_cells
    have hpos : 0 < span U.cells := card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
    omega
  have hSgrade : (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩).IsWeightedHomogeneous
      GluingCore.degWeight (U.cells.card * J) := by
    rw [← hArea]
    exact weighted_cell hS.1
  let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
  let φ : Lambda →+* FractionRing Lambda := algebraMap Lambda (FractionRing Lambda)
  change normalizedRowEval β K G * φ (cellSchur S hS.1) =
    φ (cellSchur (diagramInterior S) hS.1.interior) * normalizedRowEval β K F at hCross
  rw [hκ, map_pow] at hCross
  rw [empty_map_eq_aeval]
  exact actual_weighted_preimage_of_normalized_cross U _ F G hGrade hG
    (empty_row_weight U) (weighted_cell U.isSkew_cells.interior) hSgrade hCross

variable {D : Diagram} {hD : IsConnectedSkew D} (p : SelectedCoordinate D hD)

noncomputable local instance regularRatAlgebra : Algebra ℚ p.RegularRing :=
  OreLocalization.instAlgebra

private theorem local_empty_rows {n t : ℕ} (U : Profile n) (B : Profile t)
    (y : ℤ × ℤ) (hB : originalHorizontalClosure U = translate y B.cells)
    (f : p.RegularRingˣ) (hf : (f : p.RegularRing) = algebraMap Lambda p.RegularRing U.schur)
    (u : p.RegularRing)
    (hu : u = algebraMap Lambda p.RegularRing B.schur * (↑f⁻¹ : p.RegularRing) ^ 2)
    (j : ℕ+) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
      Φ (X j) - (f : p.RegularRing) ^ (j : ℕ) * u ^ ((j : ℕ) - 1) := by
  let φ := algebraMap Lambda p.RegularRing
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let k := (j : ℕ) - 1
  have hs : η.rowSchur hη 2 = B.schur :=
    cellSchur_eq_profile (originalHorizontalClosure_connected U) B y hB
  have h := empty_row_generator_congruence (η := η) ⟨hη, rfl⟩ j
  change K ∣ η.rowSchur hη j * (cellSchur U.cells U.isSkew_cells) ^ (2 * k) -
    (cellSchur U.cells U.isSkew_cells) ^ (j : ℕ) * (η.rowSchur hη 2) ^ k at h
  rw [cellSchur_cells, hs] at h
  have he := map_dvd φ h
  simp only [map_sub, map_mul, map_pow] at he
  have hf' : (f : p.RegularRing) = φ U.schur := hf
  rw [← hf'] at he
  have hh := dvd_mul_of_dvd_left he (((↑f⁻¹ : p.RegularRing) ^ 2) ^ k)
  have hInv : (f : p.RegularRing) ^ 2 * (↑f⁻¹ : p.RegularRing) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [sub_mul, pow_mul (f : p.RegularRing) 2, mul_assoc (φ (η.rowSchur hη j)),
    ← mul_pow, hInv, one_pow, mul_one, mul_assoc, ← mul_pow,
    ← show u = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 from hu] at hh
  dsimp only
  rw [AlgHom.comp_apply, RingHom.toRatAlgHom_apply, empty_map_eq_aeval, MvPolynomial.aeval_X]
  exact hh

/-- Connect the narrow square-cap certificates to the actual localized parent
transfer. For an admitted hook comparison, equality of the specialized
numerators gives the hook-defect divisibility; the selected exponent is
derived from the full corner power. -/
theorem narrow_hook_precision {n a t : ℕ} (U : Profile (n + 1))
    (A : Profile a) (B : Profile t) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hm : 2 ≤ span V)
    (hRibbon : diagramInterior V = ∅) (t₀ x y : ℤ × ℤ)
    (hLanding : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (hA : U.cells ∪ translate (overlapStep U V ω) U.cells = translate x A.cells)
    (hB : originalHorizontalClosure U = translate y B.cells)
    {b v d : ℕ} (hv : 0 < v) (hvb : v ≤ b)
    (hUspan : span U.cells = b * d) (hWidth : ω.width = v * d)
    (L F G : Lambda) (hG : G ≠ 0)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b)
    (hHat : ω.normalB hω = L ^ v) (hΘ : ω.normalTheta hω = (ω.normalB hω) ^ 2)
    {r : ℕ} (hr : 0 < r) (hOrder : primeOrder (cellSchur D hD.1) L = r)
    (hCross :
      let S := ω.compose (horizontalRow (b + 1))
      let hS := hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
      let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * algebraMap Lambda (FractionRing Lambda) (cellSchur S hS.1) =
        algebraMap Lambda (FractionRing Lambda) (cellSchur (diagramInterior S) hS.1.interior) *
          normalizedRowEval β K F) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
    let J := (b + 1) * span V - v
    let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    (cellSchur D hD.1) ^ (r * b) ∣ K ∧
      ∃ Q : Lambda, Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J ∧ Φ Q = S ∧
        ∀ (I : Finset ℤ) (c : ℤ → ℚ)
          (hRange : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J),
          probeSpecialization Q = probeSpecialization (hookTemplate J z I c hRange) →
          φ K ∣ S - Φ (hookTemplate J z I c hRange) ∧
          ∃ f u w : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
            (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
            (w : p.RegularRing) = 1 - (u : p.RegularRing) ∧
            ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order (p.normalSeries
              ((f : p.RegularRing) ^ v * (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b -
                templateValue I c (b - v) u w)) := by
  let φ := algebraMap Lambda p.RegularRing
  let Φ := φ.toRatAlgHom.comp
    ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
  let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
  let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
  let J := (b + 1) * span V - v
  let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  have hb : 0 < b := hv.trans_le hvb
  have hL : L ≠ 0 := by
    intro hz
    have h := hK
    rw [hz, zero_pow hb.ne'] at h
    exact cellSchur_ne_zero _ _ h
  have hPower : (cellSchur D hD.1) ^ (r * b) ∣ K := corner_power_dvd hD L K hL hOrder hK
  have hPrime : cellSchur D hD.1 ∣ K :=
    (dvd_pow_self _ (Nat.mul_pos hr hb).ne').trans hPower
  have hcard : V.card = span V := by
    rw [card_eq_span_add_interior hV.1, hRibbon, card_empty, add_zero]
  obtain ⟨Q, hQ, hImage⟩ := weighted_probe_preimage U hω hV hm hRibbon t₀ hLanding
    hvb hUspan hWidth L F G hG hK hHat hΘ hCross
  have hS : Φ Q = S := congrArg φ hImage
  refine ⟨hPower, Q, hQ, hS, ?_⟩
  intro I c hRange hAdmission
  obtain ⟨f, u, w, hf, hu, hw', hTransfer⟩ :=
    localized_parent_transfer p U A B hω hV hcard hm t₀ x y hLanding hw hLo hHi hA hB
      hPrime hvb I c hRange
  have hΔ : φ K ∣ S - Φ (hookTemplate J z I c hRange) :=
    hook_defect_dvd (φ K) S Φ f u (local_empty_rows p U B y hB f hf u hu)
      I c hRange Q hQ hS hAdmission
  exact ⟨hΔ, f, u, w, hf, hu, hw', localized_hook_defect_exceeds
    (h := h) (z := z) (J := J) p hr hv hvb K hPower f u w _ _ hΔ hTransfer⟩

end Narrow

end SkewPeriodComparison.ChainTransferPrecision
