/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import SkewRestorationBash.CentralPhysicalEnergy
import SkewRestorationBash.CommonCut

/-!
# Regular central derivatives at the physical top raw

`eq:central-laurent-R1` is an identity in the original rational field. The
place used in `eq:central-laurent-R2` is infinity in the actual selected
raw, not the finite residue at the connected Schur pole. The occupied
exceptional row is removed only by reduction of its actual product.
-/

open scoped BigOperators Matrix WithZero

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohRing CohField cohLetters)
open SkewCoframeRigidity.FixedCap (letterField cohLetters_mem_letterField letterDeriv_eq_zero_of_mem
  letterDeriv_mul letterDeriv_apply_letter)
open WithZero (exp)

noncomputable section

noncomputable local instance (priority := 1100) centralLaurentIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

private abbrev OmittedRing (S : ℕ) := MvPolynomial {j : ℕ // j ≠ S} ℚ
private abbrev OmittedField (S : ℕ) := FractionRing (OmittedRing S)

private def splitTopRaw (S : ℕ) : CohRing ≃ₐ[ℚ] Polynomial (OmittedRing S) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe S).symm).trans
    (MvPolynomial.optionEquivLeft ℚ {j : ℕ // j ≠ S})

private def topRawPolynomial (S : ℕ) : CohRing →+* Polynomial (OmittedField S) :=
  (Polynomial.mapRingHom (algebraMap (OmittedRing S) (OmittedField S))).comp
    (splitTopRaw S).toRingHom

private theorem top_raw_polynomial_injective (S : ℕ) : Function.Injective (topRawPolynomial S) :=
  (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp (splitTopRaw S).injective

private def topRawChart (S : ℕ) : CohField →+* RatFunc (OmittedField S) :=
  IsFractionRing.lift (A := CohRing) (g :=
    (algebraMap (Polynomial (OmittedField S)) (RatFunc (OmittedField S))).comp
      (topRawPolynomial S))
    ((IsFractionRing.injective (Polynomial (OmittedField S))
      (RatFunc (OmittedField S))).comp (top_raw_polynomial_injective S))

private theorem top_raw_chart_polynomial (S : ℕ) (f : CohRing) :
    topRawChart S (algebraMap CohRing CohField f) =
      algebraMap (Polynomial (OmittedField S)) (RatFunc (OmittedField S)) (topRawPolynomial S f) :=
  IsFractionRing.lift_algebraMap (A := CohRing) _ f

private theorem top_raw_chart_selected (S : ℕ) :
    topRawChart S (cohLetters S) = RatFunc.X := by
  change topRawChart S (algebraMap CohRing CohField (MvPolynomial.X S)) = _
  rw [top_raw_chart_polynomial]
  simp [topRawPolynomial, splitTopRaw, RatFunc.algebraMap_X]

private theorem top_raw_chart_other (S j : ℕ) (hj : j ≠ S) :
    topRawChart S (cohLetters j) =
      RatFunc.C (algebraMap (OmittedRing S) (OmittedField S) (MvPolynomial.X ⟨j, hj⟩)) := by
  change topRawChart S (algebraMap CohRing CohField (MvPolynomial.X j)) = _
  rw [top_raw_chart_polynomial]
  simp [topRawPolynomial, splitTopRaw, Equiv.optionSubtypeNe_symm_of_ne hj, RatFunc.algebraMap_C]

/-- The field of actual raw rational functions that omit the selected raw. -/
def centralOtherRaws (S : ℕ) : Subfield CohField :=
  Subfield.closure (cohLetters '' {j | j ≠ S})

private theorem low_mem_other {p S : ℕ} (hp : p ≤ S) {x : CohField}
    (hx : x ∈ letterField p) : x ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ hx
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, ne_of_lt (lt_of_lt_of_le hj hp), rfl⟩

/-- The Laurent place of the original field at `h_S = ∞`. Translating `h_S`
by a rational expression omitting `h_S` leaves the same place. -/
def centralInfinity (S : ℕ) : Valuation CohField ℤᵐ⁰ := by
  classical
  exact (RatFunc.inftyValuation (OmittedField S)).comap (topRawChart S)

/-- Rational functions omitting the selected physical raw are regular at its infinity. -/
theorem central_infinity_other {S : ℕ} {x : CohField} (hx : x ∈ centralOtherRaws S) :
    centralInfinity S x ≤ 1 := by
  classical
  let C : OmittedField S →+* RatFunc (OmittedField S) := RatFunc.C
  have h : topRawChart S x ∈ C.fieldRange := by
    induction hx using Subfield.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨_, (top_raw_chart_other S j hj).symm⟩
    | one => rw [map_one]; exact (C.fieldRange).one_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact (C.fieldRange).add_mem ha hb
    | neg _ _ ha => rw [map_neg]; exact (C.fieldRange).neg_mem ha
    | mul _ _ _ _ ha hb => rw [map_mul]; exact (C.fieldRange).mul_mem ha hb
    | inv _ _ ha => rw [map_inv₀]; exact (C.fieldRange).inv_mem ha
  obtain ⟨a, ha⟩ := h
  change RatFunc.inftyValuation (OmittedField S) (topRawChart S x) ≤ 1
  change RatFunc.C a = topRawChart S x at ha
  rw [← ha]
  by_cases ha0 : a = 0
  · simp [ha0]
  · rw [RatFunc.inftyValuation.C _ ha0]

/-- At the original monic Schur scalar `h_S + γ`, the infinity weight is one
positive power, regardless of the lower displacement `γ`. -/
theorem central_infinity_anchor (S : ℕ) (χ γ : CohField) (hχ : χ = cohLetters S + γ)
    (hγ : γ ∈ centralOtherRaws S) : centralInfinity S χ = exp 1 := by
  classical
  have htop : centralInfinity S (cohLetters S) = exp 1 := by
    change RatFunc.inftyValuation (OmittedField S) (topRawChart S (cohLetters S)) = _
    rw [top_raw_chart_selected, RatFunc.inftyValuation.X]
  have hgt : (1 : ℤᵐ⁰) < exp 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
  rw [hχ, (centralInfinity S).map_add_eq_of_lt_left ((central_infinity_other hγ).trans_lt
    (htop.symm ▸ hgt)), htop]

/-- Any original raw derivative preserves the subfield omitting the selected raw. -/
theorem deriv_mem_other (S t : ℕ) {x : CohField} (hx : x ∈ centralOtherRaws S) :
    rawLetterDerivation t x ∈ centralOtherRaws S := by
  let K := centralOtherRaws S
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [raw_letter_derivation_apply, letterDeriv_apply_letter]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact K.zero_mem
  | add x y _ _ hdx hdy => rw [map_add]; exact K.add_mem hdx hdy
  | neg x _ hdx => rw [map_neg]; exact K.neg_mem hdx
  | mul x y hx hy hdx hdy =>
    simp only [raw_letter_derivation_apply, letterDeriv_mul]
    exact K.add_mem (K.mul_mem hx hdy) (K.mul_mem hy hdx)
  | inv x hx hdx =>
    rw [(rawLetterDerivation t).leibniz_inv, smul_eq_mul]
    exact K.mul_mem (K.neg_mem (K.pow_mem (K.inv_mem hx) _)) hdx

private theorem infinity_mul (v : Valuation CohField ℤᵐ⁰) {x y : CohField} {i j : ℤ}
    (hx : v x ≤ exp i) (hy : v y ≤ exp j) : v (x * y) ≤ exp (i + j) := by
  rw [map_mul, WithZero.exp_add]
  exact mul_le_mul' hx hy

private theorem infinity_one_le_exp_one : (1 : ℤᵐ⁰) ≤ exp 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  decide

/-- The actual creation coefficient in the first two bands has a low affine
slope; the regular remainder may contain the original pole reciprocal. -/
theorem central_creation_shape_bounds (S p t : ℕ) (hpt : p ≤ t)
    (χ x a b e : CohField) (hχ : centralInfinity S χ = exp 1)
    (hdχ : rawLetterDerivation t χ ∈ centralOtherRaws S)
    (ha : a ∈ centralOtherRaws S) (hb : b ∈ letterField p) (hpS : p ≤ S)
    (he : e ∈ centralOtherRaws S) (hx : x = a + χ * b + χ⁻¹ * e) :
    centralInfinity S x ≤ exp 1 ∧ centralInfinity S (rawLetterDerivation t x) ≤ 1 := by
  let v := centralInfinity S
  let D := rawLetterDerivation t
  have hi : v χ⁻¹ = exp (-1) := by rw [map_inv₀, hχ, WithZero.exp_neg]
  have hneg : exp (-1 : ℤ) ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; decide
  have hreg {y : CohField} (hy : y ∈ centralOtherRaws S) : v y ≤ 1 := central_infinity_other hy
  have hder : D χ⁻¹ = -(χ⁻¹ * χ⁻¹ * D χ) := by
    rw [D.leibniz_inv, smul_eq_mul, neg_mul, pow_two]
  have hDinv : v (D χ⁻¹) ≤ 1 := by
    rw [hder, Valuation.map_neg]
    have hs : v (χ⁻¹ * χ⁻¹) ≤ exp (-1 + -1) := infinity_mul v (le_of_eq hi) (le_of_eq hi)
    have hh : v (χ⁻¹ * χ⁻¹ * D χ) ≤ exp (-1 + -1 + 0) :=
      infinity_mul v hs (by simpa only [WithZero.exp_zero] using hreg hdχ)
    exact hh.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; decide)
  have hDb : D b = 0 := letterDeriv_eq_zero_of_mem (Subfield.closure_mono (by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, lt_of_lt_of_le hj hpt, rfl⟩) hb)
  have hδ : ∀ y z, D (y * z) = y * D z + z * D y := letterDeriv_mul t
  have hbound {y z : CohField} (hy : v y ≤ 1) (hz : v z ≤ 1) : v (y * z) ≤ 1 := by
    rw [map_mul, ← mul_one (1 : ℤᵐ⁰)]
    exact mul_le_mul' hy hz
  constructor
  · rw [hx]
    apply v.map_add_le (v.map_add_le ((hreg ha).trans infinity_one_le_exp_one) ?_) ?_
    · simpa only [add_zero] using infinity_mul v (le_of_eq hχ)
        (by simpa only [WithZero.exp_zero] using hreg (low_mem_other hpS hb) : v b ≤ exp 0)
    · exact (hbound (hi.le.trans hneg) (hreg he)).trans infinity_one_le_exp_one
  · rw [hx]
    change v (D (a + χ * b + χ⁻¹ * e)) ≤ 1
    rw [map_add D (a + χ * b) (χ⁻¹ * e), map_add D a (χ * b),
      hδ χ b, hδ χ⁻¹ e, hDb, mul_zero, zero_add]
    exact v.map_add_le (v.map_add_le (hreg (deriv_mem_other S t ha))
      (hbound (hreg (low_mem_other hpS hb)) (hreg hdχ)))
      (v.map_add_le (hbound (hi.le.trans hneg) (hreg (deriv_mem_other S t he)))
        (hbound (hreg he) hDinv))

private theorem physical_letter_mem_other {S k : ℕ} (hk : k ≠ S) :
    physicalLetters k ∈ centralOtherRaws S := by
  rw [physicalLetters]
  split_ifs
  · exact (centralOtherRaws S).one_mem
  · exact Subfield.subset_closure ⟨k, hk, rfl⟩

/-- The incoming column is obtained from the actual low cap before performing
the high-cell solve. Its affine slope is in the fixed low field. -/
theorem central_incoming_creation_affine (p S i : ℕ) (hS : 0 < S)
    (g : ℕ → CohField) (hg : ∀ j < p, g j ∈ letterField p) (hpS : p ≤ S)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S) :
    ∃ a b : CohField, a ∈ centralOtherRaws S ∧ b ∈ letterField p ∧
      (∑ j ∈ Finset.range p, g j * physicalLetters (i - j)) = a + χ * b := by
  let a := fun j => if i - j = S then -γ else physicalLetters (i - j)
  let b := fun j => if i - j = S then g j else 0
  refine ⟨∑ j ∈ Finset.range p, g j * a j, ∑ j ∈ Finset.range p, b j, ?_, ?_, ?_⟩
  · apply (centralOtherRaws S).sum_mem
    intro j hj
    apply (centralOtherRaws S).mul_mem (low_mem_other hpS (hg j (Finset.mem_range.mp hj)))
    dsimp only [a]
    split_ifs with he
    · exact (centralOtherRaws S).neg_mem hγ
    · exact physical_letter_mem_other he
  · apply (letterField p).sum_mem
    intro j hj
    dsimp only [b]
    split_ifs
    · exact hg j (Finset.mem_range.mp hj)
    · exact (letterField p).zero_mem
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases he : i - j = S
    · simp only [a, b, ite_eq_left he, he, physicalLetters, ite_eq_right (Nat.ne_of_gt hS), hχ]
      ring
    · simp only [a, b, ite_eq_right he, mul_zero, add_zero]

/-- Apply the full proper-minus-pole solve to the incoming affine column.
The proper matrix is low only on the retained output row and on the
prefix inputs it can read. All terminal inputs remain in the pole term. -/
theorem central_creation_after_full_solve {I O : Type*} [Fintype I]
    (p S : ℕ) (hpS : p ≤ S) (χ : CohField) (hχ : χ ≠ 0)
    (P G : Matrix O I CohField) (incoming α β : I → CohField) (o : O)
    (hinput : incoming = α + χ • β)
    (hα : ∀ i, α i ∈ centralOtherRaws S) (hβ : ∀ i, β i ∈ letterField p)
    (hP : ∀ i, P o i ∈ letterField p) (hG : ∀ i, G o i ∈ centralOtherRaws S) :
    ∃ a b e : CohField, a ∈ centralOtherRaws S ∧ b ∈ letterField p ∧
      e ∈ centralOtherRaws S ∧
      ((P - χ⁻¹ • G) *ᵥ incoming) o = a + χ * b + χ⁻¹ * e := by
  let K := centralOtherRaws S
  have hm {f : I → CohField} {A : Matrix O I CohField} {L : Subfield CohField}
      (hA : ∀ i, A o i ∈ L) (hf : ∀ i, f i ∈ L) : (A *ᵥ f) o ∈ L := by
    rw [Matrix.mulVec, dotProduct]
    exact L.sum_mem fun i _ => L.mul_mem (hA i) (hf i)
  have hPo (i : I) : P o i ∈ K := low_mem_other hpS (hP i)
  have hβo (i : I) : β i ∈ K := low_mem_other hpS (hβ i)
  refine ⟨(P *ᵥ α) o - (G *ᵥ β) o, (P *ᵥ β) o, -(G *ᵥ α) o,
    K.sub_mem (hm hPo hα) (hm hG hβo), hm hP hβ, K.neg_mem (hm hG hα), ?_⟩
  rw [hinput, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc χ⁻¹ χ, inv_mul_cancel₀ hχ, one_mul]
  ring

private theorem reciprocal_prefix_bound (v : Valuation CohField ℤᵐ⁰)
    (a : ℕ → CohField) (p : ℕ) (hp : 0 < p)
    (ha : ∀ k < 2 * p, v (a k) ≤ exp (if k < p then 0 else 1 : ℤ)) :
    ∀ k < 2 * p, v (Shields.recipCoeff a k) ≤ exp (if k < p then 0 else 1 : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [hp]
    | succ k =>
      rw [Shields.recipCoeff_succ, Valuation.map_neg]
      apply v.map_sum_le
      intro j hj
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      apply (infinity_mul v (ha (k + 1 - j) (by omega)) (ih j hjk (by omega))).trans
      rw [WithZero.exp_le_exp]
      split_ifs <;> omega

private theorem actual_connection_coefficients {n : ℕ} (C : PhysicalCoframeCap n)
    (t k : Fin (n + 1)) (ht : 0 < t.val) :
    columnCoefficients (C.normalized *ᵥ Pi.single t 1) k.val =
      Shields.convCoeff (Shields.recipCoeff C.coefficients)
        (fun j => rawLetterDerivation t.val (C.coefficients j)) k.val := by
  have ha : C.coefficients 0 = 1 :=
    embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse C.colEmbedding_ne_zero
  have hg : (fun i : Fin (n + 1) => C.coefficients i.val) =
      creationColumn C.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1) := by
    funext i
    exact dite_eq_left i.isLt
  have hP := physical_embedded_inverse_derivative ht C.rowEmbedding C.colEmbedding C.inverse
    C.raw_mul_inverse C.inverse_mul_raw
  have hL := physical_toeplitz_connection t ht C.negativeInverse C.coefficients ha hg hP
  change Shields.toeplitzLower (Shields.recipCoeff C.coefficients) (n + 1) *
      matrixDerivative (rawLetterDerivation t.val)
        (Shields.toeplitzLower C.coefficients (n + 1)) = _ at hL
  rw [matrix_derivative_toeplitz_lower, Shields.toeplitzLower_mul] at hL
  have he := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField => A k 0) hL
  have hG : toeplitzGaugeUnit (n + 1) (a := C.coefficients) ha = C.gauge := by
    apply Units.ext
    rfl
  rw [hG] at he
  unfold PhysicalCoframeCap.normalized
  simpa only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero]
    using he.symm

/-- For the actual `Qe_t`, a low first band and a bounded derivative through the
second band imply an exactly zero first band and a regular second band. Only
inverse-gauge coefficients of degree below `p` are used in nonzero products. -/
theorem central_driver_prefix_bounds {n p S : ℕ} (C : PhysicalCoframeCap n)
    (t : Fin (n + 1)) (hp : 0 < p) (hpt : p ≤ t.val) (hpS : p ≤ S)
    (χ : CohField) (hχ : centralInfinity S χ = exp 1)
    (hdχ : rawLetterDerivation t.val χ ∈ centralOtherRaws S)
    (hlo : ∀ k < p, C.coefficients k ∈ letterField p)
    (hshape : ∀ k, p ≤ k → k < 2 * p → ∃ a b e : CohField,
      a ∈ centralOtherRaws S ∧ b ∈ letterField p ∧ e ∈ centralOtherRaws S ∧
      C.coefficients k = a + χ * b + χ⁻¹ * e) :
    let coeff := columnCoefficients (C.normalized *ᵥ Pi.single t 1)
    (∀ k < p, coeff k = 0) ∧ (∀ k < 2 * p, centralInfinity S (coeff k) ≤ 1) ∧
      (∀ k < 2 * p, centralInfinity S (Shields.recipCoeff C.coefficients k) ≤
        exp (if k < p then 0 else 1 : ℤ)) := by
  let v := centralInfinity S
  let D := rawLetterDerivation t.val
  have hdz (k : ℕ) (hk : k < p) : D (C.coefficients k) = 0 :=
    letterDeriv_eq_zero_of_mem (Subfield.closure_mono (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, lt_of_lt_of_le hj hpt, rfl⟩) (hlo k hk))
  have hmid (k : ℕ) (hl : p ≤ k) (hh : k < 2 * p) :=
    (hshape k hl hh).elim fun a he =>
      he.elim fun b he =>
        he.elim fun e ⟨ha, hb, he, hx⟩ =>
          central_creation_shape_bounds S p t.val hpt χ (C.coefficients k) a b e
            hχ hdχ ha hb hpS he hx
  have hcoeff (k : ℕ) (hk : k < 2 * p) :
      v (C.coefficients k) ≤ exp (if k < p then 0 else 1 : ℤ) := by
    by_cases h : k < p
    · simpa only [ite_eq_left h, WithZero.exp_zero] using central_infinity_other
        (low_mem_other hpS (hlo k h))
    · rw [ite_eq_right h]
      exact (hmid k (Nat.le_of_not_gt h) hk).1
  have hrec := reciprocal_prefix_bound v C.coefficients p hp hcoeff
  have hregular (k : ℕ) (hk : k < 2 * p) : v (D (C.coefficients k)) ≤ 1 := by
    by_cases h : k < p
    · rw [hdz k h, map_zero]
      exact zero_le
    · exact (hmid k (Nat.le_of_not_gt h) hk).2
  dsimp only
  refine ⟨?_, ?_, hrec⟩
  · intro k hk
    by_cases hn : k < n + 1
    · have hc := actual_connection_coefficients C t (⟨k, hn⟩ : Fin (n + 1)) (by omega)
      change columnCoefficients (C.normalized *ᵥ Pi.single t 1) k =
        Shields.convCoeff _ _ k at hc
      rw [hc, Shields.convCoeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk := Finset.mem_range.mp hj
      rw [hdz j (by omega), mul_zero]
    · exact dite_eq_right hn
  · intro k hk
    by_cases hn : k < n + 1
    · have hc := actual_connection_coefficients C t (⟨k, hn⟩ : Fin (n + 1)) (by omega)
      change columnCoefficients (C.normalized *ᵥ Pi.single t 1) k =
        Shields.convCoeff _ _ k at hc
      rw [hc, Shields.convCoeff]
      apply v.map_sum_le
      intro j hj
      have hjk := Finset.mem_range.mp hj
      by_cases hjp : j < p
      · rw [hdz j hjp, mul_zero, map_zero]
        exact zero_le
      · have hsub : k - j < p := by omega
        have hr : v (Shields.recipCoeff C.coefficients (k - j)) ≤ 1 := by
          simpa only [ite_eq_left hsub, WithZero.exp_zero] using hrec (k - j) (by omega)
        rw [map_mul, ← mul_one (1 : ℤᵐ⁰)]
        exact mul_le_mul' hr (hregular j (by omega))
    · rw [show columnCoefficients (C.normalized *ᵥ Pi.single t 1) k = 0 from dite_eq_right hn,
        map_zero]
      exact zero_le

private theorem infinity_regular_mul (v : Valuation CohField ℤᵐ⁰) {x y : CohField}
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul, ← mul_one (1 : ℤᵐ⁰)]
  exact mul_le_mul' hx hy

private theorem infinity_regular_mul_strict (v : Valuation CohField ℤᵐ⁰) {x y : CohField}
    (hx : v x ≤ 1) (hy : v y < 1) : v (x * y) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (zero_le : 0 ≤ v y) hx).trans_lt hy

/-- At the actual shared flag cut, the southwest block of the negative inverse
retains `K` between the two negative diagonal inverses. This is the physical
raw specialization of the complete inverse cut, not a block-diagonal solve. -/
theorem central_two_block_negative_inverse {N : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (rows cols : I → Fin N) (L : ℕ)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
    (hA : IsUnit ((physicalRawMatrix N).submatrix rows cols)) :
    let A := (physicalRawMatrix N).submatrix rows cols
    let e := cutFlagEquiv (fun i => (rows i).val) L
    let P := -(A.toSquareBlockProp (fun i => (rows i).val < L))⁻¹
    let R := -(A.toSquareBlockProp (fun i => ¬(rows i).val < L))⁻¹
    let K := A.toBlock (fun i => ¬(rows i).val < L) (fun i => (rows i).val < L)
    (-A⁻¹).submatrix e e = Matrix.fromBlocks P 0 (R * K * P) R := by
  let raw := SkewCoframeRigidity.Coframe.letterOf physicalLetters
  have he : cutRawMatrix raw (fun i => (rows i).val) (fun i => (cols i).val) =
      (physicalRawMatrix N).submatrix rows cols := by
    apply Matrix.ext
    intro i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hn (s : ℤ) (hs : s < 0) : raw s = 0 :=
    SkewCoframeRigidity.Coframe.letterOf_of_neg _ hs
  have hi := full_inverse_reindexed_at_cut raw hn (fun i => (rows i).val)
    (fun i => (cols i).val) L hcut (he.symm ▸ hA)
  dsimp only at hi ⊢
  rw [he] at hi
  apply Matrix.ext
  intro i j
  have hs := congrArg (fun M => M i j) hi
  change -(((physicalRawMatrix N).submatrix rows cols)⁻¹
    (cutFlagEquiv (fun k => (rows k).val) L i) (cutFlagEquiv (fun k => (rows k).val) L j)) = _
  rw [show (((physicalRawMatrix N).submatrix rows cols)⁻¹
    (cutFlagEquiv (fun k => (rows k).val) L i) (cutFlagEquiv (fun k => (rows k).val) L j)) =
      _ from hs]
  cases i <;> cases j <;> simp [Matrix.neg_mul, Matrix.mul_neg]

/-- Forward substitution at the actual cut. The high child receives the new
physical raw column plus the lower crossing against the low cap's complete
creation vector. Its true terminal row is still an input to the later block. -/
theorem central_creation_input_at_cut {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I I CohField) (R : Matrix J J CohField) (K : Matrix J I CohField)
    (lowRaw : I → CohField) (highRaw : J → CohField) (j : J) :
    ((Matrix.fromBlocks P 0 (R * K * P) R) *ᵥ Sum.elim lowRaw highRaw) (Sum.inr j) =
      (R *ᵥ (highRaw + K *ᵥ (P *ᵥ lowRaw))) j := by
  rw [Matrix.fromBlocks_mulVec]
  change (((R * K * P) *ᵥ lowRaw) + R *ᵥ highRaw) j = _
  rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, add_comm]

/-- The exact southwest coframe product on these two retained intervals.
The `V₀[B,C]` and `V₁[B,C]` terms are retained as well as the physical `K`. -/
theorem central_two_block_gauge_column {I J : Type*} [Fintype I] [Fintype J]
    (U₁ P₁ V₁ : Matrix I I CohField) (U₂ P₂ V₂ : Matrix J J CohField)
    (Uₓ Vₓ K : Matrix J I CohField) :
    (Matrix.fromBlocks U₁ 0 Uₓ U₂ * Matrix.fromBlocks P₁ 0 (P₂ * K * P₁) P₂ *
      Matrix.fromBlocks V₁ 0 Vₓ V₂).toBlocks₂₁ =
      U₂ * P₂ * Vₓ + (Uₓ + U₂ * P₂ * K) * P₁ * V₁ := by
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

/-- Original cross entries are at most affine, and they are low on every
terminal column whose actual differences to the next central row are `< p`. -/
theorem central_physical_crossing_bounds {N : ℕ} {I J : Type*} (S p : ℕ)
    (hpS : p ≤ S) (rows : J → Fin N) (cols : I → Fin N) (terminal : I → Prop)
    (hshort : ∀ i j, terminal j → (rows i).val - (cols j).val < p) :
    (∀ i j, centralInfinity S (physicalRawMatrix N (rows i) (cols j)) ≤ exp 1) ∧
      (∀ i j, terminal j → centralInfinity S (physicalRawMatrix N (rows i) (cols j)) ≤ 1) := by
  have hu (k : ℕ) : centralInfinity S (physicalLetters k) ≤ exp 1 := by
    by_cases hk : k = S
    · subst k
      by_cases hS : S = 0
      · rw [physicalLetters, ite_eq_left hS, map_one]
        exact infinity_one_le_exp_one
      · rw [physicalLetters, ite_eq_right hS]
        have h := central_infinity_anchor S (cohLetters S) 0 (by rw [add_zero])
          (centralOtherRaws S).zero_mem
        exact h.le
    · exact (central_infinity_other (physical_letter_mem_other hk)).trans infinity_one_le_exp_one
  constructor
  · intro i j
    rw [physicalRawMatrix, Shields.toeplitzLower_apply]
    split_ifs
    · exact hu _
    · exact (show centralInfinity S 0 ≤ 1 by simp).trans infinity_one_le_exp_one
  · intro i j hj
    rw [physicalRawMatrix, Shields.toeplitzLower_apply]
    split_ifs
    · exact central_infinity_other (physical_letter_mem_other (ne_of_lt
        ((hshort i j hj).trans_le hpS)))
    · simp

/-- The two retained crossings from the full high child. The proper term
only reads terminal outputs, where `V₁[B,C]` and `P_B K` are low. In the pole
term both full brackets may grow, but the inverse Schur scalar pays one
power. In particular, no lower inverse rectangle is discarded. -/
theorem central_terminal_column_regular {B C : Type*} [Fintype C]
    (v : Valuation CohField ℤᵐ⁰) (χ : CohField) (hχ : v χ = exp 1)
    (diagonal : B → CohField) (fromV fromK : Matrix B C CohField)
    (proper pole : C → CohField) (terminal : C → Prop)
    (hdiag : ∀ i, v (diagonal i) ≤ 1)
    (hfromV : ∀ i j, v (fromV i j) ≤ exp 1)
    (hfromK : ∀ i j, v (fromK i j) ≤ exp 1)
    (hVterminal : ∀ i j, terminal j → v (fromV i j) ≤ 1)
    (hKterminal : ∀ i j, terminal j → v (fromK i j) ≤ 1)
    (hproper : ∀ j, v (proper j) ≤ 1)
    (hsupport : ∀ j, ¬terminal j → proper j = 0)
    (hpole : ∀ j, v (pole j) ≤ 1) :
    ∀ i, v (diagonal i + ((fromV + fromK) *ᵥ (proper - χ⁻¹ • pole)) i) ≤ 1 := by
  classical
  have hi : v χ⁻¹ = exp (-1) := by rw [map_inv₀, hχ, WithZero.exp_neg]
  intro i
  apply v.map_add_le (hdiag i)
  rw [Matrix.mulVec, dotProduct]
  apply v.map_sum_le
  intro j _
  change v ((fromV i j + fromK i j) * (proper j - χ⁻¹ * pole j)) ≤ 1
  rw [mul_sub]
  apply v.map_sub_le
  · by_cases ht : terminal j
    · exact infinity_regular_mul v (v.map_add_le (hVterminal i j ht) (hKterminal i j ht))
        (hproper j)
    · rw [hsupport j ht, mul_zero, map_zero]
      exact zero_le
  · have hrec : v (χ⁻¹ * pole j) ≤ exp (-1) := by
      simpa only [add_zero, WithZero.exp_zero] using
        infinity_mul v (le_of_eq hi) (by simpa only [WithZero.exp_zero] using hpole j :
          v (pole j) ≤ exp 0)
    simpa only [add_neg_cancel, WithZero.exp_zero] using
      infinity_mul v (v.map_add_le (hfromV i j) (hfromK i j)) hrec

/-- A cut-aware column contraction. Input coordinates outside `inputBand`
are zero, and the northeast proper block is zero off `outputBand`. The
valuation estimates use only the actual retained rectangle. -/
private theorem terminal_supported_contraction {I J : Type*} [Fintype J]
    (v : Valuation CohField ℤᵐ⁰) (M : Matrix I J CohField) (f : J → CohField)
    (inputBand : J → Prop) (outputBand : I → Prop)
    (hf : ∀ j, v (f j) ≤ 1) (hfst : ∀ j, ¬inputBand j → f j = 0)
    (hM : ∀ i j, inputBand j → outputBand i → v (M i j) ≤ 1)
    (hcut : ∀ i j, inputBand j → ¬outputBand i → M i j = 0) :
    (∀ i, v ((M *ᵥ f) i) ≤ 1) ∧ (∀ i, ¬outputBand i → (M *ᵥ f) i = 0) := by
  classical
  have hzero (i : I) (hi : ¬outputBand i) : (M *ᵥ f) i = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : inputBand j
    · rw [hcut i j hj hi, zero_mul]
    · rw [hfst j hj, mul_zero]
  refine ⟨?_, hzero⟩
  intro i
  by_cases hi : outputBand i
  · rw [Matrix.mulVec, dotProduct]
    apply v.map_sum_le
    intro j _
    by_cases hj : inputBand j
    · exact infinity_regular_mul v (hM i j hj hi) (hf j)
    · rw [hfst j hj, mul_zero, map_zero]
      exact zero_le
  · rw [hzero i hi, map_zero]
    exact zero_le

/-- Bound the full two-block column when the input lies in the terminal part
of the high child. The proper term goes through the actual terminal cut,
whereas the pole term goes through the entire high child. `cross` is
`V₁[B,C] + V₁[B,B] P_B K`, not just the first summand. -/
theorem central_terminal_column_of_cut {B C : Type*} [Fintype C]
    (v : Valuation CohField ℤᵐ⁰) (χ : CohField) (hχ : v χ = exp 1)
    (diagonal : B → CohField) (fromV fromK : Matrix B C CohField)
    (P G : Matrix C C CohField) (right : C → CohField)
    (inputBand outputBand : C → Prop)
    (hdiag : ∀ i, v (diagonal i) ≤ 1)
    (hfromV : ∀ i j, v (fromV i j) ≤ exp 1)
    (hfromK : ∀ i j, v (fromK i j) ≤ exp 1)
    (hVterminal : ∀ i j, outputBand j → v (fromV i j) ≤ 1)
    (hKterminal : ∀ i j, outputBand j → v (fromK i j) ≤ 1)
    (hright : ∀ j, v (right j) ≤ 1) (hLo : ∀ j, ¬inputBand j → right j = 0)
    (hProper : ∀ i j, inputBand j → outputBand i → v (P i j) ≤ 1)
    (hCut : ∀ i j, inputBand j → ¬outputBand i → P i j = 0)
    (hPole : ∀ i j, v (G i j) ≤ 1) :
    ∀ i, v (diagonal i + ((fromV + fromK) *ᵥ
      ((P - χ⁻¹ • G) *ᵥ right)) i) ≤ 1 := by
  obtain ⟨hPr, hPrCut⟩ :=
    terminal_supported_contraction v P right inputBand outputBand hright hLo hProper hCut
  have hG (i : C) : v ((G *ᵥ right) i) ≤ 1 := by
    rw [Matrix.mulVec, dotProduct]
    exact v.map_sum_le (fun j _ => infinity_regular_mul v (hPole i j) (hright j))
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  exact central_terminal_column_regular v χ hχ diagonal fromV fromK _ _ outputBand
    hdiag hfromV hfromK hVterminal hKterminal hPr hPrCut hG

/-- The first row of the full child, in its own retained gauge. The proper
inverse has no output at the anchor; the right multiplier is restricted
only by triangular support, not by erasing the terminal input. -/
theorem central_normalized_anchor_row {I : Type*} [Fintype I] [DecidableEq I]
    (S : ℕ) (χ : CohField) (U P V : Matrix I I CohField)
    (out input : I → CohField) (first col : I)
    (hU : ∀ j, U first j = if j = first then 1 else 0)
    (hP : ∀ j, P first j = 0)
    (hout : out first ∈ centralOtherRaws S)
    (hinput : ∀ j, input j ∈ centralOtherRaws S)
    (hV : ∀ j, V j col ∈ centralOtherRaws S) :
    ∃ num : CohField, num ∈ centralOtherRaws S ∧
      (U * (P - χ⁻¹ • Matrix.vecMulVec out input) * V) first col = -num * χ⁻¹ := by
  let L := centralOtherRaws S
  let f := input ᵥ* V
  have hf : f col ∈ L := by
    change (∑ j, input j * V j col) ∈ L
    exact L.sum_mem fun j _ => L.mul_mem (hinput j) (hV j)
  refine ⟨out first * f col, L.mul_mem hout hf, ?_⟩
  have hrow (A : Matrix I I CohField) (j : I) : (U * A) first j = A first j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem first (Finset.mem_univ first)]
    · rw [hU, ite_eq_left rfl, one_mul]
    · intro i _ hi
      rw [hU, ite_eq_right hi, zero_mul]
  have hPV : (P * V) first col = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [hP, zero_mul]
  rw [Matrix.mul_assoc, hrow, Matrix.sub_mul, Matrix.smul_mul, Matrix.vecMulVec_mul,
    Matrix.sub_apply, hPV, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, zero_sub]
  change -(χ⁻¹ * (out first * f col)) = -(out first * f col) * χ⁻¹
  ring

/-- The actual exceptional row in the occupied stencil is a low numerator
times the inverse of the full high child's monic Schur scalar. -/
theorem central_exceptional_row_strict (S : ℕ) (χ x num : CohField)
    (hχ : centralInfinity S χ = exp 1) (hnum : num ∈ centralOtherRaws S)
    (hx : x = -num * χ⁻¹) : centralInfinity S x < 1 := by
  rw [hx, map_mul, Valuation.map_neg, map_inv₀, hχ, ← WithZero.exp_neg]
  have hsmall : exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  exact (mul_le_of_le_one_left (zero_le : 0 ≤ exp (-1 : ℤ))
    (central_infinity_other hnum)).trans_lt hsmall

/-- The residue map of the infinity valuation ring is the regular constant
coefficient. Its kernel is the set of strictly decaying elements. -/
private theorem infinity_residue_zero (v : Valuation CohField ℤᵐ⁰)
    (x : v.valuationSubring) (hx : v x.val < 1) :
    IsLocalRing.residue v.valuationSubring x = 0 :=
  (IsLocalRing.residue_eq_zero_iff x).2 ((v.mem_maximalIdeal_iff).2 hx)

/-- Retain an actual matrix over the valuation ring after proving regularity. -/
def regularMatrix {I J : Type*} (v : Valuation CohField ℤᵐ⁰)
    (A : Matrix I J CohField) (hA : ∀ i j, v (A i j) ≤ 1) :
    Matrix I J v.valuationSubring :=
  Matrix.of fun i j => ⟨A i j, (v.mem_valuationSubring_iff _).mpr (hA i j)⟩

/-- The regular constant term after the complete original-field derivative.
The vector `cutColumn` is the difference between the actual incoming column
and actual moving connection column. It need not vanish or belong to the low
coefficient field; only regularity is used. -/
theorem central_regular_constant {d : ℕ} (v : Valuation CohField ℤᵐ⁰)
    (A B T W D : Matrix (Fin d) (Fin d) CohField) (cutColumn row : Fin d → CohField)
    (hA : ∀ i j, v (A i j) ≤ 1) (hB : ∀ i j, v (B i j) ≤ 1)
    (hT : ∀ i j, v (T i j) ≤ 1) (hW : ∀ i j, v (W i j) ≤ 1)
    (hcol : ∀ i j, row j ≠ 0 → v (cutColumn i) ≤ 1) (hrow : ∀ j, v (row j) < 1)
    (hD : D = pathEdge T W A B + Matrix.vecMulVec cutColumn row) :
    ∃ hreg : ∀ i j, v (D i j) ≤ 1,
      (regularMatrix v D hreg).map (IsLocalRing.residue v.valuationSubring) =
        pathEdge
          ((regularMatrix v T hT).map (IsLocalRing.residue v.valuationSubring))
          ((regularMatrix v W hW).map (IsLocalRing.residue v.valuationSubring))
          ((regularMatrix v A hA).map (IsLocalRing.residue v.valuationSubring))
          ((regularMatrix v B hB).map (IsLocalRing.residue v.valuationSubring)) := by
  let ι : v.valuationSubring →+* CohField := v.valuationSubring.toSubring.subtype
  let ρ := IsLocalRing.residue v.valuationSubring
  let T₀ := regularMatrix v T hT
  let W₀ := regularMatrix v W hW
  let A₀ := regularMatrix v A hA
  let B₀ := regularMatrix v B hB
  let X := Matrix.vecMulVec cutColumn row
  have hx (i j : Fin d) : v (X i j) < 1 := by
    change v (cutColumn i * row j) < 1
    by_cases h : row j = 0
    · rw [h, mul_zero, map_zero]
      exact zero_lt_one
    · exact infinity_regular_mul_strict v (hcol i j h) (hrow j)
  let X₀ := regularMatrix v X (fun i j => (hx i j).le)
  let D₀ := pathEdge T₀ W₀ A₀ B₀ + X₀
  have he : ι.mapMatrix D₀ = D := by
    change ι.mapMatrix (pathEdge T₀ W₀ A₀ B₀ + X₀) = D
    rw [hD]
    simp only [pathEdge, map_add, map_sub, map_mul]
    rfl
  have hv (i j : Fin d) : v (D i j) ≤ 1 := by
    rw [← he]
    exact (v.mem_valuationSubring_iff _).mp (D₀ i j).property
  refine ⟨hv, ?_⟩
  have hD₀ : regularMatrix v D hv = D₀ := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    exact (congrArg (fun M : Matrix (Fin d) (Fin d) CohField => M i j) he).symm
  have hX₀ : ρ.mapMatrix X₀ = 0 := by
    apply Matrix.ext
    intro i j
    exact infinity_residue_zero v (X₀ i j) (hx i j)
  change ρ.mapMatrix (regularMatrix v D hv) =
    pathEdge (ρ.mapMatrix T₀) (ρ.mapMatrix W₀) (ρ.mapMatrix A₀) (ρ.mapMatrix B₀)
  rw [hD₀]
  change ρ.mapMatrix (pathEdge T₀ W₀ A₀ B₀ + X₀) = _
  simp only [pathEdge, map_add, map_sub, map_mul, hX₀, add_zero]

/-- For one original directed read, take the constant term of the derivative
only after the physical adjacent projection. The same actual driver defines
both the in-band connection and the correction at the earlier column.
The `hincoming` receipt is used only when a real exceptional row is nonzero:
it is the full off-band column of the actual `Q`, not a central restriction. -/
theorem physical_central_regular_derivative {n a d p w S : ℕ}
    (C : PhysicalCoframeCap n) (t : Fin (n + 1)) (q : ℕ) (ht : t.val = p + q)
    (ha : a + d ≤ n + 1) (hb : a + p + d ≤ n + 1) (c u : Fin (n + 1))
    (haPlace : a = c.val + w + 1) (hp : p = w + 1 + d)
    (hu : u.val = c.val + t.val) (hpS : p ≤ S)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S)
    (hlo : ∀ k < p, C.coefficients k ∈ letterField p)
    (hshape : ∀ k, p ≤ k → k < 2 * p → ∃ a b e : CohField,
      a ∈ centralOtherRaws S ∧ b ∈ letterField p ∧ e ∈ centralOtherRaws S ∧
      C.coefficients k = a + χ * b + χ⁻¹ * e)
    (hleft : ∀ (k : Fin (n + 1)) (j : Fin d), k.val < a → k ≠ c →
      C.normalized k (strideWindow ha j) = 0)
    (hright : ∀ (i : Fin d) (k : Fin (n + 1)), a + p + d ≤ k.val →
      C.normalized (strideWindow hb i) k = 0)
    (hlowA : ∀ i j : Fin d, C.normalized (strideWindow ha i) (strideWindow ha j) ∈ letterField p)
    (hlowB : ∀ i j : Fin d, C.normalized (strideWindow hb i) (strideWindow hb j) ∈ letterField p)
    (hrow : ∀ j : Fin d, ∃ num : CohField, num ∈ centralOtherRaws S ∧
      C.normalized c (strideWindow ha j) = -num * χ⁻¹)
    (hincoming : ∀ i j : Fin d, C.normalized c (strideWindow ha j) ≠ 0 →
      centralInfinity S (C.normalized (strideWindow hb i) u) ≤ 1) :
    let v := centralInfinity S
    let Q := C.normalized
    let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
    let A := Q.submatrix (strideWindow ha) (strideWindow ha)
    let B := Q.submatrix (strideWindow hb) (strideWindow hb)
    let T := ordinaryStrideShift CohField d q
    let W := Shields.toeplitzLower (fun r => coeff (p + r)) d
    let D := (matrixDerivative (rawLetterDerivation t.val) Q).submatrix
      (strideWindow hb) (strideWindow ha)
    let ρ := IsLocalRing.residue v.valuationSubring
    ∃ (hA : ∀ i j, v (A i j) ≤ 1) (hB : ∀ i j, v (B i j) ≤ 1)
      (hT : ∀ i j, v (T i j) ≤ 1) (hW : ∀ i j, v (W i j) ≤ 1)
      (hD : ∀ i j, v (D i j) ≤ 1),
      (regularMatrix v D hD).map ρ =
        pathEdge ((regularMatrix v T hT).map ρ) ((regularMatrix v W hW).map ρ)
          ((regularMatrix v A hA).map ρ) ((regularMatrix v B hB).map ρ) := by
  let v := centralInfinity S
  let Q := C.normalized
  let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
  let T := ordinaryStrideShift CohField d q
  let W := Shields.toeplitzLower (fun r => coeff (p + r)) d
  let U := Shields.toeplitzLower coeff (n + 1)
  have hp0 : 0 < p := by omega
  have hpt : p ≤ t.val := by omega
  have ht0 : t ≠ 0 := by
    intro hz
    have hv := congrArg Fin.val hz
    change t.val = 0 at hv
    omega
  have hχv := central_infinity_anchor S χ γ hχ hγ
  have hdχ : rawLetterDerivation t.val χ ∈ centralOtherRaws S := by
    rw [hχ, map_add]
    apply (centralOtherRaws S).add_mem _ (deriv_mem_other S t.val hγ)
    rw [raw_letter_derivation_apply, letterDeriv_apply_letter]
    split_ifs
    · exact (centralOtherRaws S).one_mem
    · exact (centralOtherRaws S).zero_mem
  obtain ⟨hzero, hbounded, _⟩ := central_driver_prefix_bounds C t hp0 hpt hpS
    χ hχv hdχ hlo hshape
  have hdriver (i : Fin (n + 1)) (hi : i.val < p) : Q i t = 0 := by
    have h := hzero i.val hi
    change coeff i.val = 0 at h
    simpa only [coeff, columnCoefficients, dite_eq_left i.isLt, Matrix.mulVec_single_one,
      Matrix.col, Matrix.transpose_apply] using h
  have hproj := physical_central_edge_with_earlier_row C t ht0 q ht ha hb c u
    (by omega) hu hleft hright hdriver
  have hA (i j : Fin d) : v (Q (strideWindow ha i) (strideWindow ha j)) ≤ 1 :=
    central_infinity_other (low_mem_other hpS (hlowA i j))
  have hB (i j : Fin d) : v (Q (strideWindow hb i) (strideWindow hb j)) ≤ 1 :=
    central_infinity_other (low_mem_other hpS (hlowB i j))
  have hT (i j : Fin d) : v (T i j) ≤ 1 := by
    change v (if i.val = j.val + q then 1 else 0) ≤ 1
    split_ifs <;> simp
  have hW (i j : Fin d) : v (W i j) ≤ 1 := by
    change v (Shields.toeplitzLower (fun r => coeff (p + r)) d i j) ≤ 1
    rw [Shields.toeplitzLower_apply]
    split_ifs
    · exact hbounded _ (by have hi := i.isLt; omega)
    · simp
  have hU (i : Fin d) : v (U (strideWindow hb i) c) ≤ 1 := by
    change v (Shields.toeplitzLower coeff (n + 1) (strideWindow hb i) c) ≤ 1
    rw [Shields.toeplitzLower_apply]
    have hv : (strideWindow hb i).val = a + p + i.val := rfl
    split_ifs
    · exact hbounded _ (by have hi := i.isLt; omega)
    · simp
  have hr (j : Fin d) : v (Q c (strideWindow ha j)) < 1 := by
    obtain ⟨num, hn, he⟩ := hrow j
    exact central_exceptional_row_strict S χ _ num hχv hn he
  have hcol (i j : Fin d) (h : Q c (strideWindow ha j) ≠ 0) :
      v (Q (strideWindow hb i) u - U (strideWindow hb i) c) ≤ 1 :=
    v.map_sub_le (hincoming i j h) (hU i)
  obtain ⟨hD, he⟩ := central_regular_constant v _ _ T W _
    (fun i => Q (strideWindow hb i) u - U (strideWindow hb i) c)
    (fun j => Q c (strideWindow ha j)) hA hB hT hW hcol hr hproj
  exact ⟨hA, hB, hT, hW, hD, he⟩

/-- The two directed physical reads on each side keep their pairing on
passing to the common infinity residue. Regularity is individual to each
projected derivative; no projection of a singular summand is used. -/
theorem central_regular_constant_preserves_pair {d : ℕ} (v : Valuation CohField ℤᵐ⁰)
    (A B C D : Matrix (Fin d) (Fin d) CohField)
    (hA : ∀ i j, v (A i j) ≤ 1) (hB : ∀ i j, v (B i j) ≤ 1)
    (hC : ∀ i j, v (C i j) ≤ 1) (hD : ∀ i j, v (D i j) ≤ 1)
    (hpair : A + B = C + D) :
    let ρ := IsLocalRing.residue v.valuationSubring
    (regularMatrix v A hA).map ρ + (regularMatrix v B hB).map ρ =
      (regularMatrix v C hC).map ρ + (regularMatrix v D hD).map ρ := by
  let ρ := IsLocalRing.residue v.valuationSubring
  have he : regularMatrix v A hA + regularMatrix v B hB =
      regularMatrix v C hC + regularMatrix v D hD := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    exact congrArg (fun M : Matrix (Fin d) (Fin d) CohField => M i j) hpair
  exact (map_add ρ.mapMatrix _ _).symm.trans
    ((congrArg ρ.mapMatrix he).trans (map_add ρ.mapMatrix _ _))

end

end SkewRestorationBash
