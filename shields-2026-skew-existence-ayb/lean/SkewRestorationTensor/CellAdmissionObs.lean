/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellAdmissionObs.lean (cited tensor)
import SkewRestorationTensor.HeadAdmission
import SkewRestorationTensor.ProperGradient
import SkewRestorationTensor.PairedProper
import SkewRestorationClock.Operators.Edge

/-!
# The cell-normal observation at a free first head

The cofactor readout in `shields-2026-skew-restoration-tensor.tex#lem:cell` is a congruence of
undifferentiated input products. The Hall direction on `R₀` fixes the cell monic, so
differentiation compares the two actual incident
head actions. Normal specialization is injective on the low field, so testing there suffices.
For an interior source border the two terminal actions come from the common paired product;
at a source end the reflected cap agrees on `R₀` by the positive-row comparison.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  PowerSeries NeutralContinuation Matrix

namespace CellAdmission

/-- The ring of allowed normal denominators, its specialization, and the low field on which the
specialization acts as the identity. The regular ring is stable under lifted letter derivations. -/
structure NormalReadout where
  /-- Fractions whose denominators survive on the normal. -/
  regular : Subring LambdaField
  /-- The coefficient field left fixed by specialization. -/
  low : Subfield LambdaField
  /-- Evaluation on the normal, defined on regular fractions. -/
  specialize : regular →+* LambdaField
  low_regular : low.toSubring ≤ regular
  specialize_low : ∀ x (hx : x ∈ low), specialize ⟨x, low_regular hx⟩ = x
  derivative_regular : ∀ (D : Derivation ℤ Lambda Lambda) {x},
    x ∈ regular → extendDer D x ∈ regular

private noncomputable abbrev Denom (σ : Lambda →+* LambdaField) : Submonoid Lambda :=
  (IsUnit.submonoid LambdaField).comap σ.toMonoidHom

private theorem denom_ne (σ : Lambda →+* LambdaField) (b : Denom σ) :
    σ b ≠ 0 :=
  (b.property : IsUnit (σ b)).ne_zero

private theorem denom_inclusion_ne (σ : Lambda →+* LambdaField) (b : Denom σ) :
    algebraMap Lambda LambdaField b ≠ 0 := by
  intro hz
  have he : b.val = 0 := IsFractionRing.injective Lambda LambdaField (hz.trans (map_zero _).symm)
  exact denom_ne σ b (by rw [he, map_zero])

private noncomputable def localizationInclusion (σ : Lambda →+* LambdaField) :
    Localization (Denom σ) →+* LambdaField :=
  IsLocalization.lift (g := algebraMap Lambda LambdaField)
    (fun b : Denom σ => IsUnit.mk0 _ (denom_inclusion_ne σ b))

private theorem localizationInclusion_injective (σ : Lambda →+* LambdaField) :
    Function.Injective (localizationInclusion σ) := by
  unfold localizationInclusion
  apply (IsLocalization.lift_injective_iff _).mpr
  intro a b
  constructor
  · intro h
    have he := congrArg (localizationInclusion σ) h
    simpa [localizationInclusion] using he
  · exact fun h => congrArg (algebraMap Lambda (Localization (Denom σ)))
      ((IsFractionRing.injective Lambda LambdaField) h)

private noncomputable def normalSpecialization (σ : Lambda →+* LambdaField) :
    (localizationInclusion σ).range →+* LambdaField :=
  (IsLocalization.lift (fun b : Denom σ => (b.property : IsUnit (σ b))) :
    Localization (Denom σ) →+* LambdaField).comp
    (RingEquiv.ofLeftInverse (Function.leftInverse_invFun
      (localizationInclusion_injective σ))).symm.toRingHom

private theorem regular_fraction_iff (σ : Lambda →+* LambdaField) {x : LambdaField} :
    x ∈ (localizationInclusion σ).range ↔
      ∃ a : Lambda, ∃ b : Denom σ,
        x = algebraMap Lambda LambdaField a / algebraMap Lambda LambdaField b := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (Denom σ) z
    have h' := congrArg (localizationInclusion σ) h
    simp only [map_mul, localizationInclusion, IsLocalization.lift_eq] at h'
    exact ⟨a, b, (eq_div_iff (denom_inclusion_ne σ b)).2 h'⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨IsLocalization.mk' _ a b, ?_⟩
    unfold localizationInclusion
    apply (IsLocalization.lift_mk'_spec _ _ _ _).2
    rw [mul_comm, div_mul_cancel₀ _ (denom_inclusion_ne σ b)]

private theorem normalSpecialization_fraction (σ : Lambda →+* LambdaField) (a : Lambda)
    (b : Denom σ) {x : LambdaField}
    (e : x = algebraMap Lambda LambdaField a / algebraMap Lambda LambdaField b)
    (hx : x ∈ (localizationInclusion σ).range) :
    normalSpecialization σ ⟨x, hx⟩ = σ a / σ b := by
  let y : Localization (Denom σ) := IsLocalization.mk' _ a b
  have ey : (localizationInclusion σ).rangeRestrict y = ⟨x, hx⟩ := by
    apply Subtype.ext
    change localizationInclusion σ (IsLocalization.mk' _ a b) = x
    unfold localizationInclusion
    apply (IsLocalization.lift_mk'_spec _ _ _ _).2
    rw [e, mul_comm, div_mul_cancel₀ _ (denom_inclusion_ne σ b)]
  rw [← ey]
  let j := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (localizationInclusion_injective σ))
  have hj : j.symm ((localizationInclusion σ).rangeRestrict y) = y := j.symm_apply_apply y
  change IsLocalization.lift (fun b : Denom σ => (b.property : IsUnit (σ b)))
    (j.symm ((localizationInclusion σ).rangeRestrict y)) = σ a / σ b
  rw [hj]
  apply (IsLocalization.lift_mk'_spec _ _ _ _).2
  rw [mul_comm, div_mul_cancel₀ _ (denom_ne σ b)]

private def IsFixed {K : Type*} [Field K] {R : Subring K} (ev : R →+* K) (x : K) : Prop :=
  ∃ hx : x ∈ R, ev ⟨x, hx⟩ = x

private theorem fixed_inv (σ : Lambda →+* LambdaField) {x : LambdaField}
    (h : IsFixed (normalSpecialization σ) x) : IsFixed (normalSpecialization σ) x⁻¹ := by
  by_cases h0 : x = 0
  · simpa only [h0, _root_.inv_zero] using h
  obtain ⟨hx, ex⟩ := h
  obtain ⟨a, b, e⟩ := (regular_fraction_iff σ).1 hx
  have hσ := (normalSpecialization_fraction σ a b e hx).symm.trans ex
  have ha : σ a ≠ 0 := fun hn => h0 (by rw [hn, zero_div] at hσ; exact hσ.symm)
  let a' : Denom σ := ⟨a, IsUnit.mk0 _ ha⟩
  have ei : x⁻¹ = algebraMap Lambda LambdaField b / algebraMap Lambda LambdaField a' := by
    rw [e, inv_div]
  refine ⟨(regular_fraction_iff σ).2 ⟨b, a', ei⟩, ?_⟩
  calc
    _ = σ b / σ a' := normalSpecialization_fraction σ b a' ei _
    _ = (σ a / σ b)⁻¹ := (inv_div ..).symm
    _ = x⁻¹ := congrArg Inv.inv hσ

private def fixedField {K : Type*} [Field K] {R : Subring K} (ev : R →+* K)
    (takeInv : ∀ {x}, IsFixed ev x → IsFixed ev x⁻¹) : Subfield K where
  carrier := {x | IsFixed ev x}
  zero_mem' := ⟨Subring.zero_mem _, map_zero _⟩
  one_mem' := ⟨Subring.one_mem _, map_one _⟩
  add_mem' := fun ⟨hx, ex⟩ ⟨hy, ey⟩ =>
    ⟨Subring.add_mem _ hx hy, (map_add ev ⟨_, hx⟩ ⟨_, hy⟩).trans
      (congrArg₂ (· + ·) ex ey)⟩
  neg_mem' := fun ⟨hx, ex⟩ =>
    ⟨Subring.neg_mem _ hx, (map_neg ev ⟨_, hx⟩).trans (congrArg Neg.neg ex)⟩
  mul_mem' := fun ⟨hx, ex⟩ ⟨hy, ey⟩ =>
    ⟨Subring.mul_mem _ hx hy, (map_mul ev ⟨_, hx⟩ ⟨_, hy⟩).trans
      (congrArg₂ (· * ·) ex ey)⟩
  inv_mem' := fun _ hx => takeInv hx

private theorem regular_derivative (σ : Lambda →+* LambdaField) (D : Derivation ℤ Lambda Lambda)
    {x : LambdaField} (hx : x ∈ (localizationInclusion σ).range) :
    extendDer D x ∈ (localizationInclusion σ).range := by
  let R := (localizationInclusion σ).range
  obtain ⟨a, b, rfl⟩ := (regular_fraction_iff σ).1 hx
  have hmem (r : Lambda) : algebraMap Lambda LambdaField r ∈ R :=
    (regular_fraction_iff σ).2 ⟨r, 1, by simp⟩
  have hinv : (algebraMap Lambda LambdaField b)⁻¹ ∈ R :=
    (regular_fraction_iff σ).2 ⟨1, b, by rw [map_one, one_div]⟩
  let : Algebra ℤ LambdaField := Ring.toIntAlgebra LambdaField
  rw [(extendDer D).leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, extendDer_algebraMap,
    extendDer_algebraMap]
  exact R.mul_mem (R.pow_mem hinv _) (R.sub_mem (R.mul_mem (hmem _) (hmem _))
    (R.mul_mem (hmem _) (hmem _)))

/-- Specialize the localization of the complete-letter ring at all polynomials that survive
the supplied evaluation. Low elements are the fractions the evaluation fixes. -/
noncomputable def NormalReadout.ofEvaluation (σ : Lambda →+* LambdaField) : NormalReadout where
  regular := (localizationInclusion σ).range
  low := fixedField (normalSpecialization σ) (fixed_inv σ)
  specialize := normalSpecialization σ
  low_regular := fun _ h => h.choose
  specialize_low := fun _ h => h.choose_spec
  derivative_regular := regular_derivative σ

/-- A denominator that survives the specialization gives a regular fraction. -/
theorem NormalReadout.ofEvaluation_regular (σ : Lambda →+* LambdaField)
    (a b : Lambda) (hb : σ b ≠ 0) :
    algebraMap Lambda LambdaField a / algebraMap Lambda LambdaField b ∈
      (NormalReadout.ofEvaluation σ).regular :=
  (regular_fraction_iff σ).2 ⟨a, ⟨b, IsUnit.mk0 _ hb⟩, rfl⟩

/-- Specialization evaluates the numerator and denominator of any regular fraction. -/
theorem NormalReadout.ofEvaluation_specialize (σ : Lambda →+* LambdaField)
    (a b : Lambda) (hb : σ b ≠ 0) :
    (NormalReadout.ofEvaluation σ).specialize ⟨_, NormalReadout.ofEvaluation_regular σ a b hb⟩ =
      σ a / σ b :=
  normalSpecialization_fraction σ a ⟨b, IsUnit.mk0 _ hb⟩ rfl _

/-- Fractions of fixed polynomials with nonzero denominator are low elements. -/
theorem NormalReadout.ofEvaluation_low (σ : Lambda →+* LambdaField)
    (a b : Lambda) (ha : σ a = algebraMap Lambda LambdaField a)
    (hb : σ b = algebraMap Lambda LambdaField b) (hb0 : σ b ≠ 0) :
    algebraMap Lambda LambdaField a / algebraMap Lambda LambdaField b ∈
      (NormalReadout.ofEvaluation σ).low :=
  ⟨NormalReadout.ofEvaluation_regular σ a b hb0,
    (NormalReadout.ofEvaluation_specialize σ a b hb0).trans (congrArg₂ (· / ·) ha hb)⟩

/-- Set the top complete letter to the root of the cell normal and keep all other
complete letters unchanged. -/
noncomputable def letterSpecialization (S : ℕ+) (root : LambdaField) : Lambda →+* LambdaField :=
  MvPolynomial.eval₂Hom (algebraMap ℚ LambdaField)
    (fun j => if j = S then root else algebraMap Lambda LambdaField (MvPolynomial.X j))

/-- The normal substitution fixes a polynomial not involving the top complete letter. -/
theorem letterSpecialization_eq_of_notMem_vars {S : ℕ+} (root : LambdaField)
    {a : Lambda} (ha : S ∉ a.vars) :
    letterSpecialization S root a = algebraMap Lambda LambdaField a := by
  have hId : MvPolynomial.eval₂Hom (algebraMap ℚ LambdaField)
      (fun j : ℕ+ => algebraMap Lambda LambdaField (MvPolynomial.X j)) =
      algebraMap Lambda LambdaField := by
    apply MvPolynomial.ringHom_ext
    · intro q
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrFun (congrArg DFunLike.coe (RingHom.ext_rat
        ((algebraMap Lambda LambdaField).comp MvPolynomial.C) (algebraMap ℚ LambdaField))) q).symm
    · simp
  rw [← RingHom.congr_fun hId a]
  unfold letterSpecialization
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro j hj _
  have hj' : j ≠ S := fun h => ha (h ▸ hj)
  simp [hj']

/-- The top-letter specialization kills a cell prime in the form `c h_S + r`. -/
theorem letterSpecialization_cell_prime {S : ℕ+} {c r : Lambda} (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) :
    letterSpecialization S (-(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c))
      (c * MvPolynomial.X S + r) = 0 := by
  have hc' : algebraMap Lambda LambdaField c ≠ 0 :=
    fun h => hc (IsFractionRing.injective Lambda LambdaField (h.trans (map_zero _).symm))
  rw [map_add, map_mul, letterSpecialization_eq_of_notMem_vars _ hcS,
    letterSpecialization_eq_of_notMem_vars _ hrS]
  simp only [letterSpecialization, MvPolynomial.eval₂Hom_X', ite_true]
  rw [mul_neg, mul_comm _ (_ / _), div_mul_cancel₀ _ hc', neg_add_cancel]

/-- The terminal monic `f/c` is regular and zero at the normal of its top-linear prime `f`. -/
theorem cell_monic_specializes_zero {S : ℕ+} {c r : Lambda} {χ : LambdaField} (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars)
    (hχ : χ = algebraMap Lambda LambdaField (c * MvPolynomial.X S + r) /
      algebraMap Lambda LambdaField c) :
    let N := NormalReadout.ofEvaluation
      (letterSpecialization S
        (-(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c)))
    ∃ h : χ ∈ N.regular, N.specialize ⟨χ, h⟩ = 0 := by
  subst χ
  let σ := letterSpecialization S
    (-(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c))
  have hc' : σ c ≠ 0 := by
    rw [letterSpecialization_eq_of_notMem_vars _ hcS]
    exact fun h => hc (IsFractionRing.injective Lambda LambdaField (h.trans (map_zero _).symm))
  refine ⟨NormalReadout.ofEvaluation_regular σ _ c hc', ?_⟩
  rw [NormalReadout.ofEvaluation_specialize _ _ _ hc', letterSpecialization_cell_prime hc hcS hrS,
    zero_div]

/-- The coefficients through the specified degree admit specialization at the normal. -/
def RegularThrough (R : Subring LambdaField) (n : ℕ) (U : LambdaField⟦X⟧) : Prop :=
  ∀ j ≤ n, coeff j U ∈ R

private theorem RegularThrough.mul {R : Subring LambdaField} {n : ℕ} {U V : LambdaField⟦X⟧}
    (hU : RegularThrough R n U) (hV : RegularThrough R n V) : RegularThrough R n (U * V) := by
  intro j hj
  rw [coeff_mul]
  apply R.sum_mem
  intro q hq
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  exact R.mul_mem (hU _ (by omega)) (hV _ (by omega))

private theorem RegularThrough.inv {R : Subring LambdaField} {n : ℕ} {U : LambdaField⟦X⟧}
    (hU : RegularThrough R n U) (h0 : constantCoeff U = 1) : RegularThrough R n U⁻¹ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rw [coeff_inv, h0, inv_one]
    split_ifs
    · exact R.one_mem
    · rw [neg_one_mul]
      apply R.neg_mem
      apply R.sum_mem
      intro q hq
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      split_ifs with hlt
      · exact R.mul_mem (hU _ (by omega)) (ih _ hlt (by omega))
      · exact R.zero_mem

private theorem NormalReadout.hall_regular (N : NormalReadout) {m n : ℕ}
    {f : LambdaField⟦X⟧} (hf : RegularThrough N.regular m f)
    {Q : LambdaField⟦X⟧} (hQ : RegularThrough N.regular n Q) :
    RegularThrough N.regular n (serD (properDirection m f) Q) := by
  intro j hj
  let T (k : ℕ) := coeff (k + 1) f • extendDer (variationDer (k + 1) m)
  let ev : DerOn LambdaField →+ LambdaField :=
    { toFun := fun D => D (coeff j Q)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsum := map_sum ev T (Finset.range m)
  change properDirection m f (coeff j Q) = ∑ k ∈ Finset.range m, (T k) (coeff j Q) at hsum
  simp only [T, Derivation.smul_apply, smul_eq_mul] at hsum
  rw [coeff_serD, hsum]
  apply N.regular.sum_mem
  intro k hk
  exact N.regular.mul_mem (hf _ (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    (N.derivative_regular _ (hQ j hj))

private theorem regular_shift_input {R : Subring LambdaField} {m p w : ℕ}
    {u : ClosedPath.Coeff LambdaField w} (hu : ∀ i, u i ∈ R) :
    RegularThrough R m (X ^ p * ofVec w u) := by
  intro i _
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hi
  · by_cases h : i - p < w + 1
    · rw [coeff_ofVec_of_lt _ h]
      exact hu ⟨i - p, h⟩
    · rw [coeff_ofVec_of_not_lt _ h]
      exact R.zero_mem
  · exact R.zero_mem

private theorem coeff_response_head {m p w : ℕ} {K : Type*} [Field K]
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) (hfit : p + w ≤ m)
    (u : Fin (w + 1) → K) (i : Fin (w + 1)) :
    coeff (p + i) (projSeries m L H (X ^ p * ofVec w u)) =
      (blk (projOp m L H) p p (w + 1) *ᵥ u) i := by
  have hi := i.isLt
  let e (j : Fin (w + 1)) : Fin (m + 1) := ⟨p + j, by have := j.isLt; omega⟩
  have hinj : Function.Injective e := fun a b h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [projSeries, coeff_ofVec_of_lt _ (by omega)]
  simp only [Matrix.mulVec, dotProduct, SkewRestorationClock.Operators.blk, Matrix.of_apply,
    coeffVec]
  have hF (z : Fin (m + 1)) (hz : z ∉ Finset.univ.image e) :
      projOp m L H ⟨p + i, by omega⟩ z * coeff (z : ℕ) (X ^ p * ofVec w u) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hp : p ≤ (z : ℕ)
    · rw [ite_eq_left hp]
      by_cases hw : (z : ℕ) - p < w + 1
      · exact (hz (Finset.mem_image.mpr ⟨⟨(z : ℕ) - p, hw⟩, Finset.mem_univ _,
          Fin.ext (Nat.add_sub_of_le hp)⟩)).elim
      · rw [coeff_ofVec_of_not_lt _ hw, mul_zero]
    · rw [ite_eq_right hp, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun z _ hz => hF z hz),
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := j.isLt
  change projOp m L H (e i) (e j) * coeff (p + j) (X ^ p * ofVec w u) =
    ext (projOp m L H) (e i) (e j) * u j
  rw [ext_fin, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
    coeff_ofVec_of_lt _ h]

/-- The first projected head in the indicated reading of a profile. For the cell itself this is
its terminal proper head since the span is `p + w`. -/
noncomputable def head {n : ℕ} (P : Profile n) (p w : ℕ) : ClosedPath.Block LambdaField w :=
  blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) p p (w + 1)

private theorem tangent_cell_monic {k p w m : ℕ} (K : Profile k) (hK : Prof.span K = p + w)
    (u : ClosedPath.Coeff LambdaField w) (D : DerOn LambdaField)
    (hD : IsVariation D m jtSeries (X ^ p * ofVec w u)) (hm : p + w < m) :
    D (coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries)) =
      ClosedPath.rho (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w)
        u := by
  let L := Prof.properPaddedInverse K
  let W := properWeight L jtSeries
  rw [derivation_chi_toeplitz D (Prof.isPaddedInverse_properPaddedInverse K)]
  rw [coeff_mul_congr_right (b' := jtSeries * (X ^ p * ofVec w u))
    (fun j hj => hD j (by omega)) (le_refl (Prof.span K))]
  rw [show unitU (Prof.span K) (antiT L) jtSeries * unitU (Prof.span K) L jtSeries *
      (jtSeries * (X ^ p * ofVec w u)) = X ^ p * (W * ofVec w u) by
        simp only [W, properWeight, wOf]; ring]
  change coeff (Prof.span K) (X ^ p * (W * ofVec w u)) =
    ClosedPath.rho (headCoefficientWeight W w) u
  rw [hK, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
    coeff_mul_eq_sum_rev]
  simp only [ClosedPath.rho, headCoefficientWeight, dotProduct, coeff_ofVec_fin]

private theorem response_difference_multiple {R : Subring LambdaField} {s : ℕ}
    {A B Q : LambdaField⟦X⟧} {χ : LambdaField} (D : DerOn LambdaField)
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1) (hχ : D χ = 0)
    (h : Through s (A - B) (C χ * Q))
    (hAi : RegularThrough R s A⁻¹) (hBi : RegularThrough R s B⁻¹)
    (hQ : RegularThrough R s Q) (hDQ : RegularThrough R s (serD D Q))
    (hDB : RegularThrough R s (serD D B)) :
    ∀ n ≤ s, ∃ q ∈ R, coeff n (A⁻¹ * serD D A - B⁻¹ * serD D B) = χ * q := by
  have hD : Through s (serD D A - serD D B) (C χ * serD D Q) := by
    have hC : serD D (C χ) = 0 := by
      ext n
      by_cases hn : n = 0
      · subst n
        simp [coeff_serD, hχ]
      · simp [coeff_serD, coeff_C, hn]
    have hh := h.serD D
    rwa [serD_sub, serD_mul, hC, zero_mul, zero_add] at hh
  have he : A⁻¹ * serD D A - B⁻¹ * serD D B =
      A⁻¹ * ((serD D A - serD D B) - (A - B) * (B⁻¹ * serD D B)) := by
    have hAA := PowerSeries.inv_mul_cancel A (hA ▸ one_ne_zero)
    have hBB := PowerSeries.mul_inv_cancel B (hB ▸ one_ne_zero)
    linear_combination (B⁻¹ * serD D B) * hAA - (A⁻¹ * serD D B) * hBB
  have hr : RegularThrough R s (serD D Q - Q * (B⁻¹ * serD D B)) := by
    intro j hj
    rw [map_sub]
    exact R.sub_mem (hDQ j hj) ((hQ.mul (hBi.mul hDB)) j hj)
  have hreg := hAi.mul hr
  intro n hn
  refine ⟨_, hreg n hn, ?_⟩
  rw [he, ((Through.refl A⁻¹).mul (hD.sub (h.mul (Through.refl (B⁻¹ * serD D B))))) n hn]
  rw [show A⁻¹ * (C χ * serD D Q - (C χ * Q) * (B⁻¹ * serD D B)) =
    C χ * (A⁻¹ * (serD D Q - Q * (B⁻¹ * serD D B))) by ring, coeff_C_mul]

private theorem gOf_cast {m n : ℕ} (h : m = n)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    gOf n jtSeries (h ▸ L) = gOf m jtSeries L := by
  cases h
  rfl

/-- The two readings of a Schur-equivalent cell give the same incident product through its span. -/
theorem cell_incident_product_of_schur_eq {a c : ℕ} (E : Profile a) (K : Profile c)
    (hE : E.schur = K.schur) :
    Through (Prof.span K) (gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E))
      (unitU (Prof.span K) (Prof.properPaddedInverse K) jtSeries *
        unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries) := by
  have hm := operator_span_eq_of_schur_eq E K hE
  have hh := (schur_eq_paired_proper E K rfl hm.symm hE
    (by have := E.xi_pos 0; unfold Prof.span; omega)).1
  change (∀ j ≤ Prof.span E, coeff j (gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E)) =
    coeff j (gOf (Prof.span E) jtSeries (hm.symm ▸ Prof.properPaddedInverse K))) at hh
  rw [gOf_cast] at hh
  intro n hn
  rw [mul_comm]
  exact hh n (hn.trans_eq hm.symm)

private theorem eq_on_kernel_of_low (N : NormalReadout) {w : ℕ}
    {ρ : ClosedPath.Coeff LambdaField w} {A B : ClosedPath.Block LambdaField w}
    (lowρ : ∀ i, ρ i ∈ N.low) (last : ρ (Fin.last w) = 1)
    (h : ∀ u : ClosedPath.Coeff LambdaField w, (∀ i, u i ∈ N.low) →
      ClosedPath.rho ρ u = 0 → A *ᵥ u = B *ᵥ u) :
    ∀ u, ClosedPath.rho ρ u = 0 → A *ᵥ u = B *ᵥ u := by
  let e (j : Fin (w + 1)) : ClosedPath.Coeff LambdaField w := Pi.single j 1
  let basis (j : Fin (w + 1)) := e j - ρ j • e (Fin.last w)
  have hb (j : Fin (w + 1)) : A *ᵥ basis j = B *ᵥ basis j := by
    apply h
    · intro i
      have he (j : Fin (w + 1)) : e j i ∈ N.low := by
        by_cases hj : i = j <;> simp [e, hj]
      exact N.low.sub_mem (he j) (N.low.mul_mem (lowρ j) (he _))
    · simp [basis, e, ClosedPath.rho, dotProduct_sub, dotProduct_smul, last, smul_eq_mul]
  intro u hu
  have hu' : u = ∑ j, u j • basis j := by
    simp only [basis, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    have hsum : ∑ j, u j • e j = u := by
      simpa only [e, ← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single u
    rw [hsum]
    have hz : ∑ j, u j * ρ j = 0 := by
      simpa only [ClosedPath.rho, dotProduct, mul_comm] using hu
    simp [hz]
  rw [hu']
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hb]

private theorem unitU_antiT_zero {k : ℕ} (K : Profile k) :
    constantCoeff (unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries) = 1 := by
  apply constantCoeff_unitU
  intro i
  rw [antiT_apply]
  exact (Prof.isPaddedInverse_properPaddedInverse K).col_eq_zero _ _ (by
    simpa using Prof.properPadded_last_notMem K)

private theorem cell_weight_last {k w : ℕ} (K : Profile k) :
    headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w
      (Fin.last w) = 1 := by
  change coeff (w - w) (properWeight (Prof.properPaddedInverse K) jtSeries) = 1
  rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  unfold properWeight wOf
  rw [map_mul, map_mul, constantCoeff_jtSeries, Prof.unitU_zero, unitU_antiT_zero, one_mul, one_mul]

private theorem NormalReadout.action_eq {w : ℕ} (N : NormalReadout)
    {χ : LambdaField} {A B : ClosedPath.Block LambdaField w} {u : ClosedPath.Coeff LambdaField w}
    (hχ : χ ∈ N.regular) (normal : N.specialize ⟨χ, hχ⟩ = 0)
    (low : ∀ i j, (A - B) i j ∈ N.low)
    (hu : ∀ i, u i ∈ N.low) (h : ∀ i, ∃ q ∈ N.regular, (A *ᵥ u) i - (B *ᵥ u) i = χ * q) :
    A *ᵥ u = B *ᵥ u := by
  funext i
  obtain ⟨q, hq, heq⟩ := h i
  have hd : (A *ᵥ u) i - (B *ᵥ u) i ∈ N.low := by
    rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact N.low.sum_mem (fun j _ => N.low.mul_mem (low i j) (hu j))
  have eqR : (⟨_, N.low_regular hd⟩ : N.regular) = ⟨χ, hχ⟩ * ⟨q, hq⟩ := Subtype.ext heq
  have hz := congrArg N.specialize eqR
  rw [map_mul, normal, zero_mul, N.specialize_low _ hd] at hz
  exact sub_eq_zero.mp hz

/-- The two actual directed profiles feeding the ends of a reduced border. -/
structure BorderEnds where
  /-- The first directed profile in the border product. -/
  near : Σ n, Profile n
  /-- The second directed profile in the border product. -/
  far : Σ n, Profile n

private noncomputable def profileInput (P : Σ n, Profile n) : LambdaField⟦X⟧ :=
  unitU (Prof.span P.2) (Prof.properPaddedInverse P.2) jtSeries

private theorem unitU_cast {m n : ℕ} (h : m = n)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    unitU n (h ▸ L) jtSeries = unitU m L jtSeries := by
  cases h
  rfl

private theorem profileInput_turn {n : ℕ} (P : Profile n) :
    profileInput ⟨n, P.rotate⟩ =
      unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries := by
  rw [← proper_padded_inverse_rotate P, unitU_cast]
  rfl

/-- The undifferentiated product of the two incident proper inputs. -/
noncomputable def BorderEnds.inputProduct (Z : BorderEnds) : LambdaField⟦X⟧ :=
  profileInput Z.near * profileInput Z.far

/-- The sum of the actual incident head blocks of the two directed profiles. -/
noncomputable def BorderEnds.headSum (Z : BorderEnds) (p w : ℕ) : ClosedPath.Block LambdaField w :=
  head Z.near.2 p w + head Z.far.2 p w

private theorem BorderEnds.input_normalized (Z : BorderEnds) :
    constantCoeff Z.inputProduct = 1 := by
  rw [inputProduct, map_mul, profileInput, profileInput, Prof.unitU_zero, Prof.unitU_zero, one_mul]

private theorem BorderEnds.log_readout (Z : BorderEnds) {p w m : ℕ} {D : DerOn LambdaField}
    (hn : p + w ≤ Prof.span Z.near.2) (hf : p + w ≤ Prof.span Z.far.2)
    (hn' : Prof.span Z.near.2 ≤ m) (hf' : Prof.span Z.far.2 ≤ m)
    (u : ClosedPath.Coeff LambdaField w) (hD : IsVariation D m jtSeries (X ^ p * ofVec w u))
    (i : Fin (w + 1)) :
    coeff (p + i) (Z.inputProduct⁻¹ * serD D Z.inputProduct) = -(Z.headSum p w *ᵥ u) i := by
  let A := profileInput Z.near
  let B := profileInput Z.far
  have hA := PowerSeries.inv_mul_cancel A (show constantCoeff A ≠ 0 from
    (Prof.unitU_zero Z.near.2) ▸ one_ne_zero)
  have hB := PowerSeries.inv_mul_cancel B (show constantCoeff B ≠ 0 from
    (Prof.unitU_zero Z.far.2) ▸ one_ne_zero)
  have hlog : B⁻¹ * A⁻¹ * (serD D A * B + A * serD D B) =
      A⁻¹ * serD D A + B⁻¹ * serD D B := by
    linear_combination (A⁻¹ * serD D A) * hB + (B⁻¹ * serD D B) * hA
  change coeff (p + i) ((A * B)⁻¹ * serD D (A * B)) = _
  rw [serD_mul, PowerSeries.mul_inv_rev, hlog, map_add]
  have hi := i.isLt
  unfold A B profileInput
  rw [coeff_log_unit D (Prof.isPaddedInverse_properPaddedInverse Z.near.2)
      (Prof.properPadded_last_notMem Z.near.2) (fun j hj => hD j (by omega)) (by omega),
    coeff_log_unit D (Prof.isPaddedInverse_properPaddedInverse Z.far.2)
      (Prof.properPadded_last_notMem Z.far.2) (fun j hj => hD j (by omega)) (by omega),
    coeff_response_head _ _ hn, coeff_response_head _ _ hf]
  rw [headSum, Matrix.add_mulVec, Pi.add_apply, neg_add]
  rfl

/-- The sharp finite relation from a matched border, with no restriction on the position
of the source border. An undifferentiated cofactor identity gives equality of the *actual*
two-head actions on the cell kernel, including the constant row. -/
theorem matched_border_head_actions {k p w : ℕ} (K : Profile k) (hK : Prof.span K = p + w)
    (hp : 0 < p) (F H : BorderEnds) (N : NormalReadout) (Q : LambdaField⟦X⟧)
    (fitF : p + w ≤ Prof.span F.near.2 ∧ p + w ≤ Prof.span F.far.2)
    (fitH : p + w ≤ Prof.span H.near.2 ∧ p + w ≤ Prof.span H.far.2)
    (regH : RegularThrough N.regular (p + w) H.inputProduct)
    (regQ : RegularThrough N.regular (p + w) Q)
    (hχ : coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ∈
      N.regular)
    (normal : N.specialize ⟨_, hχ⟩ = 0)
    (low : ∀ i j, (H.headSum p w - F.headSum p w) i j ∈ N.low)
    (lowρ : ∀ i, headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w i ∈
      N.low)
    (cofactor : Through (p + w) (F.inputProduct - H.inputProduct)
      (C (coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries)) * Q)) :
    ∀ u, ClosedPath.rho
      (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w) u = 0 →
      H.headSum p w *ᵥ u = F.headSum p w *ᵥ u := by
  apply eq_on_kernel_of_low N lowρ (cell_weight_last K)
  intro u hu hρ
  let m := max (p + w + 1)
    (max (max (Prof.span F.near.2) (Prof.span F.far.2))
      (max (Prof.span H.near.2) (Prof.span H.far.2)))
  let f := (X : LambdaField⟦X⟧) ^ p * ofVec w u
  let D := properDirection m f
  have hf0 : coeff 0 f = 0 := coeff_lt_shift_mul _ _ hp
  have hD := properDirection_isVariation m hf0
  have ht := tangent_cell_monic K hK u D hD (by dsimp [m]; omega)
  rw [hρ] at ht
  have regf : RegularThrough N.regular m f := regular_shift_input fun i => N.low_regular (hu i)
  have regF : RegularThrough N.regular (p + w) F.inputProduct := by
    intro i hi
    have e := cofactor i hi
    rw [map_sub, coeff_C_mul] at e
    rw [eq_add_of_sub_eq' e]
    exact N.regular.add_mem (regH i hi) (N.regular.mul_mem hχ (regQ i hi))
  have he := response_difference_multiple D F.input_normalized H.input_normalized ht cofactor
    (regF.inv F.input_normalized) (regH.inv H.input_normalized) regQ
    (N.hall_regular regf regQ) (N.hall_regular regf regH)
  apply N.action_eq hχ normal low hu
  intro i
  obtain ⟨q, hq, heq⟩ := he (p + i) (by have := i.isLt; omega)
  rw [map_sub, F.log_readout fitF.1 fitF.2 (by dsimp [m]; omega) (by dsimp [m]; omega) u hD,
    H.log_readout fitH.1 fitH.2 (by dsimp [m]; omega) (by dsimp [m]; omega) u hD,
    neg_sub_neg] at heq
  exact ⟨q, hq, heq⟩

/-- A matched interior source border yields free-first for the actual mate and cell blocks.
`cofactor` is the undifferentiated congruence: the two source incidences are the two readings
of `E`, and the mate incidences are the parent in the chosen reading and the opposite end of
`K`. It includes the cofactor quotient, regular at the cell normal through `p + w`.
No differentiated congruence or admission condition is assumed. -/
theorem free_first_of_interior_cofactor {a b c p w : ℕ} (E : Profile a) (H : Profile b)
    (K : Profile c) (hE : E.schur = K.schur) (hK : Prof.span K = p + w)
    (hH : p + w < Prof.span H) (hp : 0 < p) (N : NormalReadout)
    (Q : LambdaField⟦X⟧)
    (hB : RegularThrough N.regular (p + w)
      (unitU (Prof.span H) (Prof.properPaddedInverse H) jtSeries))
    (hV : RegularThrough N.regular (p + w)
      (unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries))
    (hQ : RegularThrough N.regular (p + w) Q)
    (hχ : coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ∈
      N.regular)
    (normal : N.specialize ⟨_, hχ⟩ = 0)
    (lowH : ∀ i j, head H p w i j ∈ N.low) (lowK : ∀ i j, head K p w i j ∈ N.low)
    (lowρ : ∀ i, headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w i ∈
      N.low)
    (cofactor : Through (p + w)
      (gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E) -
        unitU (Prof.span H) (Prof.properPaddedInverse H) jtSeries *
          unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries)
      (C (coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries)) * Q)) :
    ∀ u, ClosedPath.rho
      (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w) u = 0 →
      head H p w *ᵥ u = head K p w *ᵥ u := by
  let s := p + w
  let χ := coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries)
  let A := unitU (Prof.span K) (Prof.properPaddedInverse K) jtSeries
  let B := unitU (Prof.span H) (Prof.properPaddedInverse H) jtSeries
  let V := unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries
  let F : BorderEnds := ⟨⟨c, K⟩, ⟨c, K.rotate⟩⟩
  let M : BorderEnds := ⟨⟨b, H⟩, ⟨c, K.rotate⟩⟩
  have hF : F.inputProduct = A * V := by
    change A * profileInput ⟨c, K.rotate⟩ = _
    rw [profileInput_turn]
  have hM : M.inputProduct = B * V := by
    change B * profileInput ⟨c, K.rotate⟩ = _
    rw [profileInput_turn]
  have hG : Through s (A * V) (gOf (Prof.span E) jtSeries (Prof.properPaddedInverse E)) :=
    fun d hd => (cell_incident_product_of_schur_eq E K hE d (by rw [hK]; exact hd)).symm
  have hdiff : Through s (F.inputProduct - M.inputProduct) (C χ * Q) := by
    rw [hF, hM]
    exact (hG.sub (Through.refl (B * V))).trans cofactor
  have ht : s ≤ Prof.span K.rotate := by rw [operator_span_rotate, hK]
  have hlow (i j : Fin (w + 1)) : (M.headSum p w - F.headSum p w) i j ∈ N.low := by
    change ((head H p w + head K.rotate p w) - (head K p w + head K.rotate p w)) i j ∈ N.low
    simp only [Matrix.sub_apply, Matrix.add_apply, add_sub_add_right_eq_sub]
    exact N.low.sub_mem (lowH i j) (lowK i j)
  intro u hu
  exact add_right_cancel (by
    simpa only [BorderEnds.headSum, F, M, Matrix.add_mulVec] using
      matched_border_head_actions K hK hp F M N Q ⟨hK.ge, ht⟩ ⟨hH.le, ht⟩
        (hM ▸ hB.mul hV) hQ hχ normal hlow lowρ hdiff u hu)

private theorem head_block_cast {m n p w : ℕ} (h : m = n)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    blk (projOp n (h ▸ L) jtSeries) p p (w + 1) =
      blk (projOp m L jtSeries) p p (w + 1) := by
  cases h
  rfl

private theorem paired_heads_of_schur {a b p w : ℕ} (E : Profile a) (K : Profile b)
    (hS : E.schur = K.schur) :
    head E p w + head E.rotate p w = head K p w + head K.rotate p w := by
  have h := congrArg
    (fun A : Matrix (Fin (Prof.span E + 1)) (Fin (Prof.span E + 1)) LambdaField =>
      blk A p p (w + 1)) (schur_eq_actual_paired_proper E K hS).2
  simpa only [blk_add, head_block_cast, head] using h

private theorem adjoint_action_of_positive_rows {w : ℕ} {ρ : ClosedPath.Coeff LambdaField w}
    {A B : ClosedPath.Block LambdaField w}
    (h : ∀ i j, i ≠ 0 → A i j = B i j) {u : ClosedPath.Coeff LambdaField w}
    (hu : ClosedPath.rho ρ u = 0) :
    ClosedPath.adjoint ρ A *ᵥ u = ClosedPath.adjoint ρ B *ᵥ u := by
  have h0 : (ClosedPath.gram ρ *ᵥ u) 0 = 0 := by
    simpa only [ClosedPath.gram, Matrix.mulVec, dotProduct, Fin.val_zero, zero_add,
      dite_eq_left (Fin.isLt _), Fin.eta, ClosedPath.rho] using hu
  have hz : (A - B)ᵀ *ᵥ (ClosedPath.gram ρ *ᵥ u) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · subst j
      rw [show ∑ k, ClosedPath.gram ρ (0 : Fin (w + 1)) k * u k = 0 from h0, mul_zero]
    · rw [h j i hj, sub_self, zero_mul]
  apply sub_eq_zero.mp
  rw [← Matrix.sub_mulVec, show ClosedPath.adjoint ρ A - ClosedPath.adjoint ρ B =
      ClosedPath.adjoint ρ (A - B) by
        simp only [ClosedPath.adjoint, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub],
    ClosedPath.adjoint, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

/-- At a source end, the reflected cut blocks and the positive-row cap comparison replace
the second incident source head by the terminal cell head on `R₀`. The two source and mate
terminal sums then agree by Schur equality. Neither step assumes a source-to-mate head action. -/
theorem free_first_of_end_cofactor {a b c d p w t : ℕ} (E : Profile a) (F : Profile b)
    (H : Profile c) (K : Profile d) (hE : E.schur = K.schur) (hK : Prof.span K = p + w)
    (hp : 0 < p) (hf : p + w ≤ Prof.span F) (hh : p + w ≤ Prof.span H)
    (N : NormalReadout) (Q : LambdaField⟦X⟧) :
    let S : BorderEnds := ⟨⟨b, F.rotate⟩, ⟨a, E⟩⟩
    let M : BorderEnds := ⟨⟨c, H⟩, ⟨d, K.rotate⟩⟩
    let ρ := headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries) w
    let χ := coeff (Prof.span K) (valueV (Prof.span K) (Prof.properPaddedInverse K) jtSeries)
    ∀ (hχ : χ ∈ N.regular), N.specialize ⟨χ, hχ⟩ = 0 →
      RegularThrough N.regular (p + w) M.inputProduct →
      RegularThrough N.regular (p + w) Q →
      (∀ i j, (M.headSum p w - S.headSum p w) i j ∈ N.low) →
      (∀ i, ρ i ∈ N.low) →
      Through (p + w) (S.inputProduct - M.inputProduct) (C χ * Q) →
      head F.rotate p w = ClosedPath.adjoint ρ (head F t w) →
      head E.rotate p w = ClosedPath.adjoint ρ (head E 0 w) →
      (∀ i j, i ≠ 0 → head F t w i j = head E 0 w i j) →
      ∀ u, ClosedPath.rho ρ u = 0 → head H p w *ᵥ u = head K p w *ᵥ u := by
  dsimp only
  intro hχ normal regM regQ low lowρ cofactor turnF turnE cap u hu
  have hs := operator_span_eq_of_schur_eq E K hE
  have h := matched_border_head_actions K hK hp ⟨⟨b, F.rotate⟩, ⟨a, E⟩⟩
    ⟨⟨c, H⟩, ⟨d, K.rotate⟩⟩ N Q ⟨by simpa only [operator_span_rotate] using hf, hK.ge.trans hs.ge⟩
    ⟨hh, by rw [operator_span_rotate, hK]⟩ regM regQ hχ normal low lowρ cofactor u hu
  have ht : head F.rotate p w *ᵥ u = head E.rotate p w *ᵥ u := by
    rw [turnF, turnE]
    exact adjoint_action_of_positive_rows cap hu
  simp only [BorderEnds.headSum, Matrix.add_mulVec] at h
  have he := congrArg (fun A : ClosedPath.Block LambdaField w => A *ᵥ u)
    (paired_heads_of_schur (p := p) (w := w) E K hE)
  simp only [Matrix.add_mulVec] at he
  rw [ht, add_comm (head E.rotate p w *ᵥ u), he] at h
  exact add_right_cancel h

end CellAdmission
end SkewRestorationTensor
