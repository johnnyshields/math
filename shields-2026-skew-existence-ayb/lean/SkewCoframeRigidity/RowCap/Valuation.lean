/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/Valuation.lean (the cited common cut window of the coframe paper)
import SkewCofactorIndependence.CornerMinors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Squared-index valuation on the physical fraction field

Extends the polynomial cost and initial form by cross multiplication, as used in
«Cap rigidity and coframe comparison» (`sec:fixed-caps`, `sc:row-cap-prefix`).
-/

namespace SkewCoframeRigidity.RowCap

open SkewCofactorIndependence

/-- The fraction field of the physical complete-function polynomial ring. -/
abbrev K := FractionRing CompleteRing

/-- The canonical inclusion of the physical polynomial ring. -/
noncomputable abbrev toFrac : CompleteRing →+* K := algebraMap CompleteRing K

/-- The weight `j²` of the positive complete generator `h_j`. -/
def sqWeight : ℕ+ → ℝ := Base.squareWeight.generatorWeight

lemma toFrac_injective : Function.Injective toFrac := IsFractionRing.injective CompleteRing K

@[simp] lemma toFrac_ne_zero {p : CompleteRing} : toFrac p ≠ 0 ↔ p ≠ 0 :=
  map_ne_zero_iff _ toFrac_injective

private theorem exists_rep (q : K) : ∃ pd : CompleteRing × CompleteRing,
    pd.2 ≠ 0 ∧ toFrac pd.1 / toFrac pd.2 = q := by
  obtain ⟨p, d, h, he⟩ := IsFractionRing.div_surjective CompleteRing q
  exact ⟨(p, d), nonZeroDivisors.ne_zero h, he⟩

private noncomputable def rep (q : K) : CompleteRing × CompleteRing := (exists_rep q).choose

private theorem rep_spec (q : K) : (rep q).2 ≠ 0 ∧
    toFrac (rep q).1 / toFrac (rep q).2 = q := (exists_rep q).choose_spec

/-- Squared-index order, with infinity at zero. -/
noncomputable def fracVal (q : K) : WithTop ℝ :=
  Base.monomialValuation sqWeight (rep q).1 +
    ((-Base.leastWeight sqWeight (rep q).2 : ℝ) : WithTop ℝ)

/-- The Laurent initial form, independent of the chosen numerator and denominator. -/
noncomputable def fracInitial (q : K) : K :=
  toFrac (Base.initialForm sqWeight (rep q).1) / toFrac (Base.initialForm sqWeight (rep q).2)

private theorem cross_eq {p d r s : CompleteRing} (hd : d ≠ 0) (hs : s ≠ 0)
    (h : toFrac p / toFrac d = toFrac r / toFrac s) : p * s = r * d := by
  apply toFrac_injective
  simpa only [map_mul] using (div_eq_div_iff (toFrac_ne_zero.mpr hd) (toFrac_ne_zero.mpr hs)).mp h

private theorem fracVal_rep_eq {p d r s : CompleteRing} (hd : d ≠ 0) (hs : s ≠ 0)
    (h : p * s = r * d) :
    Base.monomialValuation sqWeight p + ((-Base.leastWeight sqWeight d : ℝ) : WithTop ℝ) =
      Base.monomialValuation sqWeight r + ((-Base.leastWeight sqWeight s : ℝ) : WithTop ℝ) := by
  by_cases hp : p = 0
  · have hr : r = 0 := by simpa [hp, hd, eq_comm (a := (0 : CompleteRing))] using h
    simp [hp, hr]
  · have hr : r ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero hp hs)
    have hv := congrArg (Base.leastWeight sqWeight) h
    rw [Base.leastWeight_mul hp hs, Base.leastWeight_mul hr hd] at hv
    rw [Base.monomialValuation_eq_coe hp, Base.monomialValuation_eq_coe hr, ← WithTop.coe_add,
      ← WithTop.coe_add]
    congr 1
    linarith

/-- The order of a fraction is its numerator's valuation minus the denominator's cost. -/
theorem fracVal_div (p d : CompleteRing) (hd : d ≠ 0) :
    fracVal (toFrac p / toFrac d) =
      Base.monomialValuation sqWeight p + ((-Base.leastWeight sqWeight d : ℝ) : WithTop ℝ) := by
  let q := toFrac p / toFrac d
  exact fracVal_rep_eq (rep_spec q).1 hd (cross_eq (rep_spec q).1 hd (rep_spec q).2)

/-- The initial form of a fraction is the quotient of the two initial forms. -/
theorem fracInitial_div (p d : CompleteRing) (hd : d ≠ 0) :
    fracInitial (toFrac p / toFrac d) =
      toFrac (Base.initialForm sqWeight p) / toFrac (Base.initialForm sqWeight d) := by
  let q := toFrac p / toFrac d
  have hh := (rep_spec q).1
  have he := cross_eq hh hd (rep_spec q).2
  change toFrac (Base.initialForm sqWeight (rep q).1) /
    toFrac (Base.initialForm sqWeight (rep q).2) = _
  by_cases hp : p = 0
  · have hr : (rep q).1 = 0 := by simpa [hp, hd] using he
    simp [hp, hr]
  · have hr : (rep q).1 ≠ 0 := left_ne_zero_of_mul (he.symm ▸ mul_ne_zero hp hh)
    apply (div_eq_div_iff (toFrac_ne_zero.mpr (Base.initialForm_ne_zero hh))
      (toFrac_ne_zero.mpr (Base.initialForm_ne_zero hd))).mpr
    rw [← map_mul, ← map_mul, ← Base.initialForm_mul hr hd, ← Base.initialForm_mul hp hh, he]

@[simp] theorem fracVal_toFrac (p : CompleteRing) :
    fracVal (toFrac p) = Base.monomialValuation sqWeight p := by
  simpa [Base.leastWeight_eq_of_homogeneous (one_ne_zero : (1 : CompleteRing) ≠ 0)
    (MvPolynomial.isWeightedHomogeneous_one ℚ sqWeight)] using fracVal_div p 1 one_ne_zero

@[simp] theorem fracVal_zero : fracVal 0 = ⊤ := by
  simpa only [map_zero, Base.monomialValuation_zero] using fracVal_toFrac 0

theorem fracVal_eq_top_iff {q : K} : fracVal q = ⊤ ↔ q = 0 := by
  obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  have hd' := nonZeroDivisors.ne_zero hd
  simp only [fracVal_div _ _ hd', WithTop.add_eq_top, WithTop.coe_ne_top, or_false,
    Base.monomialValuation_eq_top_iff, div_eq_zero_iff, toFrac_ne_zero.mpr hd']
  exact (map_eq_zero_iff _ toFrac_injective).symm

theorem common_denom (p d r s : CompleteRing) (hd : d ≠ 0) (hs : s ≠ 0) :
    toFrac p / toFrac d = toFrac (p * s) / toFrac (d * s) ∧
    toFrac r / toFrac s = toFrac (r * d) / toFrac (d * s) := by
  have hd' := toFrac_ne_zero.mpr hd
  have hs' := toFrac_ne_zero.mpr hs
  simp only [map_mul]
  constructor <;> field_simp

/-- The sum cannot have cost below both parent costs. -/
theorem fracVal_add_ge (q r : K) : min (fracVal q) (fracVal r) ≤ fracVal (q + r) := by
  obtain ⟨p, d, hdp, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  obtain ⟨a, s, hsa, rfl⟩ := IsFractionRing.div_surjective CompleteRing r
  have hd := nonZeroDivisors.ne_zero hdp
  have hs := nonZeroDivisors.ne_zero hsa
  obtain ⟨h₁, h₂⟩ := common_denom p d a s hd hs
  rw [h₁, h₂, ← add_div, ← map_add]
  simp only [fracVal_div _ _ (mul_ne_zero hd hs)]
  have h := Base.monomialValuation_add_ge sqWeight (p * s) (a * d)
  rcases le_total (Base.monomialValuation sqWeight (p * s))
      (Base.monomialValuation sqWeight (a * d)) with hpa | hap
  · rw [min_eq_left hpa] at h
    exact (min_le_left _ _).trans (add_le_add_left h _)
  · rw [min_eq_right hap] at h
    exact (min_le_right _ _).trans (add_le_add_left h _)

@[simp] theorem fracVal_neg (q : K) : fracVal (-q) = fracVal q := by
  obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  rw [← neg_div, ← toFrac.map_neg, fracVal_div _ _ (nonZeroDivisors.ne_zero hd),
    fracVal_div _ _ (nonZeroDivisors.ne_zero hd), Base.monomialValuation_neg]

/-- The order bound also holds for subtraction. -/
theorem fracVal_sub_ge (q r : K) : min (fracVal q) (fracVal r) ≤ fracVal (q - r) := by
  simpa only [sub_eq_add_neg, fracVal_neg] using fracVal_add_ge q (-r)

/-- A unique lowest summand controls the order and initial form. -/
theorem frac_leading_add_of_lt {q r : K} (h : fracVal q < fracVal r) :
    fracVal (q + r) = fracVal q ∧ fracInitial (q + r) = fracInitial q := by
  obtain ⟨p, d, hdp, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  obtain ⟨a, s, hsa, rfl⟩ := IsFractionRing.div_surjective CompleteRing r
  have hd := nonZeroDivisors.ne_zero hdp
  have hs := nonZeroDivisors.ne_zero hsa
  obtain ⟨h₁, h₂⟩ := common_denom p d a s hd hs
  rw [h₁, h₂] at h ⊢
  rw [← add_div, ← map_add]
  simp only [fracVal_div _ _ (mul_ne_zero hd hs), fracInitial_div _ _ (mul_ne_zero hd hs)] at h ⊢
  have hv : Base.monomialValuation sqWeight (p * s) < Base.monomialValuation sqWeight (a * d) := by
    by_contra! hh
    exact (not_lt_of_ge (add_le_add_left hh _)) h
  have hps : p * s ≠ 0 := by
    intro hz
    rw [hz, Base.monomialValuation_zero] at hv
    exact not_top_lt hv
  rw [Base.monomialValuation_add_eq_left hv,
    Base.initialForm_add_eq_left hps (Base.strict_lowerBound_of_valuation_lt hps hv)]
  exact ⟨rfl, rfl⟩

end SkewCoframeRigidity.RowCap
