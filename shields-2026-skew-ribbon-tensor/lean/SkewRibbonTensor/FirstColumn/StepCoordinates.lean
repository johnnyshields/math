/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Repetition
import SkewRibbonTensor.Certificate

/-!
# Independent step coordinates (`eq:step-ratio`)

The two boundary series prescribe complementary sets of variables. Their quotient
recovers the generators, and the forbidden coefficient in the appropriate boundary
product gives the quotient recurrence. No prefix operators are involved.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor SkewRibbonCoarsenings Finset MvPolynomial

/-- Step-coordinate first boundary series `U_P = 1 - ∑ P_j v_j t^j`. -/
noncomputable def stepU (m : ℕ) (P : Finset ℕ) : Trunc m GridRing :=
  coordU m (fun j => -(MvPolynomial.X j)) P

/-- Step-coordinate second boundary series `V_P = 1 - ∑ (1 - P_j) v_j t^j`. -/
noncomputable def stepV (m : ℕ) (P : Finset ℕ) : Trunc m GridRing :=
  coordV m (fun j => -(MvPolynomial.X j)) P

/-- The grid series in step coordinates is `y = 1 - V_P / U_P`. -/
noncomputable def stepY (m : ℕ) (P : Finset ℕ) : Trunc m GridRing :=
  tOne - coordH m (fun j => -(MvPolynomial.X j)) P

/-- Substitution of independent step coordinates for the variables `y_j`. -/
noncomputable def stepEval (m : ℕ) (P : Finset ℕ) : GridRing →+* GridRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if hj : j < m then stepY m P ⟨j, hj⟩ else 0)

/-- The same substitution on the original sample variables `x_j = -y_j`. -/
noncomputable def stepSubst (m : ℕ) (P : Finset ℕ) : GridRing →+* GridRing :=
  coordEval m (fun j => -(MvPolynomial.X j)) P

theorem stepU_zero (m : ℕ) (P : Finset ℕ) (hm : 0 < m) :
    stepU m P ⟨0, hm⟩ = 1 := coordU_zero m _ P hm

theorem stepV_zero (m : ℕ) (P : Finset ℕ) (hm : 0 < m) :
    stepV m P ⟨0, hm⟩ = 1 := coordV_zero m _ P hm

theorem stepY_zero (m : ℕ) (P : Finset ℕ) (hm : 0 < m) :
    stepY m P ⟨0, hm⟩ = 0 := by
  simp [stepY, tOne, coordH_zero m _ P hm]

theorem tOne_sub_stepY_mul_stepU (m : ℕ) (P : Finset ℕ) :
    tMul (tOne - stepY m P) (stepU m P) = stepV m P := by
  rw [stepY, sub_sub_cancel]
  exact tMul_coordH_coordU m _ P

theorem stepSubst_sampleU (m : ℕ) (P : Finset ℕ) :
    (fun i => stepSubst m P (sampleU m P i)) = stepU m P :=
  funext (coordEval_sampleU m _ P)

theorem stepSubst_sampleV (m : ℕ) (P : Finset ℕ) :
    (fun i => stepSubst m P (sampleV m P i)) = stepV m P :=
  funext (coordEval_sampleV m _ P)

open Classical in
/-- The quotient recurrence with no ambient truncation. -/
noncomputable def stepRRec (P Q : Finset ℕ) (i : ℕ) : GridRing :=
  if i = 0 then 1
  else ∑ j ∈ (Finset.Ioc 0 i).attach,
    (if (j.1 ∈ P) ≠ (i ∈ Q) then MvPolynomial.X j.1 else 0) * stepRRec P Q (i - j.1)
termination_by i
decreasing_by
  have := Finset.mem_Ioc.mp j.2
  omega

theorem stepRRec_zero (P Q : Finset ℕ) : stepRRec P Q 0 = 1 := by
  rw [stepRRec, ite_eq_left rfl]

open Classical in
theorem stepRRec_pos (P Q : Finset ℕ) {i : ℕ} (hi : 0 < i) :
    stepRRec P Q i = ∑ j ∈ Finset.Ioc 0 i,
      (if (j ∈ P) ≠ (i ∈ Q) then MvPolynomial.X j else 0) * stepRRec P Q (i - j) := by
  rw [stepRRec, ite_eq_right hi.ne']
  exact Finset.sum_attach (Finset.Ioc 0 i)
    (fun j => (if (j ∈ P) ≠ (i ∈ Q) then MvPolynomial.X j else 0) * stepRRec P Q (i - j))

/-- Quotient series in independent step coordinates. -/
noncomputable def stepR (m : ℕ) (P Q : Finset ℕ) : Trunc m GridRing :=
  fun i => stepRRec P Q i.val

theorem stepR_zero (m : ℕ) (P Q : Finset ℕ) (hm : 0 < m) :
    stepR m P Q ⟨0, hm⟩ = 1 := stepRRec_zero P Q

open Classical in
theorem stepR_succ (m : ℕ) (P Q : Finset ℕ) {i : ℕ} (hi0 : 0 < i) (hi : i < m) :
    stepR m P Q ⟨i, hi⟩ = ∑ j ∈ Finset.Ioc 0 i,
      (if (j ∈ P) ≠ (i ∈ Q) then MvPolynomial.X j else 0) *
        stepR m P Q ⟨i - j, by omega⟩ := stepRRec_pos P Q hi0

private theorem map_tMul_apply {m : ℕ} (φ : GridRing →+* GridRing)
    (f g : Trunc m GridRing) (i : Fin m) :
    φ (tMul f g i) = tMul (fun j => φ (f j)) (fun j => φ (g j)) i := by
  simp only [tMul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private noncomputable def stepBoundary (m : ℕ) (P Q : Finset ℕ) (k : ℕ) : Trunc m GridRing :=
  if k ∈ Q then stepV m P else stepU m P

private theorem stepBoundary_zero (m : ℕ) (P Q : Finset ℕ) (k : ℕ) (hm : 0 < m) :
    stepBoundary m P Q k ⟨0, hm⟩ = 1 := by
  by_cases hk : k ∈ Q
  · rw [stepBoundary, ite_eq_left hk, stepV_zero]
  · rw [stepBoundary, ite_eq_right hk, stepU_zero]

open Classical in
private theorem stepBoundary_pos (m : ℕ) (P Q : Finset ℕ) (k : ℕ) (j : Fin m)
    (hj : 0 < j.val) :
    stepBoundary m P Q k j = -(if (j.val ∈ P) ≠ (k ∈ Q) then MvPolynomial.X j.val else 0) := by
  by_cases hk : k ∈ Q <;> by_cases hP : j.val ∈ P <;>
    simp [stepBoundary, stepU, stepV, coordU, coordV, hj.ne', hk, hP]

private theorem stepBoundary_forbidden {m : ℕ} (P Q : Finset ℕ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) :
    tMul (fun i => stepSubst m P (sampleR m P Q i)) (stepBoundary m P Q k) ⟨k, hkm⟩ = 0 := by
  by_cases hk : k ∈ Q
  · have hv : sampleV m Q ⟨k, hkm⟩ = 0 := by
      rw [sampleV_eq_vSeries]
      exact vSeries_of_mem _ hk0 hk
    have heq := congrArg (stepSubst m P) (congrFun (sampleR_mul_sampleV P Q) ⟨k, hkm⟩)
    rw [map_tMul_apply, stepSubst_sampleV, hv, map_zero] at heq
    simpa only [stepBoundary, ite_eq_left hk] using heq
  · have hu : sampleU m Q ⟨k, hkm⟩ = 0 := uSeries_of_notMem _ hk0 hk
    have heq := congrArg (stepSubst m P) (congrFun (sampleR_mul_sampleU P Q) ⟨k, hkm⟩)
    rw [map_tMul_apply, stepSubst_sampleU, hu, map_zero] at heq
    simpa only [stepBoundary, ite_eq_right hk] using heq

open Classical in
private theorem tMul_stepBoundary {m : ℕ} (P Q : Finset ℕ) (f : Trunc m GridRing)
    (k : Fin m) :
    tMul f (stepBoundary m P Q k.val) k = f k - ∑ j ∈ Finset.Ioc 0 k.val,
      (if (j ∈ P) ≠ (k.val ∈ Q) then MvPolynomial.X j else 0) *
        f ⟨k.val - j, lt_of_le_of_lt (Nat.sub_le ..) k.isLt⟩ := by
  let z : Fin m := ⟨0, Nat.zero_le k.val |>.trans_lt k.isLt⟩
  simp only [tMul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  simp only [z, Nat.zero_le, dite_true, Nat.sub_zero, stepBoundary_zero, mul_one]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  let s := Finset.univ.filter (fun j : Fin m => 0 < j.val ∧ j.val ≤ k.val)
  have hfilter : (∑ j ∈ Finset.univ.erase z, (if h : j.val ≤ k.val then
      f ⟨k.val - j.val, by omega⟩ * stepBoundary m P Q k.val j else 0)) =
      ∑ j ∈ s, f ⟨k.val - j.val, by omega⟩ * stepBoundary m P Q k.val j := by
    dsimp only [s]
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    simp only [z, lt_irrefl, false_and, ite_false, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h =>
      (Finset.mem_erase.mp hj).1 (Fin.ext h)
    by_cases hjk : j.val ≤ k.val <;> simp [hj0, hjk]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_Ioc.mp hj).2.trans_lt k.isLt⟩) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mp hj⟩
  · intro j₁ _ j₂ _ h
    exact congrArg Fin.val h
  · intro j hj
    exact ⟨j.val, Finset.mem_Ioc.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
  · intro j hj
    rw [stepBoundary_pos m P Q _ _ (Finset.mem_Ioc.mp hj).1, mul_neg, mul_comm]

/-- `eq:step-ratio`: the transformed sample quotient is the quotient recurrence. -/
theorem stepSubst_sampleR (m : ℕ) (P Q : Finset ℕ) :
    (fun i => stepSubst m P (sampleR m P Q i)) = stepR m P Q := by
  have h : ∀ k (hk : k < m), stepSubst m P (sampleR m P Q ⟨k, hk⟩) = stepRRec P Q k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [sampleR_zero P Q hk, map_one, stepRRec_zero]
      · have hforb := stepBoundary_forbidden P Q hk0 hk
        rw [tMul_stepBoundary P Q _ (⟨k, hk⟩ : Fin m), sub_eq_zero] at hforb
        rw [hforb, stepRRec_pos P Q hk0]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_Ioc.mp hj
        rw [ih (k - j) (by omega) (by omega)]
  exact funext fun i => h i.val i.isLt

private theorem map_coordH {m : ℕ} (φ : GridRing →+* GridRing)
    (v : ℕ → GridRing) (P : Finset ℕ) :
    (fun i => φ (coordH m v P i)) = coordH m (fun j => φ (v j)) P := by
  have hu : (fun i => φ (coordU m v P i)) = coordU m (fun j => φ (v j)) P := by
    funext i
    simp only [coordU]
    split_ifs <;> simp
  have hv : (fun i => φ (coordV m v P i)) = coordV m (fun j => φ (v j)) P := by
    funext i
    simp only [coordV]
    split_ifs <;> simp
  have hi : (fun i => φ (tInv (coordU m v P) 1 i)) =
      tInv (coordU m (fun j => φ (v j)) P) 1 := by
    refine tInv_unique _ _ 1 (fun hm => by rw [coordU_zero m _ P hm, mul_one]) ?_
    rw [← hu]
    funext i
    rw [← map_tMul_apply, tMul_tInv _ 1 (fun hm => by rw [coordU_zero m v P hm, mul_one])]
    simp only [tOne]
    split_ifs <;> simp
  funext i
  unfold coordH
  rw [map_tMul_apply, hv, hi]

/-- A sample coefficient vanishes exactly when its step-coordinate expression vanishes. -/
theorem stepR_eq_zero_iff {m : ℕ} (P Q : Finset ℕ) (i : Fin m) :
    stepR m P Q i = 0 ↔ sampleR m P Q i = 0 := by
  let φ : GridRing →+* GridRing := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => -(MvPolynomial.X j))
  have hX (j : ℕ) : φ (X j) = -X j := MvPolynomial.eval₂Hom_X' _ _ _
  have hφ : φ.comp φ = RingHom.id GridRing := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun j => ?_)
    · simp [φ]
    · rw [RingHom.comp_apply, RingHom.id_apply]
      rw [hX j, map_neg, hX j, neg_neg]
  have hstep : φ.comp (coordEval m MvPolynomial.X P) = stepSubst m P := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun j => ?_)
    · simp [φ, stepSubst, coordEval]
    · simp only [stepSubst, coordEval, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      split_ifs with hj
      · simpa only [hX] using congrFun (map_coordH φ MvPolynomial.X P) ⟨j, hj⟩
      · rw [map_zero]
  have hInv : Function.Involutive φ := fun p => RingHom.congr_fun hφ p
  rw [← congrFun (stepSubst_sampleR m P Q) i, ← hstep, RingHom.comp_apply]
  exact ⟨fun hz => (coordEval_sampleR_eq_zero_iff P Q i).mp
    (hInv.injective (hz.trans (map_zero φ).symm)), fun hz => by rw [hz, map_zero, map_zero]⟩

theorem stepR_ne_zero_of_sampleR_ne_zero {m : ℕ} (P Q : Finset ℕ) (i : Fin m)
    (h : sampleR m P Q i ≠ 0) : stepR m P Q i ≠ 0 :=
  fun hz => h ((stepR_eq_zero_iff P Q i).mp hz)

/-- Step monomials in row `k` have weight `k` and use positive indices. -/
theorem stepRRec_homogeneous (P Q : Finset ℕ) (k : ℕ) :
    IsWeightedHomog k (stepRRec P Q k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [stepRRec_zero]; exact isWeightedHomog_one
    · rw [stepRRec_pos P Q hk0]
      refine isWeightedHomog_sum _ _ fun j hj => ?_
      have hj' := Finset.mem_Ioc.mp hj
      split_ifs
      · have h := isWeightedHomog_mul (isWeightedHomog_X hj'.1) (ih (k - j) (by omega))
        simpa only [Nat.add_sub_of_le hj'.2] using h
      · rw [zero_mul]; exact isWeightedHomog_zero k

section Retained


/-- Retained exponents, at indices divisible by `h`. -/
def retPart (h : ℕ) (μ : ℕ →₀ ℕ) : ℕ →₀ ℕ := μ.filter fun j => h ∣ j

/-- Free exponents, at indices not divisible by `h`. -/
def freePart (h : ℕ) (μ : ℕ →₀ ℕ) : ℕ →₀ ℕ := μ.filter fun j => ¬ h ∣ j

/-- The sum of each variable index times its exponent. -/
def stepWeight (μ : ℕ →₀ ℕ) : ℕ := μ.sum fun j e => j * e

/-- Weight contributed by the retained indices. -/
def retainedWeight (h : ℕ) (μ : ℕ →₀ ℕ) : ℕ := stepWeight (retPart h μ)

lemma retPart_add_freePart (h : ℕ) (μ : ℕ →₀ ℕ) : retPart h μ + freePart h μ = μ :=
  Finsupp.filter_add_filter_not μ _

lemma retPart_add (h : ℕ) (μ ν : ℕ →₀ ℕ) :
    retPart h (μ + ν) = retPart h μ + retPart h ν := Finsupp.filter_add

lemma freePart_add (h : ℕ) (μ ν : ℕ →₀ ℕ) :
    freePart h (μ + ν) = freePart h μ + freePart h ν := Finsupp.filter_add

lemma retPart_single (h j k : ℕ) :
    retPart h (Finsupp.single j k) = if h ∣ j then Finsupp.single j k else 0 := by
  by_cases hj : h ∣ j
  · rw [ite_eq_left hj]; exact Finsupp.filter_single_of_pos _ hj
  · rw [ite_eq_right hj]; exact Finsupp.filter_single_of_neg _ hj

lemma freePart_single (h j k : ℕ) :
    freePart h (Finsupp.single j k) = if h ∣ j then 0 else Finsupp.single j k := by
  by_cases hj : h ∣ j
  · rw [ite_eq_left hj]; exact Finsupp.filter_single_of_neg _ (not_not_intro hj)
  · rw [ite_eq_right hj]; exact Finsupp.filter_single_of_pos _ hj

@[simp] private theorem retPart_zero (h : ℕ) : retPart h 0 = 0 := Finsupp.filter_zero _
@[simp] private theorem freePart_zero (h : ℕ) : freePart h 0 = 0 := Finsupp.filter_zero _

private theorem retPart_idem (h : ℕ) (μ : ℕ →₀ ℕ) : retPart h (retPart h μ) = retPart h μ := by
  ext j
  by_cases hj : h ∣ j <;> simp [retPart, hj]

private theorem freePart_idem (h : ℕ) (μ : ℕ →₀ ℕ) : freePart h (freePart h μ) = freePart h μ := by
  ext j
  by_cases hj : h ∣ j <;> simp [freePart, hj]

private theorem retPart_eq_self_of_freePart_eq_zero {h : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : freePart h μ = 0) : retPart h μ = μ := by
  simpa only [hμ, add_zero] using retPart_add_freePart h μ

private theorem retPart_eq_zero_of_freePart_eq_self {h : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : freePart h μ = μ) : retPart h μ = 0 := by
  apply add_right_cancel (b := μ)
  simpa only [hμ, zero_add] using retPart_add_freePart h μ

private theorem freePart_eq_zero_of_retPart_eq_self {h : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : retPart h μ = μ) : freePart h μ = 0 := by
  apply add_left_cancel (a := μ)
  simpa only [hμ, add_zero] using retPart_add_freePart h μ

theorem stepWeight_add (μ ν : ℕ →₀ ℕ) :
    stepWeight (μ + ν) = stepWeight μ + stepWeight ν := by
  unfold stepWeight
  exact Finsupp.sum_add_index (fun j _ => mul_zero j) (fun j _ a b => mul_add j a b)

@[simp] private theorem stepWeight_zero : stepWeight 0 = 0 := Finsupp.sum_zero_index

@[simp] private theorem stepWeight_single (j : ℕ) : stepWeight (Finsupp.single j 1) = j := by
  unfold stepWeight
  rw [Finsupp.sum_single_index (mul_zero j), mul_one]

lemma retainedWeight_add (h : ℕ) (μ ν : ℕ →₀ ℕ) :
    retainedWeight h (μ + ν) = retainedWeight h μ + retainedWeight h ν := by
  rw [retainedWeight, retPart_add, stepWeight_add]; rfl

private theorem retainedWeight_le (h : ℕ) (μ : ℕ →₀ ℕ) : retainedWeight h μ ≤ stepWeight μ := by
  conv_rhs => rw [← retPart_add_freePart h μ, stepWeight_add]
  exact Nat.le_add_right _ _

theorem stepWeight_pos {μ : ℕ →₀ ℕ} (hμ : μ ≠ 0)
    (hpos : ∀ j ∈ μ.support, 0 < j) : 0 < stepWeight μ := by
  obtain ⟨j, hj⟩ : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hμ
  have hterm : 0 < j * μ j := Nat.mul_pos (hpos j hj)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  unfold stepWeight Finsupp.sum
  exact hterm.trans_le (Finset.single_le_sum (f := fun a => a * μ a) (fun _ _ => Nat.zero_le _) hj)

theorem dvd_stepWeight_of_retPart_eq_self {h : ℕ} {μ : ℕ →₀ ℕ}
    (hret : retPart h μ = μ) : h ∣ stepWeight μ := by
  unfold stepWeight Finsupp.sum
  refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left ?_ _
  have hj' : j ∈ (retPart h μ).support := hret.symm ▸ hj
  exact (Finset.mem_filter.mp hj').2

/-- Polynomial ring in the retained variables, with free-variable polynomials as coefficients. -/
noncomputable def splitSteps (h : ℕ) : GridRing →+* MvPolynomial ℕ GridRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun j => if h ∣ j then MvPolynomial.X j else MvPolynomial.C (MvPolynomial.X j))

private theorem splitSteps_X (h j : ℕ) : splitSteps h (X j) =
    if h ∣ j then X j else C (X j) := MvPolynomial.eval₂Hom_X' _ _ _

private theorem splitSteps_monomial (h : ℕ) (μ : ℕ →₀ ℕ) (a : ℚ) :
    splitSteps h (monomial μ a) = monomial (retPart h μ) (monomial (freePart h μ) a) := by
  refine Finsupp.induction μ ?_ ?_
  · simp [splitSteps]
  · intro j k ν _ _ ih
    rw [add_comm (Finsupp.single j k), MvPolynomial.monomial_add_single, map_mul, ih, map_pow,
      splitSteps_X, retPart_add, freePart_add, retPart_single, freePart_single]
    by_cases hj : h ∣ j
    · simp only [ite_eq_left hj, add_zero, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    · simp only [ite_eq_right hj, add_zero]
      rw [← map_pow, mul_comm, C_mul_monomial,
        mul_comm ((X j : GridRing) ^ k), ← MvPolynomial.monomial_add_single]

/-- Extract the coefficient polynomial of a retained monomial `λ`. -/
noncomputable def extractRetained (h : ℕ) (lam : ℕ →₀ ℕ) (p : GridRing) : GridRing :=
  (splitSteps h p).coeff lam

theorem coeff_extractRetained (h : ℕ) (lam₀ ν : ℕ →₀ ℕ) (p : GridRing) :
    (extractRetained h lam₀ p).coeff ν =
      if retPart h lam₀ = lam₀ ∧ freePart h ν = ν then p.coeff (lam₀ + ν) else 0 := by
  unfold extractRetained
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp_rw [splitSteps_monomial, MvPolynomial.coeff_monomial,
    apply_ite (fun p : GridRing => p.coeff ν), AddMonoidAlgebra.coeff_zero]
  by_cases hparts : retPart h lam₀ = lam₀ ∧ freePart h ν = ν
  · have hret : retPart h (lam₀ + ν) = lam₀ := by
      rw [retPart_add, hparts.1, retPart_eq_zero_of_freePart_eq_self hparts.2, add_zero]
    have hfree : freePart h (lam₀ + ν) = ν := by
      rw [freePart_add, hparts.2, freePart_eq_zero_of_retPart_eq_self hparts.1, zero_add]
    simp only [ite_eq_left hparts]
    rw [Finset.sum_eq_single (lam₀ + ν)]
    · simp [hret, hfree]
    · intro μ _ hμ
      by_cases h₁ : retPart h μ = lam₀ <;> by_cases h₂ : freePart h μ = ν
      · exact (hμ (by rw [← h₁, ← h₂, retPart_add_freePart])).elim
      · simp [h₁, h₂]
      · simp [h₁]
      · simp [h₁]
    · intro hn
      have hz : p.coeff (lam₀ + ν) = 0 := not_ne_iff.mp (MvPolynomial.mem_support_iff.not.mp hn)
      simp [hret, hfree, hz]
  · rw [ite_eq_right hparts]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases h₁ : retPart h μ = lam₀ <;> by_cases h₂ : freePart h μ = ν
    · exact (hparts ⟨h₁ ▸ retPart_idem h μ, h₂ ▸ freePart_idem h μ⟩).elim
    · simp [h₁, h₂]
    · simp [h₁]
    · simp [h₁]

/-- Set all free variables to zero. -/
noncomputable def zeroFreeHom (h : ℕ) : GridRing →+* GridRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if h ∣ j then MvPolynomial.X j else 0)

/-- Set all retained variables to zero. -/
noncomputable def zeroRetainedHom (h : ℕ) : GridRing →+* GridRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if h ∣ j then 0 else MvPolynomial.X j)

theorem coeff_zeroFreeHom (h : ℕ) (μ : ℕ →₀ ℕ) (p : GridRing) :
    (zeroFreeHom h p).coeff μ = if retPart h μ = μ then p.coeff μ else 0 := by
  have hhom :
      zeroFreeHom h = (MvPolynomial.map MvPolynomial.constantCoeff).comp (splitSteps h) := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun j => ?_)
    · simp [zeroFreeHom, splitSteps]
    · simp only [RingHom.comp_apply, zeroFreeHom, MvPolynomial.eval₂Hom_X', splitSteps_X]
      split_ifs <;> simp
  rw [hhom, RingHom.comp_apply, MvPolynomial.coeff_map, MvPolynomial.constantCoeff_eq]
  exact (coeff_extractRetained h μ 0 p).trans (by simp)

theorem extractRetained_zero (h : ℕ) (p : GridRing) :
    extractRetained h 0 p = zeroRetainedHom h p := by
  have hhom : zeroRetainedHom h = MvPolynomial.constantCoeff.comp (splitSteps h) := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun j => ?_)
    · simp [zeroRetainedHom, splitSteps]
    · simp only [RingHom.comp_apply, zeroRetainedHom, MvPolynomial.eval₂Hom_X', splitSteps_X]
      split_ifs <;> simp
  rw [hhom]
  rfl

/-- Quotient with the free variables set to zero. -/
noncomputable def stepR0 (m h : ℕ) (P Q : Finset ℕ) : Trunc m GridRing :=
  fun i => zeroFreeHom h (stepR m P Q i)

/-- A pure retained row can introduce a free variable by changing a sample bit off the grid. -/
def ShorteningWitness (m h : ℕ) (P Q : Finset ℕ) (l : ℕ) : Prop :=
  0 < l ∧ zeroFreeHom h (stepRRec P Q l) ≠ 0 ∧
    ∃ j, 0 < j ∧ l + j < m ∧ ¬ h ∣ j ∧ ((j ∈ P) ≠ (l + j ∈ P))

private theorem support_X_mul {p : GridRing} {j : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ (X j * p).support) :
    ∃ ν ∈ p.support, μ = Finsupp.single j 1 + ν := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul'] at hμ
  split_ifs at hμ with hj
  · refine ⟨μ - Finsupp.single j 1, MvPolynomial.mem_support_iff.mpr hμ, ?_⟩
    have hjle : Finsupp.single j 1 ≤ μ := Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    rw [add_comm, tsub_add_cancel_of_le hjle]
  · exact (hμ rfl).elim

/-- Every monomial involving a free variable has retained weight at least the first witness. -/
theorem le_retainedWeight_of_free {m h l : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ k < m, ¬ h ∣ k → (k ∈ Q ↔ k ∈ P))
    (hmin : ∀ k < l, ¬ ShorteningWitness m h P Q k) :
    ∀ k < m, ∀ μ ∈ (stepRRec P Q k).support, freePart h μ ≠ 0 →
      l ≤ retainedWeight h μ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkm μ hμ hfree
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [stepRRec_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hμ
      split_ifs at hμ with hzero
      · exact (hfree (by simp [← hzero])).elim
      · exact (hμ rfl).elim
    rw [stepRRec_pos P Q hk, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
    obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    obtain ⟨hj0, hjk⟩ := Finset.mem_Ioc.mp hj
    split_ifs at hterm with hbit
    · obtain ⟨ν, hν, rfl⟩ := support_X_mul (MvPolynomial.mem_support_iff.mpr hterm)
      rw [retainedWeight_add]
      by_cases hνfree : freePart h ν = 0
      · have hjfree : ¬ h ∣ j := by
          intro hjdvd
          exact hfree (by rw [freePart_add, freePart_single, ite_eq_left hjdvd, hνfree, add_zero])
        have hνret := retPart_eq_self_of_freePart_eq_zero hνfree
        have hw : stepWeight ν = k - j := (stepRRec_homogeneous P Q (k - j) ν hν).1
        have hdvd : h ∣ k - j := hw ▸ dvd_stepWeight_of_retPart_eq_self hνret
        have hkfree : ¬ h ∣ k := by
          intro hkdvd
          apply hjfree
          have := Nat.dvd_sub hkdvd hdvd
          rwa [Nat.sub_sub_self hjk] at this
        have hdiffer : (j ∈ P) ≠ (k ∈ P) := by
          intro heq
          exact hbit (heq.trans (propext (hagree k hkm hkfree)).symm)
        have hkj : 0 < k - j := by
          by_contra hn
          apply hdiffer
          rw [show j = k by omega]
        have hz : zeroFreeHom h (stepRRec P Q (k - j)) ≠ 0 := by
          intro hzero
          have hz' := congrArg (fun p : GridRing => p.coeff ν) hzero
          rw [coeff_zeroFreeHom, ite_eq_left hνret, AddMonoidAlgebra.coeff_zero] at hz'
          exact (MvPolynomial.mem_support_iff.mp hν) hz'
        have hgood : ShorteningWitness m h P Q (k - j) := by
          refine ⟨hkj, hz, j, hj0, by omega, hjfree, ?_⟩
          rwa [Nat.sub_add_cancel hjk]
        have hle : l ≤ k - j := Nat.le_of_not_gt fun hn => hmin _ hn hgood
        have hνw : retainedWeight h ν = k - j := by rw [retainedWeight, hνret, hw]
        omega
      · have hle := ih (k - j) (by omega) (by omega) ν hν hνfree
        omega
    · simp at hterm

/-- If no retained row can introduce a free variable, supported rows lie on the retained grid. -/
theorem dvd_of_stepR_ne_zero_of_no_shortening {m h : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ k < m, ¬ h ∣ k → (k ∈ Q ↔ k ∈ P))
    (hno : ∀ k < m, ¬ ShorteningWitness m h P Q k) {k : ℕ} (hk : k < m)
    (hR : stepRRec P Q k ≠ 0) : h ∣ k := by
  obtain ⟨μ, hμ⟩ : (stepRRec P Q k).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun hem => hR (MvPolynomial.support_eq_empty.mp hem))
  have hw : stepWeight μ = k := (stepRRec_homogeneous P Q k μ hμ).1
  have hμfree : freePart h μ = 0 := by
    by_contra hn
    have hle := le_retainedWeight_of_free hagree hno k hk μ hμ hn
    have hu := retainedWeight_le h μ
    omega
  rw [← hw]
  exact dvd_stepWeight_of_retPart_eq_self (retPart_eq_self_of_freePart_eq_zero hμfree)

private theorem extractRetained_sum {ι : Type*} (h : ℕ) (lam₀ : ℕ →₀ ℕ)
    (s : Finset ι) (f : ι → GridRing) :
    extractRetained h lam₀ (∑ j ∈ s, f j) = ∑ j ∈ s, extractRetained h lam₀ (f j) := by
  simp only [extractRetained, map_sum, MvPolynomial.coeff_sum]

@[simp] private theorem extractRetained_zero_poly (h : ℕ) (lam₀ : ℕ →₀ ℕ) :
    extractRetained h lam₀ 0 = 0 := by simp [extractRetained]

private theorem extractRetained_free_mul {h j : ℕ} (hj : ¬ h ∣ j)
    (lam₀ : ℕ →₀ ℕ) (p : GridRing) :
    extractRetained h lam₀ (X j * p) = X j * extractRetained h lam₀ p := by
  rw [extractRetained, map_mul, splitSteps_X, ite_eq_right hj, MvPolynomial.coeff_C_mul]
  rfl

private theorem extractRetained_stepR_base {h l : ℕ} {P Q : Finset ℕ} {lam₀ : ℕ →₀ ℕ}
    (hlam : retPart h lam₀ = lam₀) (hw : stepWeight lam₀ = l) :
    extractRetained h lam₀ (stepRRec P Q l) =
      C ((stepRRec P Q l).coeff lam₀) := by
  apply MvPolynomial.ext
  intro ν
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [coeff_extractRetained, hlam]
  · rw [MvPolynomial.coeff_C_of_ne_zero hν, coeff_extractRetained]
    split_ifs with hνfree
    · by_contra hz
      have hsup := MvPolynomial.mem_support_iff.mpr hz
      obtain ⟨hwμ, hpos⟩ := stepRRec_homogeneous P Q l (lam₀ + ν) hsup
      have hνpos : ∀ j ∈ ν.support, 0 < j := by
        intro j hj
        apply hpos
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        omega
      have := stepWeight_pos hν hνpos
      change stepWeight (lam₀ + ν) = l at hwμ
      rw [stepWeight_add, hw] at hwμ
      omega
    · rfl

private theorem extractRetained_step_append_zero {m h l i j : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ k < m, ¬ h ∣ k → (k ∈ Q ↔ k ∈ P))
    (hmin : ∀ k < l, ¬ ShorteningWitness m h P Q k)
    (hi : 0 < i) (him : l + i < m) (hjl : j ≤ l + i) (hj0 : 0 < j)
    {lam₀ : ℕ →₀ ℕ} (hlam : retPart h lam₀ = lam₀) (hw : stepWeight lam₀ = l)
    (hjbad : h ∣ j ∨ i < j) :
    extractRetained h lam₀ (X j * stepRRec P Q (l + i - j)) = 0 := by
  apply MvPolynomial.ext
  intro ν
  rw [AddMonoidAlgebra.coeff_zero, coeff_extractRetained]
  split_ifs with hparts
  · by_contra hz
    obtain ⟨μ, hμ, heq⟩ := support_X_mul (MvPolynomial.mem_support_iff.mpr hz)
    have hνr := retPart_eq_zero_of_freePart_eq_self hparts.2
    have hlw : retainedWeight h (lam₀ + ν) = l := by
      rw [retainedWeight, retPart_add, hlam, hνr, add_zero, hw]
    have hμw : stepWeight μ = l + i - j := (stepRRec_homogeneous P Q _ μ hμ).1
    rw [heq, retainedWeight_add] at hlw
    have hle := retainedWeight_le h μ
    by_cases hjd : h ∣ j
    · have hjw : retainedWeight h (Finsupp.single j 1) = j := by
        rw [retainedWeight, retPart_single, ite_eq_left hjd, stepWeight_single]
      have hμfree : freePart h μ ≠ 0 := by
        intro hfree
        have hre := retPart_eq_self_of_freePart_eq_zero hfree
        have hw' : retainedWeight h μ = l + i - j := by
          rw [retainedWeight, hre, hμw]
        omega
      have hlow := le_retainedWeight_of_free hagree hmin (l + i - j) (by omega) μ hμ hμfree
      omega
    · have hjw : retainedWeight h (Finsupp.single j 1) = 0 := by
        rw [retainedWeight, retPart_single, ite_eq_right hjd, stepWeight_zero]
      rcases hjbad with hd | hd
      · exact hjd hd
      · omega
  · rfl

open Classical in
/-- The retained-coefficient recursion uses only free final steps of length at most `i`. -/
theorem extractRetained_stepRRec_pos {m h l i : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ k < m, ¬ h ∣ k → (k ∈ Q ↔ k ∈ P))
    (hmin : ∀ k < l, ¬ ShorteningWitness m h P Q k)
    (hi : 0 < i) (him : l + i < m)
    {lam₀ : ℕ →₀ ℕ} (hlam : retPart h lam₀ = lam₀) (hw : stepWeight lam₀ = l) :
    extractRetained h lam₀ (stepRRec P Q (l + i)) =
      ∑ j ∈ (Finset.Ioc 0 i).filter (fun j => ¬ h ∣ j),
        (if (j ∈ P) ≠ (l + i ∈ Q) then X j else 0) *
          extractRetained h lam₀ (stepRRec P Q (l + (i - j))) := by
  rw [stepRRec_pos P Q (show 0 < l + i by omega), extractRetained_sum]
  have hsub : (Finset.Ioc 0 i).filter (fun j => ¬ h ∣ j) ⊆ Finset.Ioc 0 (l + i) := by
    intro j hj
    have hj' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Ioc.mpr ⟨hj'.1, by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hjmem, hjfree⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_Ioc.mp hjmem
    by_cases hb : (j ∈ P) ≠ (l + i ∈ Q)
    · rw [ite_eq_left hb, extractRetained_free_mul hjfree, show l + i - j = l + (i - j) by omega]
    · rw [ite_eq_right hb, zero_mul, zero_mul, extractRetained_zero_poly]
  · intro j hj hjnot
    have hj' := Finset.mem_Ioc.mp hj
    have hjbad : h ∣ j ∨ i < j := by
      by_cases hd : h ∣ j
      · exact Or.inl hd
      · right
        by_contra hn
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj'.1, by omega⟩, hd⟩)
    by_cases hb : (j ∈ P) ≠ (l + i ∈ Q)
    · rw [ite_eq_left hb]
      exact extractRetained_step_append_zero hagree hmin hi him hj'.2 hj'.1 hlam hw hjbad
    · rw [ite_eq_right hb, zero_mul, extractRetained_zero_poly]

/-- The shortened target sample uses the translated target bits. -/
def shortQ (m l : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (m - l)).filter fun j => l + j ∈ Q

/-- The shortened source keeps its free bits and uses the target bits on the retained grid. -/
def shortP (m h l : ℕ) (P Q : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (m - l)).filter fun j => if h ∣ j then l + j ∈ Q else j ∈ P

open Classical in
private theorem zeroRetainedHom_stepRRec_pos (h : ℕ) (P Q : Finset ℕ) {i : ℕ} (hi : 0 < i) :
    zeroRetainedHom h (stepRRec P Q i) =
      ∑ j ∈ (Finset.Ioc 0 i).filter (fun j => ¬ h ∣ j),
        (if (j ∈ P) ≠ (i ∈ Q) then X j else 0) *
          zeroRetainedHom h (stepRRec P Q (i - j)) := by
  rw [stepRRec_pos P Q hi, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : h ∣ j <;> by_cases hb : (j ∈ P) ≠ (i ∈ Q) <;>
    simp [zeroRetainedHom, hj, hb]

/-- Extracting the first retained weight produces the restricted shortened quotient, times
the retained coefficient. In particular, the translated target bit still governs a retained row. -/
theorem extractRetained_stepRRec_eq_short {m h l : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ k < m, ¬ h ∣ k → (k ∈ Q ↔ k ∈ P))
    (hmin : ∀ k < l, ¬ ShorteningWitness m h P Q k)
    {lam₀ : ℕ →₀ ℕ} (hlam : retPart h lam₀ = lam₀) (hw : stepWeight lam₀ = l) :
    ∀ i < m - l, extractRetained h lam₀ (stepRRec P Q (l + i)) =
      C ((stepRRec P Q l).coeff lam₀) *
        zeroRetainedHom h (stepRRec (shortP m h l P Q) (shortQ m l Q) i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro him
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [add_zero, stepRRec_zero, map_one, mul_one]
      exact extractRetained_stepR_base hlam hw
    · rw [extractRetained_stepRRec_pos hagree hmin hi (by omega) hlam hw,
        zeroRetainedHom_stepRRec_pos h _ _ hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hjmem, hjfree⟩ := Finset.mem_filter.mp hj
      have hj' := Finset.mem_Ioc.mp hjmem
      have hp' : (j ∈ shortP m h l P Q) = (j ∈ P) := by
        simp [shortP, hjfree, hj'.1, hj'.2.trans_lt him]
      have hq' : (i ∈ shortQ m l Q) = (l + i ∈ Q) := by simp [shortQ, hi, him]
      rw [ih (i - j) (by omega) (by omega)]
      simp only [hp', hq']
      ring

/-- A nonzero retained row supplies a retained monomial of exactly its row weight. -/
theorem exists_retained_monomial_of_witness {m h l : ℕ} {P Q : Finset ℕ}
    (hl : ShorteningWitness m h P Q l) :
    ∃ lam₀, retPart h lam₀ = lam₀ ∧ stepWeight lam₀ = l ∧
      (∀ j ∈ lam₀.support, 0 < j) ∧ (stepRRec P Q l).coeff lam₀ ≠ 0 := by
  obtain ⟨lam₀, hlam_mem⟩ : (zeroFreeHom h (stepRRec P Q l)).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun he => hl.2.1 (MvPolynomial.support_eq_empty.mp he))
  rw [MvPolynomial.mem_support_iff, coeff_zeroFreeHom] at hlam_mem
  split_ifs at hlam_mem with hret
  · obtain ⟨hw, hpos⟩ := stepRRec_homogeneous P Q l lam₀ (MvPolynomial.mem_support_iff.mpr hlam_mem)
    exact ⟨lam₀, hret, hw, hpos, hlam_mem⟩
  · exact (hlam_mem rfl).elim

/-- Below the first witness weight the extracted quotient coefficient is a scalar supported
only in the row of the retained monomial's weight. -/
theorem extractRetained_stepRRec_low {m h l k : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a) (hk : k < m)
    {μ : ℕ →₀ ℕ} (hw : stepWeight μ < l) :
    extractRetained h μ (stepRRec P Q k) =
      if retPart h μ = μ ∧ stepWeight μ = k then C ((stepRRec P Q k).coeff μ) else 0 := by
  by_cases hgood : retPart h μ = μ ∧ stepWeight μ = k
  · rw [ite_eq_left hgood]
    exact extractRetained_stepR_base hgood.1 hgood.2
  · rw [ite_eq_right hgood]
    apply MvPolynomial.ext
    intro ν
    rw [AddMonoidAlgebra.coeff_zero, coeff_extractRetained]
    split_ifs with hparts
    · by_contra hn
      have hsup := MvPolynomial.mem_support_iff.mpr hn
      by_cases hν : ν = 0
      · subst ν
        rw [add_zero] at hsup
        exact hgood ⟨hparts.1, (stepRRec_homogeneous P Q k μ hsup).1⟩
      · have hfree : freePart h (μ + ν) ≠ 0 := by
          rwa [freePart_add, freePart_eq_zero_of_retPart_eq_self hparts.1, zero_add, hparts.2]
        have hlow := le_retainedWeight_of_free hagree hmin k hk (μ + ν) hsup hfree
        rw [retainedWeight, retPart_add, hparts.1,
          retPart_eq_zero_of_freePart_eq_self hparts.2, add_zero] at hlow
        omega
    · rfl

/-- The extracted coefficient vanishes before its retained weight is reached. -/
theorem extractRetained_stepRRec_before {h k : ℕ} {P Q : Finset ℕ} {μ : ℕ →₀ ℕ}
    (hk : k < stepWeight μ) :
    extractRetained h μ (stepRRec P Q k) = 0 := by
  apply MvPolynomial.ext
  intro ν
  rw [AddMonoidAlgebra.coeff_zero, coeff_extractRetained]
  split_ifs
  · by_contra hn
    obtain ⟨hw, _⟩ := stepRRec_homogeneous P Q k (μ + ν) (MvPolynomial.mem_support_iff.mpr hn)
    change stepWeight (μ + ν) = k at hw
    rw [stepWeight_add] at hw
    omega
  · rfl

/-- The shortened masks agree at every retained index. -/
theorem short_sample_agree_on_grid {m h l : ℕ} (P Q : Finset ℕ) {i : ℕ} (hi : h ∣ i) :
    i ∈ shortP m h l P Q ↔ i ∈ shortQ m l Q := by
  simp [shortP, shortQ, hi]

/-- A witness supplies a genuine free switch in the shortened sample. -/
theorem short_sample_has_switch {m h l : ℕ} {P Q : Finset ℕ}
    (hl : ShorteningWitness m h P Q l) (hdl : h ∣ l)
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P)) :
    ∃ i, 0 < i ∧ i < m - l ∧ ¬ h ∣ i ∧
      ¬ (i ∈ shortP m h l P Q ↔ i ∈ shortQ m l Q) := by
  obtain ⟨j, hj0, hjm, hjfree, hjdiff⟩ := hl.2.2
  have hj' : j < m - l := by omega
  have hljfree : ¬ h ∣ l + j := fun hh => hjfree ((Nat.dvd_add_right hdl).mp hh)
  refine ⟨j, hj0, hj', hjfree, fun heq => hjdiff (propext ?_)⟩
  have heq' : (j ∈ P ↔ l + j ∈ Q) := by
    simpa [shortP, shortQ, hj0, hj', hjfree] using heq
  exact heq'.trans (hagree _ hjm hljfree)

/-- Translation preserves the off-grid reflection because the removed length is retained. -/
theorem short_sample_reflection {m h l i : ℕ} {P Q : Finset ℕ}
    (hi0 : 0 < i) (hi : i < m - l) (hifree : ¬ h ∣ i)
    (hdm : h ∣ m) (hdl : h ∣ l)
    (hreflect : ∀ j, 0 < j → j < m → ¬ h ∣ j → (j ∈ Q ↔ m - j ∈ P)) :
    i ∈ shortQ m l Q ↔ m - l - i ∈ shortP m h l P Q := by
  have hlfree : ¬ h ∣ l + i := fun hh => hifree ((Nat.dvd_add_right hdl).mp hh)
  have hrefree : ¬ h ∣ m - l - i := by
    intro hh
    have := Nat.dvd_sub (Nat.dvd_sub hdm hdl) hh
    rw [Nat.sub_sub_self (by omega : i ≤ m - l)] at this
    exact hifree this
  have heq := hreflect (l + i) (by omega) (by omega) hlfree
  rw [show m - (l + i) = m - l - i by omega] at heq
  simpa [shortQ, shortP, hi0, hi, hrefree, show 0 < m - l - i by omega,
    show m - l - i < m - l by omega] using heq

section OperatorExtraction

/-- Matrices over the polynomial ring in the retained step variables, with free coefficients. -/
abbrev StepMatrix (m : ℕ) := Matrix (Fin m) (Fin m) (MvPolynomial ℕ GridRing)

/-- Extract a retained monomial's coefficient in every matrix entry. -/
def matrixCoeff {m : ℕ} (μ : ℕ →₀ ℕ) (M : StepMatrix m) :
    Matrix (Fin m) (Fin m) GridRing := fun i j => (M i j).coeff μ

private theorem matrixCoeff_mul {m : ℕ} (μ : ℕ →₀ ℕ) (M N : StepMatrix m) :
    matrixCoeff μ (M * N) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
      matrixCoeff x.1 M * matrixCoeff x.2 N := by
  funext i j
  simp only [matrixCoeff, Matrix.mul_apply, Matrix.sum_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_mul]
  exact Finset.sum_comm

private theorem matrixCoeff_comm {m : ℕ} (μ : ℕ →₀ ℕ) (M N : StepMatrix m) :
    matrixCoeff μ (comm M N) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
      comm (matrixCoeff x.1 M) (matrixCoeff x.2 N) := by
  have hsub : matrixCoeff μ (M * N - N * M) =
      matrixCoeff μ (M * N) - matrixCoeff μ (N * M) := by
    funext i j
    simp only [matrixCoeff, Matrix.sub_apply, MvPolynomial.coeff_sub]
  rw [comm, hsub, matrixCoeff_mul, matrixCoeff_mul, Finsupp.sum_antidiagonal_swap μ
    (fun x y => matrixCoeff x N * matrixCoeff y M), ← Finset.sum_sub_distrib]
  rfl

private theorem antidiagonal_le {μ : ℕ →₀ ℕ} {x : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal μ) : x.1 ≤ μ ∧ x.2 ≤ μ := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  exact ⟨le_self_add, le_add_self⟩

private theorem matrixCoeff_mul_of_right_low {m : ℕ} (lam₀ : ℕ →₀ ℕ) (L K : StepMatrix m)
    (hK : ∀ μ < lam₀, matrixCoeff μ K = 0) :
    matrixCoeff lam₀ (L * K) = matrixCoeff 0 L * matrixCoeff lam₀ K := by
  rw [matrixCoeff_mul]
  refine Finset.sum_eq_single_of_mem (0, lam₀)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) ?_
  intro x hx hne
  have hlt : x.2 < lam₀ := lt_of_le_of_ne (antidiagonal_le hx).2 fun heq => by
    apply hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [heq] at hs
    exact Prod.ext (add_right_cancel (by rwa [zero_add])) heq
  rw [hK _ hlt, Matrix.mul_zero]

private theorem matrixCoeff_mul_of_left_low {m : ℕ} (lam₀ : ℕ →₀ ℕ) (K U : StepMatrix m)
    (hK : ∀ μ < lam₀, matrixCoeff μ K = 0) :
    matrixCoeff lam₀ (K * U) = matrixCoeff lam₀ K * matrixCoeff 0 U := by
  rw [matrixCoeff_mul]
  refine Finset.sum_eq_single_of_mem (lam₀, 0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)) ?_
  intro x hx hne
  have hlt : x.1 < lam₀ := lt_of_le_of_ne (antidiagonal_le hx).1 fun heq => by
    apply hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [heq] at hs
    exact Prod.ext heq (add_left_cancel (by rwa [add_zero]))
  rw [hK _ hlt, Matrix.zero_mul]

/-- In a retained coefficient of a conjugated commutator, all of the retained monomial
comes from the quotient if every strictly smaller quotient coefficient commutes with the
operator coefficients. Thus the two outside factors and the operator are specialized at zero. -/
theorem retained_coeff_prefix_comm {m : ℕ} (lam₀ : ℕ →₀ ℕ)
    (L M R U : StepMatrix m)
    (hcomm : ∀ α β, β < lam₀ → comm (matrixCoeff α M) (matrixCoeff β R) = 0) :
    matrixCoeff lam₀ (L * comm M R * U) =
      matrixCoeff 0 L * comm (matrixCoeff 0 M) (matrixCoeff lam₀ R) * matrixCoeff 0 U := by
  have hlow (μ : ℕ →₀ ℕ) (hμ : μ < lam₀) : matrixCoeff μ (comm M R) = 0 := by
    rw [matrixCoeff_comm]
    exact Finset.sum_eq_zero fun x hx => hcomm _ _ ((antidiagonal_le hx).2.trans_lt hμ)
  have hlow' (μ : ℕ →₀ ℕ) (hμ : μ < lam₀) : matrixCoeff μ (L * comm M R) = 0 := by
    rw [matrixCoeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hlow _ ((antidiagonal_le hx).2.trans_lt hμ), Matrix.mul_zero]
  rw [matrixCoeff_mul_of_left_low _ _ _ hlow', matrixCoeff_mul_of_right_low _ _ _ hlow,
    matrixCoeff_comm]
  congr 2
  refine Finset.sum_eq_single_of_mem (0, lam₀)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) ?_
  intro x hx hne
  have hlt : x.2 < lam₀ := lt_of_le_of_ne (antidiagonal_le hx).2 fun heq => by
    apply hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [heq] at hs
    exact Prod.ext (add_right_cancel (by rwa [zero_add])) heq
  exact hcomm _ _ hlt

end OperatorExtraction

end Retained

section LeadingCoefficients

/-- A polynomial has no monomial below the specified ordinary degree. -/
def DegreeAtLeast (d : ℕ) (p : GridRing) : Prop :=
  ∀ μ : ℕ →₀ ℕ, μ.degree < d → p.coeff μ = 0

private theorem DegreeAtLeast.mono {a b : ℕ} {p : GridRing} (hab : a ≤ b)
    (h : DegreeAtLeast b p) : DegreeAtLeast a p :=
  fun _ hd => h _ (hd.trans_le hab)

theorem degreeAtLeast_zero (d : ℕ) : DegreeAtLeast d 0 := fun _ _ => by simp

private theorem DegreeAtLeast.add {d : ℕ} {p q : GridRing}
    (hp : DegreeAtLeast d p) (hq : DegreeAtLeast d q) : DegreeAtLeast d (p + q) :=
  fun μ hμ => by simp [hp μ hμ, hq μ hμ]

private theorem DegreeAtLeast.const_mul {d : ℕ} {p : GridRing} (c : ℚ)
    (hp : DegreeAtLeast d p) : DegreeAtLeast d (C c * p) :=
  fun μ hμ => by rw [MvPolynomial.coeff_C_mul, hp μ hμ, mul_zero]

theorem DegreeAtLeast.mul {a b : ℕ} {p q : GridRing}
    (hp : DegreeAtLeast a p) (hq : DegreeAtLeast b q) : DegreeAtLeast (a + b) (p * q) := by
  intro μ hμ
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hd : x.1.degree + x.2.degree = μ.degree :=
    (map_add Finsupp.degree x.1 x.2).symm.trans
      (congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hx))
  by_cases h₁ : x.1.degree < a
  · rw [hp _ h₁, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private theorem DegreeAtLeast.pow {d : ℕ} {p : GridRing} (hp : DegreeAtLeast 1 p) :
    DegreeAtLeast d (p ^ d) := by
  induction d with
  | zero => exact fun _ hc => (Nat.not_lt_zero _ hc).elim
  | succ d ih => rw [pow_succ]; exact ih.mul hp

private theorem degreeAtLeast_X (j : ℕ) : DegreeAtLeast 1 (X j) := by
  intro μ hd
  have hzero := (Finsupp.degree_eq_zero_iff μ).mp (Nat.eq_zero_of_le_zero (by omega))
  subst μ
  exact coeff_zero_X j

private theorem DegreeAtLeast.pow_sub {p q : GridRing}
    (hp : DegreeAtLeast 1 p) (hq : DegreeAtLeast 1 q) (hsub : DegreeAtLeast 2 (p - q)) (n : ℕ) :
    DegreeAtLeast (n + 1) (p ^ n - q ^ n) := by
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact degreeAtLeast_zero 1
  | succ n ih =>
    rw [show p ^ (n + 1) - q ^ (n + 1) =
      (p ^ n - q ^ n) * p + q ^ n * (p - q) by simp only [pow_succ]; ring]
    exact (ih.mul hp).add (hq.pow.mul hsub)

theorem degreeAtLeast_sum {ι : Type*} (s : Finset ι) (p : ι → GridRing) (d : ℕ)
    (hp : ∀ i ∈ s, DegreeAtLeast d (p i)) : DegreeAtLeast d (∑ i ∈ s, p i) := by
  intro μ hμ
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hp i hi μ hμ

private theorem degreeAtLeast_prod {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (p : ι → GridRing) (hp : ∀ i ∈ s, DegreeAtLeast (d i) (p i)) :
    DegreeAtLeast (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact fun _ h => (Nat.not_lt_zero _ h).elim
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

private theorem degreeAtLeast_prod_sub {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (p q : ι → GridRing) (hp : ∀ i ∈ s, DegreeAtLeast (d i) (p i))
    (hq : ∀ i ∈ s, DegreeAtLeast (d i) (q i))
    (hpq : ∀ i ∈ s, DegreeAtLeast (d i + 1) (p i - q i)) :
    DegreeAtLeast ((∑ i ∈ s, d i) + 1) ((∏ i ∈ s, p i) - ∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, sub_self]; exact degreeAtLeast_zero 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hi (i : ι) (hm : i ∈ s) : i ∈ insert a s := Finset.mem_insert_of_mem hm
    have hsub := ih (fun i hi' => hp i (hi i hi')) (fun i hi' => hq i (hi i hi'))
      (fun i hi' => hpq i (hi i hi'))
    rw [show p a * (∏ i ∈ s, p i) - q a * (∏ i ∈ s, q i) =
      p a * ((∏ i ∈ s, p i) - ∏ i ∈ s, q i) +
        (p a - q a) * (∏ i ∈ s, q i) by ring]
    have h₁ := (hp a (Finset.mem_insert_self a s)).mul hsub
    have h₂ := (hpq a (Finset.mem_insert_self a s)).mul
      (degreeAtLeast_prod s d q (fun i hi' => hq i (hi i hi')))
    exact (by simpa only [Nat.add_assoc] using h₁ : DegreeAtLeast _ _).add
      (by simpa only [Nat.add_right_comm] using h₂)

private theorem eval₂Hom_scaling_monomial (s : ℕ → ℚ) (μ : ℕ →₀ ℕ) (c : ℚ) :
    MvPolynomial.eval₂Hom C (fun j => C (s j) * X j) (monomial μ c) =
      monomial μ (c * μ.prod fun j e => s j ^ e) := by
  rw [MvPolynomial.eval₂Hom_monomial]
  have hv (j e : ℕ) : (C (s j) * X j : GridRing) ^ e =
      monomial (Finsupp.single j e) (s j ^ e) := by
    rw [mul_pow, ← map_pow, MvPolynomial.C_mul_X_pow_eq_monomial]
  unfold Finsupp.prod
  simp_rw [hv]
  have hs : (∑ j ∈ μ.support, Finsupp.single j (μ j)) = μ := μ.sum_single
  rw [← MvPolynomial.monomial_sum_prod, hs, C_mul_monomial]

private theorem coeff_eval₂Hom_scaling (s : ℕ → ℚ) (p : GridRing) (μ : ℕ →₀ ℕ) :
    (MvPolynomial.eval₂Hom C (fun j => C (s j) * X j) p).coeff μ =
      p.coeff μ * μ.prod (fun j e => s j ^ e) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [eval₂Hom_scaling_monomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single μ]
  · rw [ite_eq_left rfl]
  · intro ν _ hν
    rw [ite_eq_right hν]
  · intro hμ
    have hzero : p.coeff μ = 0 := not_ne_iff.mp (MvPolynomial.mem_support_iff.not.mp hμ)
    simp [hzero]

private theorem degreeAtLeast_eval_monomial_sub (v : ℕ → GridRing) (s : ℕ → ℚ)
    (hv : ∀ j, DegreeAtLeast 2 (v j - C (s j) * X j)) (μ : ℕ →₀ ℕ) (c : ℚ) :
    DegreeAtLeast (μ.degree + 1)
      (MvPolynomial.eval₂Hom C v (monomial μ c) -
        MvPolynomial.eval₂Hom C (fun j => C (s j) * X j) (monomial μ c)) := by
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial, ← mul_sub]
  apply DegreeAtLeast.const_mul
  let w : ℕ → GridRing := fun j => C (s j) * X j
  have hw (j : ℕ) : DegreeAtLeast 1 (w j) := (degreeAtLeast_X j).const_mul (s j)
  have hy (j : ℕ) : DegreeAtLeast 1 (v j) := by
    have hh := ((hv j).mono (by decide : 1 ≤ 2)).add (hw j)
    simpa only [w, sub_add_cancel] using hh
  have hp := degreeAtLeast_prod_sub μ.support (fun i => μ i)
    (fun i => v i ^ μ i) (fun i => w i ^ μ i)
    (fun i _ => (hy i).pow) (fun i _ => (hw i).pow)
    (fun i _ => (hy i).pow_sub (hw i) (hv i) (μ i))
  exact hp

/-- A substitution with signed diagonal linear part detects every leading coefficient
supported at indices where those signs are nonzero. -/
theorem coeff_zero_of_eval₂Hom_step {v : ℕ → GridRing} {s : ℕ → ℚ}
    (hv : ∀ j, DegreeAtLeast 2 (v j - C (s j) * X j))
    {p : GridRing} {d : ℕ} (hp : DegreeAtLeast d p)
    (heval : MvPolynomial.eval₂Hom C v p = 0)
    {μ : ℕ →₀ ℕ} (hμ : μ.degree = d) (hs : ∀ j ∈ μ.support, s j ≠ 0) :
    p.coeff μ = 0 := by
  have hdiff : DegreeAtLeast (d + 1)
      (MvPolynomial.eval₂Hom C v p - MvPolynomial.eval₂Hom C (fun j => C (s j) * X j) p) := by
    have h₁ := congrArg (MvPolynomial.eval₂Hom C v) (MvPolynomial.as_sum p)
    have h₂ := congrArg (MvPolynomial.eval₂Hom C (fun j => C (s j) * X j))
      (MvPolynomial.as_sum p)
    rw [h₁, h₂, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine degreeAtLeast_sum _ _ _ fun ν hν => ?_
    have hle : d ≤ ν.degree := Nat.le_of_not_gt fun hn => (MvPolynomial.mem_support_iff.mp hν)
      (hp ν hn)
    exact (degreeAtLeast_eval_monomial_sub v s hv ν (p.coeff ν)).mono (by omega)
  have hz := hdiff μ (by omega)
  rw [heval, zero_sub, MvPolynomial.coeff_neg, coeff_eval₂Hom_scaling, neg_eq_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hs j hj))

theorem map_tMul_ring {m : ℕ} (φ : GridRing →+* GridRing) (f g : Trunc m GridRing) :
    (fun i => φ (tMul f g i)) = tMul (fun i => φ (f i)) (fun i => φ (g i)) := by
  funext i
  simp only [tMul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem map_tOne_ring {m : ℕ} (φ : GridRing →+* GridRing) :
    (fun i : Fin m => φ (tOne i)) = tOne := by
  funext i
  simp only [tOne]
  split_ifs <;> simp

theorem map_tInv_ring {m : ℕ} (φ : GridRing →+* GridRing)
    {f : Trunc m GridRing} (hf : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) :
    (fun i => φ (tInv f 1 i)) = tInv (fun i => φ (f i)) 1 := by
  refine tInv_unique _ _ _ (fun hm => by rw [hf hm, map_one, mul_one]) ?_
  rw [← map_tMul_ring, tMul_tInv f 1 (fun hm => by rw [hf hm, mul_one]), map_tOne_ring]

theorem map_stepY_formula (φ : GridRing →+* GridRing) (m : ℕ) (P : Finset ℕ) :
    (fun i => φ (stepY m P i)) =
      tOne - tMul (fun i => φ (stepV m P i)) (tInv (fun i => φ (stepU m P i)) 1) := by
  have hstep : stepY m P = (tOne : Trunc m GridRing) - tMul (stepV m P) (tInv (stepU m P) 1) :=
    rfl
  have hmap : (fun i : Fin m =>
      φ (((tOne : Trunc m GridRing) - tMul (stepV m P) (tInv (stepU m P) 1)) i)) =
      (fun i => φ (tOne i)) - (fun i => φ (tMul (stepV m P) (tInv (stepU m P) 1) i)) := by
    funext i
    simp only [Pi.sub_apply, map_sub]
  rw [hstep, hmap, map_tOne_ring, map_tMul_ring, map_tInv_ring φ (stepU_zero m P)]

theorem degreeAtLeast_one_of_constantCoeff {p : GridRing}
    (hp : MvPolynomial.constantCoeff p = 0) : DegreeAtLeast 1 p := by
  intro μ hm
  have h0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
  simpa only [h0, ← MvPolynomial.constantCoeff_eq] using hp

private theorem constantCoeff_stepY {m : ℕ} (P : Finset ℕ) (i : Fin m) :
    MvPolynomial.constantCoeff (stepY m P i) = 0 := by
  let φ : GridRing →+* GridRing := MvPolynomial.C.comp MvPolynomial.constantCoeff
  have hU : (fun i => φ (stepU m P i)) = tOne := by
    funext j
    simp only [stepU, coordU, tOne]
    split_ifs <;> simp [φ]
  have hV : (fun i => φ (stepV m P i)) = tOne := by
    funext j
    simp only [stepV, coordV, tOne]
    split_ifs <;> simp [φ]
  have hz := map_stepY_formula φ m P
  have hi : tInv (tOne : Trunc m GridRing) 1 = tOne :=
    (tInv_unique tOne tOne 1 (fun hm => by simp [tOne]) (one_tMul tOne)).symm
  rw [hU, hV, one_tMul, hi, sub_self] at hz
  exact MvPolynomial.C_eq_zero.mp (congrFun hz i)

private theorem constantCoeff_zeroRetained (h : ℕ) (p : GridRing) :
    MvPolynomial.constantCoeff (zeroRetainedHom h p) = MvPolynomial.constantCoeff p := by
  have he : MvPolynomial.constantCoeff.comp (zeroRetainedHom h) =
      (MvPolynomial.constantCoeff : GridRing →+* ℚ) := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun j => ?_)
    · simp [zeroRetainedHom]
    · simp only [zeroRetainedHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      split_ifs <;> simp
  exact RingHom.congr_fun he p

/-- The linear sign of a grid variable in the free step coordinates. -/
noncomputable def stepSign (m h : ℕ) (P : Finset ℕ) (j : ℕ) : ℚ :=
  if j < m then if h ∣ j then 0 else if j ∈ P then -1 else 1 else 1

/-- The step substitution with retained variables zeroed. Variables beyond the truncation
are fixed, since none occur in the truncated grid. -/
noncomputable def freeStepSubst (m h : ℕ) (P : Finset ℕ) (j : ℕ) : GridRing :=
  if hj : j < m then zeroRetainedHom h (stepY m P ⟨j, hj⟩) else X j

/-- The free step substitution and its signed diagonal part differ only in degree two and up. -/
theorem freeStepSubst_linear (m h : ℕ) (P : Finset ℕ) (j : ℕ) :
    DegreeAtLeast 2 (freeStepSubst m h P j - C (stepSign m h P j) * X j) := by
  by_cases hj : j < m
  · let i : Fin m := ⟨j, hj⟩
    let φ := zeroRetainedHom h
    let U := stepU m P
    let V := stepV m P
    let Y := stepY m P
    have hY : ∀ a, DegreeAtLeast 1 (φ (Y a)) := fun a =>
      degreeAtLeast_one_of_constantCoeff
        ((constantCoeff_zeroRetained h (Y a)).trans (constantCoeff_stepY P a))
    have hU : ∀ a, DegreeAtLeast 1 (φ ((U - (tOne : Trunc m GridRing)) a)) := by
      intro a
      apply degreeAtLeast_one_of_constantCoeff
      rw [constantCoeff_zeroRetained, Pi.sub_apply, map_sub]
      simp only [U, stepU, coordU, tOne]
      split_ifs <;> simp
    have ht : DegreeAtLeast 2 (φ (tMul Y (U - tOne) i)) := by
      rw [congrFun (map_tMul_ring φ Y (U - tOne)) i, tMul]
      refine degreeAtLeast_sum _ _ _ fun k _ => ?_
      split_ifs <;> first | exact (hY _).mul (hU _) | exact degreeAtLeast_zero _
    have hUV : tMul Y U = U - V := by
      have hh := tOne_sub_stepY_mul_stepU m P
      rw [sub_tMul, one_tMul] at hh
      change U - tMul Y U = V at hh
      exact (sub_sub_cancel U (tMul Y U)).symm.trans (congrArg (U - ·) hh)
    have hT : tMul Y (U - tOne) = U - V - Y := by
      rw [tMul_sub, tMul_one, hUV]
    have hlin : φ ((U - V) i) = C (stepSign m h P j) * X j := by
      by_cases hdiv : h ∣ j
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [stepSign, hj, U, V, coordU, coordV, stepU, stepV, i, φ]
        · by_cases hp : j ∈ P <;> simp [stepSign, hj, hdiv, U, V, coordU, coordV, stepU,
            stepV, i, hj0.ne', hp, φ, zeroRetainedHom]
      · have hj0 : j ≠ 0 := fun he => hdiv (he ▸ dvd_zero h)
        by_cases hp : j ∈ P <;> simp [stepSign, hj, hdiv, U, V, coordU, coordV, stepU,
          stepV, i, hj0, hp, φ, zeroRetainedHom]
    rw [congrFun hT i, Pi.sub_apply, map_sub, hlin] at ht
    rw [freeStepSubst, dite_eq_left hj]
    intro μ hμ
    have hz := ht μ hμ
    change (φ (Y i) - C (stepSign m h P j) * X j).coeff μ = 0
    rw [← neg_sub, MvPolynomial.coeff_neg, hz, neg_zero]
  · simp [freeStepSubst, stepSign, hj, degreeAtLeast_zero]

end LeadingCoefficients

end SkewRibbonTensor.FirstColumn
