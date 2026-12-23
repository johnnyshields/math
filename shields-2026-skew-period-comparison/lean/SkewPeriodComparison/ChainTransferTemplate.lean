/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.ChainTransferPrecision
import SkewPeriodComparison.DeterminantImport
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Common hook templates and detector identification

`thm:chain-transfer`: a single homogeneous preimage supplies a full Bernstein
expansion. Common admission uses equality of the two rational functions at the
same transcendental horizontal residue, not an equality of their coefficients.
-/

-- Keep the literal chain, both ribbon sizes, and their detector transfer together.
set_option linter.style.longFile 2100

namespace SkewPeriodComparison.ChainTransferTemplate

open Finset MvPolynomial CornerGluing CornerGluing.MarkedInner
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open ChainTransfer ChainTransferPrecision SquareCapRoot

local notation "Y" => (Polynomial.X : Polynomial ℚ)

/-- The actual range of Laurent indices for the ribbon's hook legs. -/
def hookLabels (J z : ℕ) : Finset ℤ := (range J).image fun l : ℕ => (l : ℤ) - z

@[simp] theorem mem_hookLabels {J z : ℕ} {l : ℤ} :
    l ∈ hookLabels J z ↔ 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J := by
  unfold hookLabels
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨hl, hJ⟩
    exact ⟨((z : ℤ) + l).toNat, by omega, by omega⟩

private noncomputable def legPolynomial (J l : ℕ) : Polynomial ℚ :=
  Y ^ (J - 1 - l) * (1 - Y) ^ l

/-- The polynomial numerator after clearing the two unit factors from the
admitted Laurent hook template. -/
noncomputable def hookNumerator (J z : ℕ) (I : Finset ℤ) (c : ℤ → ℚ) : Polynomial ℚ :=
  ∑ l ∈ I, Polynomial.C (c l) * legPolynomial J ((z : ℤ) + l).toNat

private noncomputable abbrev specialization : Lambda →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval (fun j : ℕ+ => Y ^ ((j : ℕ) - 1))

private theorem specialization_hook {J l : ℕ} (hl : l < J) :
    probeSpecialization (hookProfile J l hl).schur = legPolynomial J l := by
  have h := hook_specialization specialization.toRingHom (1 : Polynomial ℚ) Y
    (fun j => by simp [specialization]) hl
  change probeSpecialization (hookProfile J l hl).schur = _ at h
  simpa only [legPolynomial, one_pow, one_mul] using h

/-- The numerator is the specialization of the actual hook Schur combination. -/
theorem specialization_hookTemplate {J z : ℕ} (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) :
    probeSpecialization (hookTemplate J z I c hI) = hookNumerator J z I c := by
  have hC (a : ℚ) : specialization (C a) = Polynomial.C a := by
    simp [specialization, Polynomial.algebraMap_eq]
  unfold hookNumerator
  rw [← Finset.sum_attach I]
  change specialization (hookTemplate J z I c hI) = _
  unfold hookTemplate
  simp only [map_sum, map_mul, hC]
  refine sum_congr rfl fun l _ => ?_
  change Polynomial.C (c l) * probeSpecialization (hookProfile J _ _).schur = _
  rw [specialization_hook]

/-- A weight-`J` homogeneous preimage specializes to degree at most `J - 1`:
a positive-weight monomial has at least one complete-function factor. -/
theorem specialization_degree {J : ℕ} (hJ : 0 < J) {Q : Lambda}
    (hQ : Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J) :
    (probeSpecialization Q).natDegree ≤ J - 1 := by
  classical
  change (specialization Q).natDegree ≤ J - 1
  rw [Q.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  have hWeight : (∑ j ∈ d.support, d j * (j : ℕ)) = J := by
    have hh := hQ (MvPolynomial.mem_support_iff.mp hd)
    change Finsupp.weight (fun j : ℕ+ => (j : ℕ)) d = J at hh
    simpa only [Finsupp.weight_apply, Finsupp.sum, Nat.nsmul_eq_mul] using hh
  have hn : d.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro he
    have hz : J = 0 := by simpa [he] using hWeight.symm
    omega
  have hFactors : 0 < ∑ j ∈ d.support, d j := by
    obtain ⟨j, hj⟩ := hn
    exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)).trans_le
      (Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) hj)
  have he : (∑ j ∈ d.support, d j * ((j : ℕ) - 1)) + ∑ j ∈ d.support, d j = J := by
    rw [← sum_add_distrib, ← hWeight]
    exact sum_congr rfl fun j _ => by
      calc
        d j * ((j : ℕ) - 1) + d j = d j * (((j : ℕ) - 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        _ = d j * (j : ℕ) := by rw [Nat.sub_add_cancel j.pos]
  have hf : (∑ j ∈ d.support, d j * ((j : ℕ) - 1)) ≤ J - 1 := by omega
  rw [MvPolynomial.aeval_monomial]
  simp only [Polynomial.algebraMap_eq, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
    simpa only [Nat.mul_comm] using hf)

/-- Every polynomial of degree at most `J - 1` has a hook numerator for the
entire leg interval of one ribbon. The coefficients for that ribbon need not
be supported in the allowable interval of a second ribbon. -/
theorem exists_hook_numerator {J : ℕ} (hJ : 0 < J) (z : ℕ) (T : Polynomial ℚ)
    (hT : T.natDegree ≤ J - 1) :
    ∃ c : ℤ → ℚ, T = hookNumerator J z (hookLabels J z) c := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  let B := Polynomial.degreeLT ℚ (m + 1)
  let k (i : Fin (m + 1)) : ℕ := Fin.rev i
  let v (i : Fin (m + 1)) : B := ⟨bernsteinPolynomial ℚ m (k i), by
    apply Polynomial.mem_degreeLT.mpr
    have hk : k i ≤ m := Nat.le_of_lt_succ (Fin.rev i).isLt
    have hdeg : (bernsteinPolynomial ℚ m (k i)).natDegree ≤ m := by
      unfold bernsteinPolynomial
      calc
        _ ≤ (Y ^ k i * (1 - Y) ^ (m - k i)).natDegree := by
          rw [mul_assoc]
          simpa only [Polynomial.C_eq_natCast] using
            (Polynomial.natDegree_C_mul_le (m.choose (k i) : ℚ)
              (Y ^ k i * (1 - Y) ^ (m - k i)))
        _ ≤ k i + (m - k i) := by
          refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
          · rw [Polynomial.natDegree_X_pow]
          · have hOne : (1 - Y).natDegree ≤ 1 :=
              (Polynomial.natDegree_sub_le 1 Y).trans (by simp)
            simpa only [Nat.mul_one] using Polynomial.natDegree_pow_le_of_le (m - k i) hOne
        _ = m := Nat.add_sub_of_le hk
    exact (Polynomial.degree_le_of_natDegree_le hdeg).trans_lt
      (by exact_mod_cast Nat.lt_succ_self m)⟩
  have hv : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (Submodule.subtype B)
    change LinearIndependent ℚ (fun i : Fin (m + 1) => bernsteinPolynomial ℚ m (Fin.rev i))
    exact (linearIndependent_equiv (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
      (f := fun i : Fin (m + 1) => bernsteinPolynomial ℚ m i)).mpr
        (bernsteinPolynomial.linearIndependent m)
  have hdim : Fintype.card (Fin (m + 1)) = Module.finrank ℚ B :=
    (Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℚ (m + 1))).symm
  let basis := basisOfLinearIndependentOfCardEqFinrank hv hdim
  let T' : B := ⟨T, Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_le_of_natDegree_le (by simpa using hT : T.natDegree ≤ m)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self m))⟩
  let c (l : ℤ) : ℚ :=
    if hl : ((z : ℤ) + l).toNat < m + 1 then
      let i : Fin (m + 1) := ⟨((z : ℤ) + l).toNat, hl⟩
      basis.repr T' i * (m.choose (k i) : ℚ)
    else 0
  refine ⟨c, ?_⟩
  have hEq (i : Fin (m + 1)) : (v i : Polynomial ℚ) =
      Polynomial.C (m.choose (k i) : ℚ) * legPolynomial (m + 1) i := by
    have hk : k i = m - (i : ℕ) := by simp [k, Fin.val_rev]
    have hk' : m - k i = (i : ℕ) := by rw [hk]; omega
    change bernsteinPolynomial ℚ m (k i) = _
    rw [bernsteinPolynomial, legPolynomial, hk', hk]
    simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast, mul_assoc]
  have he := congrArg (Submodule.subtype B) (basis.sum_repr T')
  change (Submodule.subtype B) (∑ i, basis.repr T' i • basis i) = T at he
  simp only [map_sum, map_smul] at he
  have hinj : Set.InjOn (fun l : ℕ => (l : ℤ) - z) (range (m + 1) : Set ℕ) := by
    intro a _ b _ he
    change (a : ℤ) - (z : ℤ) = (b : ℤ) - (z : ℤ) at he
    omega
  rw [hookNumerator, hookLabels, Finset.sum_image hinj]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← he]
  apply sum_congr rfl
  intro i _
  have hBasis : basis i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv hdim) i
  have hidx : ((z : ℤ) + ((i : ℕ) - (z : ℤ))).toNat = (i : ℕ) := by omega
  have hc : c ((i : ℕ) - (z : ℤ)) = basis.repr T' i * (m.choose (k i) : ℚ) := by
    dsimp only [c]
    have hlt : ((z : ℤ) + ((i : ℕ) - (z : ℤ))).toNat < m + 1 := by
      rw [hidx]
      exact i.isLt
    rw [dite_eq_left hlt]
    have hi : (⟨_, hlt⟩ : Fin (m + 1)) = i := Fin.ext hidx
    rw [hi]
  rw [hidx, hc, hBasis]
  change basis.repr T' i • (v i : Polynomial ℚ) = _
  rw [hEq, Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_mul, mul_assoc]

section Rational

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Denominator used by the freely defined detector of the parent proof. -/
noncomputable def detectorDenominator (h z : ℕ) : Polynomial ℚ := Y ^ h * (1 - Y) ^ z

theorem detectorDenominator_ne_zero (h z : ℕ) : detectorDenominator h z ≠ 0 := by
  have hOne : (1 - Y) ≠ 0 := by
    intro he
    exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by
      rw [Polynomial.C_1, sub_eq_zero]
      exact (sub_eq_zero.mp he).symm)
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hOne)

/-- The detector produced from the homogeneous preimage, before any independently
supplied rational function is compared with it. -/
noncomputable def canonicalDetector (Q : Lambda) (h z : ℕ) : RatFunc ℚ :=
  RatFunc.mk (probeSpecialization Q) (detectorDenominator h z)

private theorem evaluated_denominator {R : Type*} [CommRing R] [Algebra ℚ R]
    (u w : Rˣ) (hw : (w : R) = 1 - (u : R)) (h z : ℕ) :
    Polynomial.aeval (u : R) (detectorDenominator h z) = (u : R) ^ h * (w : R) ^ z := by
  simp [detectorDenominator, hw]

private theorem split_power {R : Type*} [CommRing R]
    (u : Rˣ) {n a : ℕ} {l : ℤ} (he : (n : ℤ) = (a : ℤ) + l) :
    (u : R) ^ n = (u : R) ^ a * (↑(u ^ l) : R) := by
  have h : u ^ (n : ℤ) = u ^ (a : ℤ) * u ^ l := by rw [he, zpow_add]
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mul] using
    congrArg (fun x : Rˣ => (x : R)) h

private theorem cleared_template_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    (u w : Rˣ) (hw : (w : R) = 1 - (u : R))
    {J h z d : ℕ} (hJ : h + z + d + 1 = J) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) :
    Polynomial.aeval (u : R) (hookNumerator J z I c) =
      templateValue I c d u w * Polynomial.aeval (u : R) (detectorDenominator h z) := by
  rw [evaluated_denominator u w hw]
  rw [hookNumerator, map_sum, templateValue, Finset.sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have hlo := (hI l hl).1
  have hhi := (hI l hl).2
  have h₁ : (↑(((z : ℤ) + l).toNat) : ℤ) = (z : ℤ) + l :=
    Int.toNat_of_nonneg hlo
  have h₂ : (↑(J - 1 - ((z : ℤ) + l).toNat) : ℤ) = (h : ℤ) + ((d : ℤ) - l) := by
    omega
  simp only [legPolynomial, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
    Polynomial.aeval_C, ← hw]
  rw [split_power u h₂, split_power w h₁]
  ring

private theorem evaluated_hook_numerator (u w : Kˣ) (hw : (w : K) = 1 - (u : K))
    {J h z d : ℕ} (hJ : h + z + d + 1 = J) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) :
    Polynomial.aeval (u : K) (hookNumerator J z I c) /
        Polynomial.aeval (u : K) (detectorDenominator h z) = templateValue I c d u w := by
  apply (div_eq_iff ?_).mpr (cleared_template_eval u w hw hJ I c hI)
  rw [evaluated_denominator u w hw]
  exact mul_ne_zero (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ w.ne_zero)

/-- Comparing rational functions at a transcendental residue is injective.
Both denominators are checked before clearing. -/
theorem detector_eq_of_residue {u : K} (hu : Transcendental ℚ u)
    {P Q : Polynomial ℚ} (hQ : Q ≠ 0) (ρ : RatFunc ℚ)
    (h : Polynomial.aeval u P / Polynomial.aeval u Q =
      DeterminantImport.rationalAt u ρ) : RatFunc.mk P Q = ρ := by
  have hinj := transcendental_iff_injective.mp hu
  have h₀ (S : Polynomial ℚ) (hs : S ≠ 0) : Polynomial.aeval u S ≠ 0 :=
    fun e => hs (hinj (e.trans (map_zero (Polynomial.aeval u)).symm))
  have hc : Polynomial.aeval u (P * ρ.denom) = Polynomial.aeval u (ρ.num * Q) := by
    simp only [map_mul]
    exact (div_eq_div_iff (h₀ _ hQ) (h₀ _ ρ.denom_ne_zero)).mp h
  have hp : P * ρ.denom = ρ.num * Q := hinj hc
  exact ((RatFunc.mk_eq_mk hQ ρ.denom_ne_zero).mpr hp).trans
    ((RatFunc.mk_eq_div _ _).trans (RatFunc.num_div_denom ρ))

private theorem rationalAt_canonical (u : K) (hu : Transcendental ℚ u)
    (Q : Lambda) (h z : ℕ) :
    DeterminantImport.rationalAt u (canonicalDetector Q h z) =
      Polynomial.aeval u (probeSpecialization Q) /
        Polynomial.aeval u (detectorDenominator h z) := by
  let ρ := canonicalDetector Q h z
  have hQ := detectorDenominator_ne_zero h z
  have hinj := transcendental_iff_injective.mp hu
  have h₀ (S : Polynomial ℚ) (hs : S ≠ 0) : Polynomial.aeval u S ≠ 0 :=
    fun e => hs (hinj (e.trans (map_zero (Polynomial.aeval u)).symm))
  have he : RatFunc.mk ρ.num ρ.denom = RatFunc.mk (probeSpecialization Q)
      (detectorDenominator h z) := by
    exact (RatFunc.mk_eq_div _ _).trans (RatFunc.num_div_denom ρ)
  have hp := (RatFunc.mk_eq_mk ρ.denom_ne_zero hQ).mp he
  apply (div_eq_div_iff (h₀ _ ρ.denom_ne_zero) (h₀ _ hQ)).mpr
  simpa only [map_mul] using congrArg (Polynomial.aeval u) hp

/-- A shared transcendental horizontal residue produces common admission from
the two numerator identities. Coefficient agreement is deduced on the union
and nonzero coefficients then lie in the intersection. -/
theorem common_hook_numerators (u w : Kˣ) (hw : (w : K) = 1 - (u : K))
    (hu : Transcendental ℚ (u : K)) {J₁ J₂ h₁ h₂ z₁ z₂ d : ℕ}
    (hJ₁ : h₁ + z₁ + d + 1 = J₁) (hJ₂ : h₂ + z₂ + d + 1 = J₂)
    (T₁ T₂ : Polynomial ℚ) (hT₁ : T₁.natDegree ≤ J₁ - 1)
    (hT₂ : T₂.natDegree ≤ J₂ - 1)
    (hMatch : Polynomial.aeval (u : K) T₁ /
        Polynomial.aeval (u : K) (detectorDenominator h₁ z₁) =
      Polynomial.aeval (u : K) T₂ / Polynomial.aeval (u : K) (detectorDenominator h₂ z₂)) :
    ∃ I : Finset ℤ, ∃ c : ℤ → ℚ,
      I ⊆ hookLabels J₁ z₁ ∩ hookLabels J₂ z₂ ∧
      T₁ = hookNumerator J₁ z₁ I c ∧ T₂ = hookNumerator J₂ z₂ I c := by
  classical
  let I₁ := hookLabels J₁ z₁
  let I₂ := hookLabels J₂ z₂
  obtain ⟨c₁, he₁⟩ := exists_hook_numerator (by omega : 0 < J₁) z₁ T₁ hT₁
  obtain ⟨c₂, he₂⟩ := exists_hook_numerator (by omega : 0 < J₂) z₂ T₂ hT₂
  let a (l : ℤ) : ℚ := if l ∈ I₁ then c₁ l else 0
  let b (l : ℤ) : ℚ := if l ∈ I₂ then c₂ l else 0
  have hEval₁ : templateValue I₁ c₁ d u w =
      Polynomial.aeval (u : K) T₁ / Polynomial.aeval (u : K) (detectorDenominator h₁ z₁) := by
    rw [he₁]
    exact (evaluated_hook_numerator u w hw hJ₁ I₁ c₁
      (fun l hl => mem_hookLabels.mp hl)).symm
  have hEval₂ : templateValue I₂ c₂ d u w =
      Polynomial.aeval (u : K) T₂ / Polynomial.aeval (u : K) (detectorDenominator h₂ z₂) := by
    rw [he₂]
    exact (evaluated_hook_numerator u w hw hJ₂ I₂ c₂
      (fun l hl => mem_hookLabels.mp hl)).symm
  have extend (X Y' : Finset ℤ) (hXY : X ⊆ Y') (c : ℤ → ℚ) :
      templateValue X c d u w =
        templateValue Y' (fun j => if j ∈ X then c j else 0) d u w := by
    unfold templateValue
    calc
      _ = ∑ l ∈ X, algebraMap ℚ K (if l ∈ X then c l else 0) *
          (↑(u ^ ((d : ℤ) - l)) : K) * (↑(w ^ l) : K) := by
        exact sum_congr rfl fun l hl => by rw [ite_eq_left hl]
      _ = _ := sum_subset hXY (fun j _ hj => by simp [hj])
  have hab : ∀ j ∈ I₁ ∪ I₂, a j = b j := by
    apply template_coefficients_unique (I₁ ∪ I₂) a b d u w hw hu
    rw [← extend I₁ _ Finset.subset_union_left, ← extend I₂ _ Finset.subset_union_right,
      hEval₁, hEval₂, hMatch]
  refine ⟨I₁ ∩ I₂, a, Subset.rfl, ?_, ?_⟩
  · rw [he₁]
    change hookNumerator J₁ z₁ I₁ c₁ = hookNumerator J₁ z₁ (I₁ ∩ I₂) a
    unfold hookNumerator
    symm
    calc
      _ = ∑ l ∈ I₁ ∩ I₂, Polynomial.C (c₁ l) * legPolynomial J₁ ((z₁ : ℤ) + l).toNat := by
        exact sum_congr rfl fun l hl => by simp [a, (mem_inter.mp hl).1]
      _ = _ := sum_subset Finset.inter_subset_left (fun l hl hn => by
        have hl₂ : l ∉ I₂ := fun h => hn (mem_inter.mpr ⟨hl, h⟩)
        have hz := hab l (mem_union_left _ hl)
        simp only [a, b, ite_eq_left hl, ite_eq_right hl₂] at hz
        simp [hz])
  · rw [he₂]
    change hookNumerator J₂ z₂ I₂ c₂ = hookNumerator J₂ z₂ (I₁ ∩ I₂) a
    unfold hookNumerator
    symm
    calc
      _ = ∑ l ∈ I₁ ∩ I₂, Polynomial.C (c₂ l) * legPolynomial J₂ ((z₂ : ℤ) + l).toNat := by
        refine sum_congr rfl fun l hl => ?_
        have h₂ := (mem_inter.mp hl).2
        rw [hab l (mem_union_right _ h₂), show b l = c₂ l by simp [b, h₂]]
      _ = _ := sum_subset Finset.inter_subset_right (fun l hl hn => by
        have hl₁ : l ∉ I₁ := fun h => hn (mem_inter.mpr ⟨h, hl⟩)
        have hz := hab l (mem_union_right _ hl)
        simp only [a, b, ite_eq_right hl₁, ite_eq_left hl] at hz
        simp [← hz])

/-- Data produced by one homogeneous parent probe at its actual window residue.
The detector is defined from the preimage; its match is an output of residue transfer. -/
structure ProbeDetectorAt (u residual : K) (d : ℕ) where
  Q : Lambda
  J : ℕ
  h : ℕ
  z : ℕ
  weight : Q.IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) J
  size : h + z + d + 1 = J
  match_residue : Polynomial.aeval u (probeSpecialization Q) /
    Polynomial.aeval u (detectorDenominator h z) = residual

/-- Two probes with the same actual residue admit one finite hook template in both
ranges. Their rational detectors agree, even when their probe lengths differ. -/
theorem common_template_of_probes {u residual : K} {d : ℕ}
    (hu : Transcendental ℚ u) (P₁ P₂ : ProbeDetectorAt u residual d) :
    canonicalDetector P₁.Q P₁.h P₁.z = canonicalDetector P₂.Q P₂.h P₂.z ∧
      ∃ (I : Finset ℤ) (c : ℤ → ℚ)
        (h₁ : ∀ l ∈ I, 0 ≤ (P₁.z : ℤ) + l ∧ (P₁.z : ℤ) + l < P₁.J)
        (h₂ : ∀ l ∈ I, 0 ≤ (P₂.z : ℤ) + l ∧ (P₂.z : ℤ) + l < P₂.J),
        probeSpecialization P₁.Q = probeSpecialization (hookTemplate P₁.J P₁.z I c h₁) ∧
        probeSpecialization P₂.Q = probeSpecialization (hookTemplate P₂.J P₂.z I c h₂) := by
  have hMatch := P₁.match_residue.trans P₂.match_residue.symm
  have hu₀ : u ≠ 0 := by
    rintro rfl
    exact hu isAlgebraic_zero
  have hu₁ : u ≠ 1 := by
    rintro rfl
    exact hu isAlgebraic_one
  let a := Units.mk0 u hu₀
  let b := Units.mk0 (1 - u) (sub_ne_zero.mpr hu₁.symm)
  obtain ⟨I, c, hI, he₁, he₂⟩ := common_hook_numerators a b rfl hu P₁.size P₂.size
    (probeSpecialization P₁.Q) (probeSpecialization P₂.Q)
    (specialization_degree (by have := P₁.size; omega) P₁.weight)
    (specialization_degree (by have := P₂.size; omega) P₂.weight) hMatch
  have h₁ (l : ℤ) (hl : l ∈ I) :
      0 ≤ (P₁.z : ℤ) + l ∧ (P₁.z : ℤ) + l < P₁.J :=
    mem_hookLabels.mp (mem_inter.mp (hI hl)).1
  have h₂ (l : ℤ) (hl : l ∈ I) :
      0 ≤ (P₂.z : ℤ) + l ∧ (P₂.z : ℤ) + l < P₂.J :=
    mem_hookLabels.mp (mem_inter.mp (hI hl)).2
  refine ⟨?_, I, c, h₁, h₂, ?_, ?_⟩
  · apply detector_eq_of_residue hu (detectorDenominator_ne_zero _ _)
    rw [rationalAt_canonical u hu]
    exact hMatch
  · rw [specialization_hookTemplate]; exact he₁
  · rw [specialization_hookTemplate]; exact he₂

/-- A separately supplied detector agrees with the freely defined one only after
its evaluation is shown to match the same actual residue. -/
theorem supplied_detector_eq {u residual : K} {d : ℕ} (hu : Transcendental ℚ u)
    (P : ProbeDetectorAt u residual d) (ρ : RatFunc ℚ)
    (hρ : residual = DeterminantImport.rationalAt u ρ) :
    canonicalDetector P.Q P.h P.z = ρ :=
  detector_eq_of_residue hu (detectorDenominator_ne_zero _ _) ρ
    (P.match_residue.trans hρ)
end Rational

section Actual

open SkewPeriodComparison.SquareCapNestedChain (outerEdge outer_edge_counts_add overlapStep)

noncomputable local instance otherRatAlgebra (N : ℕ+) : Algebra ℚ (OtherField N) :=
  OreLocalization.instAlgebra

noncomputable local instance fractionRatAlgebra : Algebra ℚ (FractionRing Lambda) :=
  OreLocalization.instAlgebra

noncomputable local instance regularRatAlgebra {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) : Algebra ℚ p.RegularRing := OreLocalization.instAlgebra

private theorem map_template {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (I : Finset ℤ) (c : ℤ → ℚ) (d : ℕ) (u w : Rˣ) :
    φ (templateValue I c d u w) =
      templateValue I c d (Units.map φ.toMonoidHom u) (Units.map φ.toMonoidHom w) := by
  unfold templateValue
  rw [map_sum]
  refine sum_congr rfl fun l _ => ?_
  have hpow (a : Rˣ) (i : ℤ) :
      φ (↑(a ^ i) : R) = (↑((Units.map φ.toMonoidHom a) ^ i) : S) := by
    change (↑(Units.map φ.toMonoidHom (a ^ i)) : S) = _
    rw [map_zpow]
  rw [map_mul φ, map_mul φ, AlgHom.commutes, hpow u, hpow w]

private theorem map_unit_inverse {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* F) (u : Rˣ) : φ (↑u⁻¹ : R) = (φ (u : R))⁻¹ := by
  have hn := (u.isUnit.map φ).ne_zero
  apply mul_right_cancel₀ hn
  rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hn]

private theorem series_unit_inverse {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* PowerSeries F) (u : Rˣ) : φ (↑u⁻¹ : R) = (φ (u : R))⁻¹ := by
  have hn : PowerSeries.constantCoeff (φ (u : R)) ≠ 0 :=
    (u.isUnit.map (PowerSeries.constantCoeff.comp φ)).ne_zero
  apply (PowerSeries.eq_inv_iff_mul_eq_one hn).mpr
  rw [← map_mul, Units.inv_mul, map_one]

/-- Identification holds for the complete normal series of the determinant defect,
not merely its residue. The detector is either the canonical fraction or one
identified with it by `supplied_detector_eq`. Cancelling the rational fraction
preserves the unit denominator of the canonical evaluation. -/
theorem template_normal_detector {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m t : ℕ} (U : Profile n) (A : Profile m) (B : Profile t)
    (f u w : p.RegularRingˣ)
    (hf : (f : p.RegularRing) = algebraMap Lambda p.RegularRing U.schur)
    (hu : (u : p.RegularRing) = algebraMap Lambda p.RegularRing B.schur *
      (↑f⁻¹ : p.RegularRing) ^ 2)
    (hw : (w : p.RegularRing) = 1 - (u : p.RegularRing))
    {b v h z J : ℕ} (hJ : h + z + (b - v) + 1 = J)
    (Q : Lambda) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J)
    (hNum : probeSpecialization Q = hookNumerator J z I c)
    (ρ : RatFunc ℚ) (hρ : canonicalDetector Q h z = ρ) :
    p.normalSeries ((f : p.RegularRing) ^ v *
      (algebraMap Lambda p.RegularRing A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b -
        templateValue I c (b - v) u w) =
      p.originalDeterminantDefect U A B v b ρ.num ρ.denom := by
  let ψ := p.normalSeries
  let us := Units.map ψ.toMonoidHom u
  let ws := Units.map ψ.toMonoidHom w
  let x := (us : PowerSeries (OtherField p.top))
  let T := templateValue I c (b - v) us ws
  let N := probeSpecialization Q
  let M := detectorDenominator h z
  have hw' : (ws : PowerSeries (OtherField p.top)) = 1 - x := by
    change ψ (w : p.RegularRing) = 1 - ψ (u : p.RegularRing)
    rw [hw, map_sub, map_one]
  have hEval : Polynomial.aeval x N = T * Polynomial.aeval x M := by
    change Polynomial.aeval x (probeSpecialization Q) = _
    rw [hNum]
    exact cleared_template_eval us ws hw' hJ I c hI
  have hM : M ≠ 0 := detectorDenominator_ne_zero h z
  have hUnit : IsUnit (Polynomial.aeval x M) := by
    change IsUnit (Polynomial.aeval x (detectorDenominator h z))
    rw [evaluated_denominator us ws hw']
    exact (us.isUnit.pow _).mul (ws.isUnit.pow _)
  have hM₀ : PowerSeries.constantCoeff (Polynomial.aeval x M) ≠ 0 :=
    (hUnit.map PowerSeries.constantCoeff).ne_zero
  have hDen : ρ.denom ∣ M := by
    rw [← hρ, canonicalDetector, RatFunc.mk_eq_div]
    exact RatFunc.denom_div_dvd _ _
  have hDen₀ : PowerSeries.constantCoeff (Polynomial.aeval x ρ.denom) ≠ 0 := by
    obtain ⟨E, he⟩ := hDen
    intro hz
    exact hM₀ (by rw [he, map_mul, map_mul, hz, zero_mul])
  have hCross₀ : RatFunc.mk N M = RatFunc.mk ρ.num ρ.denom := hρ.trans
    ((RatFunc.mk_eq_div _ _).trans (RatFunc.num_div_denom ρ)).symm
  have hCross := congrArg (Polynomial.aeval x)
    ((RatFunc.mk_eq_mk hM ρ.denom_ne_zero).mp hCross₀)
  simp only [map_mul, hEval] at hCross
  have hMul : T * Polynomial.aeval x ρ.denom = Polynomial.aeval x ρ.num := by
    apply hUnit.mul_right_cancel
    calc
      _ = (T * Polynomial.aeval x M) * Polynomial.aeval x ρ.denom := mul_right_comm _ _ _
      _ = _ := hCross
  have hRho : T = Polynomial.aeval x ρ.num * (Polynomial.aeval x ρ.denom)⁻¹ := by
    rw [← hMul, mul_assoc, PowerSeries.mul_inv_cancel _ hDen₀, mul_one]
  have hX : x = p.normalPolynomialSeries B.schur *
      (p.normalPolynomialSeries U.schur)⁻¹ ^ 2 := by
    change ψ (u : p.RegularRing) = _
    rw [hu, map_mul, map_pow, series_unit_inverse, hf]
    repeat rw [p.normalSeries_polynomial]
  have hMap : ψ (templateValue I c (b - v) u w) = T :=
    map_template ψ.toRatAlgHom I c (b - v) u w
  change ψ _ = _
  rw [map_sub, map_mul, map_pow, map_pow, map_mul, map_pow, series_unit_inverse,
    hf, p.normalSeries_polynomial, p.normalSeries_polynomial, hMap, hRho, hX]
  rfl

private theorem rationalAt_of_regular_fraction {K : Type*} [Field K] [Algebra ℚ K]
    (x : K) (P Q : Polynomial ℚ) (hQ : Q ≠ 0) (hx : Polynomial.aeval x Q ≠ 0)
    (ρ : RatFunc ℚ) (hρ : RatFunc.mk P Q = ρ) :
    DeterminantImport.rationalAt x ρ = Polynomial.aeval x P / Polynomial.aeval x Q := by
  have hd : ρ.denom ∣ Q := by
    rw [← hρ, RatFunc.mk_eq_div]
    exact RatFunc.denom_div_dvd P Q
  have hd₀ : Polynomial.aeval x ρ.denom ≠ 0 := by
    obtain ⟨A, he⟩ := hd
    intro hz
    exact hx (by rw [he, map_mul, hz, zero_mul])
  have he : RatFunc.mk ρ.num ρ.denom = RatFunc.mk P Q :=
    ((RatFunc.mk_eq_div _ _).trans (RatFunc.num_div_denom ρ)).trans hρ.symm
  apply (div_eq_div_iff hd₀ hx).mpr
  simpa only [map_mul] using
    congrArg (Polynomial.aeval x) ((RatFunc.mk_eq_mk ρ.denom_ne_zero hQ).mp he)

/-- The exact local template defect maps to the manuscript's rational defect
in the original fraction field. The equality is not just a comparison of
normal coefficients. -/
theorem template_field_detector {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m t : ℕ} (U : Profile n) (A : Profile m) (B : Profile t)
    (f u w : p.RegularRingˣ)
    (hf : (f : p.RegularRing) = algebraMap Lambda p.RegularRing U.schur)
    (hu : (u : p.RegularRing) = algebraMap Lambda p.RegularRing B.schur *
      (↑f⁻¹ : p.RegularRing) ^ 2)
    (hw : (w : p.RegularRing) = 1 - (u : p.RegularRing))
    {b v h z J : ℕ} (hJ : h + z + (b - v) + 1 = J)
    (Q : Lambda) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J)
    (hNum : probeSpecialization Q = hookNumerator J z I c)
    (ρ : RatFunc ℚ) (hρ : canonicalDetector Q h z = ρ) :
    p.regularEmbedding ((f : p.RegularRing) ^ v *
      (algebraMap Lambda p.RegularRing A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b -
        templateValue I c (b - v) u w) =
      DeterminantImport.determinantDefect U A B v b ρ := by
  let ψ := p.regularEmbedding
  let us := Units.map ψ.toMonoidHom u
  let ws := Units.map ψ.toMonoidHom w
  let x := (us : actualField)
  have hw' : (ws : actualField) = 1 - x := by
    change ψ (w : p.RegularRing) = 1 - ψ (u : p.RegularRing)
    rw [hw, map_sub, map_one]
  have hz : Polynomial.aeval x (detectorDenominator h z) ≠ 0 := by
    rw [evaluated_denominator us ws hw']
    exact mul_ne_zero (pow_ne_zero _ us.ne_zero) (pow_ne_zero _ ws.ne_zero)
  have hId : DeterminantImport.rationalAt x ρ = templateValue I c (b - v) us ws := by
    rw [rationalAt_of_regular_fraction x _ _ (detectorDenominator_ne_zero h z) hz ρ hρ,
      hNum, evaluated_hook_numerator us ws hw' hJ I c hI]
  have hX : x = originalMap B.schur / originalMap U.schur ^ 2 := by
    change ψ (u : p.RegularRing) = _
    rw [hu, map_mul, map_pow, map_unit_inverse, hf]
    dsimp only [ψ]
    rw [p.regularEmbedding_polynomial, p.regularEmbedding_polynomial, div_eq_mul_inv, inv_pow]
  have hTemp : ψ (templateValue I c (b - v) u w) = templateValue I c (b - v) us ws :=
    map_template ψ.toRatAlgHom I c (b - v) u w
  change ψ _ = _
  simp only [map_sub, map_mul, map_pow, map_unit_inverse, hf, hTemp, ← hId, hX]
  unfold DeterminantImport.determinantDefect
  simp only [ψ, p.regularEmbedding_polynomial, div_eq_mul_inv, inv_pow]
  rw [show fractionRatAlgebra = (DivisionRing.toRatAlgebra : Algebra ℚ actualField) from
    Subsingleton.elim _ _]

/-- An actual narrow source probe matches the window residue. The full-corner
transfer first supplies a positive-order defect; only its constant term is
then evaluated using the shorter shared-window identity. -/
theorem narrow_probe_detector {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n k m t : ℕ} (U : Profile (n + 1))
    (W : Profile k) (A : Profile m) (B : Profile t) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hm : 2 ≤ span V)
    (hRibbon : diagramInterior V = ∅) (t₀ : ℤ × ℤ)
    (hLanding : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (window : DeterminantImport.OrdinaryWindow U W A B (U.xi 0 - ω.width))
    (hStep : window.step = overlapStep U V ω)
    {b v δ : ℕ} (hv : 0 < v) (hvb : v ≤ b)
    (hUspan : span U.cells = b * δ) (hWidth : ω.width = v * δ)
    (L F G : Lambda) (hG : G ≠ 0)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b)
    (hKW : cellSchur (diagramInterior W.cells) W.isSkew_cells.interior = L ^ v)
    (hHat : ω.normalB hω = L ^ v) (hΘ : ω.normalTheta hω = (ω.normalB hω) ^ 2)
    {r : ℕ} (hr : 0 < r) (hOrder : primeOrder (cellSchur D hD.1) L = r)
    (hMax : ∀ C ∈ edgeComponents (diagramInterior U.cells), span C ≤ (p.top : ℕ))
    (hCross :
      let S := ω.compose (horizontalRow (b + 1))
      let hS := hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
      let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * algebraMap Lambda (FractionRing Lambda) (cellSchur S hS.1) =
        algebraMap Lambda (FractionRing Lambda) (cellSchur (diagramInterior S) hS.1.interior) *
          normalizedRowEval β K F) :
    let u := p.residueMap B.schur / p.residueMap U.schur ^ 2
    let residual := p.residueMap U.schur ^ v / p.residueMap W.schur ^ b
    Transcendental ℚ u ∧
      ∃ P : ProbeDetectorAt u residual (b - v),
        P.J = (b + 1) * span V - v ∧
        P.h = (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal} ∧
        P.z = (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical} ∧
        ((emptyMarkH U.cells).modifiedCompositionMap
            (emptyMarkH_isLegal U.isConnectedSkew_cells) P.Q =
          ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩) ∧
        ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order
          (p.originalDeterminantDefect U A B v b
            (canonicalDetector P.Q P.h P.z).num (canonicalDetector P.Q P.h P.z).denom) := by
  let R := p.regularResidue
  let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
  let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
  let J := (b + 1) * span V - v
  let u₀ := p.residueMap B.schur / p.residueMap U.schur ^ 2
  have hb : 0 < b := hv.trans_le hvb
  have hUCount : 0 < originalSelectedCount (hD := hD) U := by
    rw [originalSelectedCount_eq_primeOrder]
    change 0 < primeOrder (cellSchur D hD.1)
      (betaDet (fun j : Fin (n + 1) => U.xi j.succ) (fun j => U.zeta j.castSucc))
    rw [U.minorDet_eq_interiorSchur, hK, primeOrder_pow (irreducible_cellSchur hD).prime, hOrder]
    exact Nat.mul_pos hb hr
  have hWCount : 0 < originalSelectedCount (hD := hD) W := by
    rw [originalSelectedCount_eq_primeOrder]
    change 0 < primeOrder (cellSchur D hD.1)
      (betaDet (fun j : Fin k => W.xi j.succ) (fun j => W.zeta j.castSucc))
    rw [W.minorDet_eq_interiorSchur, hKW, primeOrder_pow (irreducible_cellSchur hD).prime, hOrder]
    exact Nat.mul_pos hv hr
  have hTrans : Transcendental ℚ u₀ :=
    p.originalHorizontalClosure_residue_transcendental U B window.horizontalShift
      window.horizontal hUCount hMax
  have hsz : h + z + (b - v) + 1 = J := by
    have ht : h + z = (b + 1) * (span V - 1) := by
      dsimp only [h, z]
      rw [← Nat.mul_add, outer_edge_counts_add]
    rw [ht, Nat.mul_sub, Nat.mul_one]
    have hm' := Nat.le_mul_of_pos_right (b + 1) (by omega : 0 < span V)
    dsimp [J]
    omega
  have hδ : 0 < δ :=
    Nat.pos_of_ne_zero fun e => by
      have hpos : 0 < span U.cells := card_pos.mpr (U.isConnectedSkew_cells.2.1.image content)
      simp [hUspan, e] at hpos
  have hωw : (0 : ℤ) < ω.width := by
    exact_mod_cast (show 0 < ω.width by rw [hWidth]; exact Nat.mul_pos hv hδ)
  have hShared := p.originalWindow_residue_cross_identity U W A (U.xi 0 - ω.width)
    window.step window.overlapShift window.windowShift (by omega) (by omega)
    window.step_content window.complete window.first window.overlap hWCount
  have hA : U.cells ∪ translate (overlapStep U V ω) U.cells =
      translate window.overlapShift A.cells := hStep ▸ window.overlap
  obtain ⟨_, Q, hQ, hImage, hPrec⟩ := narrow_hook_precision p U A B hω hV hm hRibbon t₀
    window.overlapShift window.horizontalShift hLanding hw hLo hHi hA window.horizontal
    hv hvb hUspan hWidth L F G hG hK hHat hΘ hr hOrder hCross
  have hJ : 0 < J := by omega
  obtain ⟨c, hNum⟩ := exists_hook_numerator hJ z (probeSpecialization Q)
    (specialization_degree hJ hQ)
  let I := hookLabels J z
  have hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J := fun _ hl =>
    mem_hookLabels.mp hl
  have hAdmit : probeSpecialization Q = probeSpecialization (hookTemplate J z I c hI) := by
    rw [specialization_hookTemplate]; exact hNum
  obtain ⟨_, f, u, w, hf, hu, hw', hPrec'⟩ := hPrec I c hI hAdmit
  let fr := Units.map R.toMonoidHom f
  let ur := Units.map R.toMonoidHom u
  let wr := Units.map R.toMonoidHom w
  have hfR : (fr : OtherField p.top) = p.residueMap U.schur := by
    change R (f : p.RegularRing) = _
    rw [hf, p.regularResidue_polynomial]
  have huR : (ur : OtherField p.top) = u₀ := by
    change R (u : p.RegularRing) = _
    rw [hu, map_mul, map_pow, map_unit_inverse, hf, p.regularResidue_polynomial,
      p.regularResidue_polynomial]
    simp only [u₀, div_eq_mul_inv, inv_pow]
  have hwR : (wr : OtherField p.top) = 1 - (ur : OtherField p.top) := by
    change R (w : p.RegularRing) = 1 - R (u : p.RegularRing)
    rw [hw', map_sub, map_one]
  have hMatch := PowerSeries.coeff_of_lt_order 0 (lt_of_le_of_lt (by positivity) hPrec')
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, p.normalSeries_constant_apply] at hMatch
  have hTemplate :
      R (templateValue I c (b - v) u w) = templateValue I c (b - v) ur wr :=
    map_template R.toRatAlgHom I c (b - v) u w
  have hF : p.residueMap U.schur ≠ 0 := hfR ▸ fr.ne_zero
  have hW : p.residueMap W.schur ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hShared
    exact pow_ne_zero 2 hF hShared.symm
  have hWin : p.residueMap A.schur * (p.residueMap U.schur)⁻¹ ^ 2 =
      (p.residueMap W.schur)⁻¹ := by
    field_simp [hF, hW]
    exact hShared
  have hRead : templateValue I c (b - v) ur wr =
      p.residueMap U.schur ^ v / p.residueMap W.schur ^ b := by
    change R _ = 0 at hMatch
    simp only [map_sub, map_mul, map_pow, map_unit_inverse, hf, hTemplate] at hMatch
    change (p.regularResidue (algebraMap Lambda p.RegularRing U.schur)) ^ v *
      (p.regularResidue (algebraMap Lambda p.RegularRing A.schur) *
        (p.regularResidue (algebraMap Lambda p.RegularRing U.schur))⁻¹ ^ 2) ^ b -
      templateValue I c (b - v) ur wr = 0 at hMatch
    simp only [p.regularResidue_polynomial, hWin] at hMatch
    simpa only [div_eq_mul_inv, inv_pow] using (sub_eq_zero.mp hMatch).symm
  have hRatio : Polynomial.aeval u₀ (probeSpecialization Q) /
      Polynomial.aeval u₀ (detectorDenominator h z) =
      p.residueMap U.schur ^ v / p.residueMap W.schur ^ b := by
    rw [← huR, hNum, evaluated_hook_numerator ur wr hwR hsz I c hI]
    exact hRead
  refine ⟨hTrans, ⟨Q, J, h, z, hQ, hsz, hRatio⟩, rfl, rfl, rfl, ?_, ?_⟩
  · exact (FaithfulSMul.algebraMap_injective Lambda p.RegularRing) hImage
  · simpa only [template_normal_detector p U A B f u w hf hu hw' hsz Q I c hI hNum
      (canonicalDetector Q h z) rfl] using hPrec'


/-- The literal union of consecutive copies, using their original displacements. -/
noncomputable def chainBand (U : Diagram) (o : ℕ → ℤ × ℤ) (i j : ℕ) : Diagram :=
  (Icc i j).biUnion fun k => translate (o k) U

/-- Adjacent literal agreement gives restriction to any subchain interval,
including when more than two copies meet. A point in an omitted copy moves
through the intervening equal windows to the nearest retained copy. -/
theorem literal_chain_restriction (U : Diagram) (o : ℕ → ℤ × ℤ) (q : ℤ)
    (N i j : ℕ) (hij : i ≤ j) (hj : j ≤ N)
    (hU : ∀ x ∈ U, 0 ≤ content x ∧ content x < q)
    (hMono : ∀ a b : ℕ, a ≤ b → b ≤ N → content (o a) ≤ content (o b))
    (hJoint : ∀ a < N,
      (translate (o a) U).filter (fun x => content (o (a + 1)) ≤ content x) =
        (translate (o (a + 1)) U).filter (fun x => content x < content (o a) + q)) :
    chainBand U o i j = (chainBand U o 0 N).filter
      (fun x => content (o i) ≤ content x ∧ content x < content (o j) + q) := by
  have hbound (k : ℕ) (x : ℤ × ℤ) (hx : x ∈ translate (o k) U) :
      content (o k) ≤ content x ∧ content x < content (o k) + q := by
    have hh := hU _ (mem_translate.mp hx)
    rw [CornerGluing.MarkedInner.content_sub] at hh
    omega
  ext x
  simp only [chainBand, mem_filter, mem_biUnion, mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨k, ⟨hik, hkj⟩, hx⟩
    have hk := hkj.trans hj
    have hb := hbound k x hx
    have he := hMono k j hkj hj
    exact ⟨⟨k, hk, hx⟩, (hMono i k hik hk).trans hb.1, by omega⟩
  · rintro ⟨⟨k, hk, hx⟩, hlo, hhi⟩
    by_cases hki : k < i
    · have hForward (s : ℕ) : k + s ≤ i → x ∈ translate (o (k + s)) U := by
        induction s with
        | zero => simpa using (fun _ : k + 0 ≤ i => hx)
        | succ s ih =>
          intro hs
          have hs' : k + s + 1 ≤ i := by omega
          have hlow := (hMono (k + s + 1) i hs' (hij.trans hj)).trans hlo
          have hh : x ∈ (translate (o (k + s)) U).filter
              (fun x => content (o (k + s + 1)) ≤ content x) :=
            mem_filter.mpr ⟨ih (by omega), hlow⟩
          rw [hJoint (k + s) (by omega)] at hh
          exact (mem_filter.mp hh).1
      have he : k + (i - k) = i := Nat.add_sub_of_le hki.le
      refine ⟨i, ⟨le_rfl, hij⟩, ?_⟩
      simpa only [he] using hForward (i - k) (by rw [he])
    · by_cases hjk : j < k
      · have hBackward (s : ℕ) :
            j + s ≤ N → x ∈ translate (o (j + s)) U → x ∈ translate (o j) U := by
          induction s with
          | zero => simp
          | succ s ih =>
            intro hs hx'
            have hhigh := hMono j (j + s) (Nat.le_add_right j s) (by omega)
            have hm : x ∈ (translate (o (j + s + 1)) U).filter
                (fun x => content x < content (o (j + s)) + q) :=
              mem_filter.mpr ⟨hx', by omega⟩
            rw [← hJoint (j + s) (by omega)] at hm
            exact ih (by omega) (mem_filter.mp hm).1
        have he : j + (k - j) = k := Nat.add_sub_of_le hjk.le
        exact ⟨j, ⟨hij, le_rfl⟩, hBackward (k - j) (he.symm ▸ hk) (he.symm ▸ hx)⟩
      · exact ⟨k, ⟨by omega, by omega⟩, hx⟩

/-- A chain of actual connected prefix and edge bands gives the full-corner
congruence. The four literal restrictions at each splice produce the
determinant frames; there is no nonadjacent-disjointness assumption here. -/
theorem literal_banded_chain_transfer {D X : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n : ℕ} (U : Profile (n + 1))
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (P E : ℕ → Σ k : ℕ, Profile k) (N : ℕ)
    (a₀ aN : ℤ × ℤ) (h₀ : (P 0).2.cells = translate a₀ U.cells)
    (hX : IsConnectedSkew X) (hFinal : X = translate aN (P N).2.cells)
    (hBands : ∀ j < N,
      let L := (P j).2
      let R := (E j).2
      let F := (P (j + 1)).2
      ∃ (q : ℤ) (xL xR yL yR : ℤ × ℤ),
        0 ≤ q ∧ q < L.xi 0 ∧ L.xi 0 ≤ F.xi 0 ∧ U.xi 0 = L.xi 0 - q ∧
        L.cells = translate xL (F.cells.filter fun x => 0 ≤ content x ∧ content x < L.xi 0) ∧
        R.cells = translate xR (F.cells.filter fun x => q ≤ content x ∧ content x < F.xi 0) ∧
        U.cells = translate yL (L.cells.filter fun x => q ≤ content x ∧ content x < L.xi 0) ∧
        U.cells = translate yR (R.cells.filter fun x => 0 ≤ content x ∧ content x < U.xi 0)) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ f : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        φ (cellSchur X hX.1) - (f : p.RegularRing) ^ (N + 1) *
          ∏ j ∈ range N, (φ (E j).2.schur * (↑f⁻¹ : p.RegularRing) ^ 2) := by
  have hStart : (P 0).2.schur = U.schur := by
    rw [← cellSchur_cells (P 0).2]
    exact cellSchur_eq_profile (P 0).2.isConnectedSkew_cells U a₀ h₀
  have hFrames (j : ℕ) (hj : j < N) :
      OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2 := by
    obtain ⟨q, xL, xR, yL, yR, hq, hql, hLf, hU, hFL, hFR, hUL, hUR⟩ := hBands j hj
    exact opposite_frame_of_literal_bands U (P j).2 (E j).2 (P (j + 1)).2
      q xL xR yL yR hq hql hLf hU hFL hFR hUL hUR
  rw [cellSchur_eq_profile hX (P N).2 aN hFinal]
  exact localized_chain_transfer p U hPrime P E N hStart hFrames

private theorem chainBand_extrema {n : ℕ} (U : Profile n) (o : ℕ → ℤ × ℤ)
    {i j N : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (hm : ∀ a b : ℕ, a ≤ b → b ≤ N → content (o a) ≤ content (o b)) :
    minContent (chainBand U.cells o i j) = content (o i) ∧
      maxContent (chainBand U.cells o i j) + 1 = content (o j) + U.xi 0 := by
  have hc (t : ℕ) (x : ℤ × ℤ) (hx : x ∈ translate (o t) U.cells) :
      content (o t) ≤ content x ∧ content x < content (o t) + U.xi 0 := by
    have h := U.content_bounds_cells (mem_translate.mp hx)
    rw [CornerGluing.MarkedInner.content_sub] at h
    omega
  constructor
  · apply minContent_eq_of
    · have hsw : sw U.cells + o i ∈ translate (o i) U.cells :=
        mem_translate.mpr (by
          simpa only [add_sub_cancel_right] using (sw_mem U.isConnectedSkew_cells.2.1))
      have he := content_mem_contents (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨le_rfl, hij⟩, hsw⟩ :
        sw U.cells + o i ∈ chainBand U.cells o i j)
      rwa [content_add, content_sw U.isConnectedSkew_cells.2.1, U.minContent_cells, zero_add] at he
    · intro a ha
      obtain ⟨r, hr⟩ := mem_contents_iff.mp ha
      obtain ⟨t, ht, hmem⟩ := mem_biUnion.mp hr
      have ht' := mem_Icc.mp ht
      have he := (hm i t ht'.1 (ht'.2.trans hj)).trans (hc t _ hmem).1
      rwa [content_mk_add] at he
  · have hTop : maxContent (chainBand U.cells o i j) = content (o j) + U.xi 0 - 1 := by
      apply maxContent_eq_of
      · have hne : ne U.cells + o j ∈ translate (o j) U.cells :=
          mem_translate.mpr (by
            simpa only [add_sub_cancel_right] using (ne_mem U.isConnectedSkew_cells.2.1))
        have he := content_mem_contents (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hij, le_rfl⟩, hne⟩ :
          ne U.cells + o j ∈ chainBand U.cells o i j)
        rw [content_add, content_ne U.isConnectedSkew_cells.2.1, U.maxContent_cells] at he
        rw [show content (o j) + U.xi 0 - 1 = U.xi 0 - 1 + content (o j) by omega]
        exact he
      · intro a ha
        obtain ⟨r, hr⟩ := mem_contents_iff.mp ha
        obtain ⟨t, ht, hmem⟩ := mem_biUnion.mp hr
        have he := (hc t _ hmem).2
        rw [content_mk_add] at he
        have h := hm t j (mem_Icc.mp ht).2 hj
        omega
    omega

private theorem normalized_chain_cut (F G : Diagram) (a b : ℤ × ℤ) (l r : ℤ)
    (h : translate b G = (translate a F).filter
      (fun x => content a + l ≤ content x ∧ content x < content a + r)) :
    G = translate (a - b) (F.filter fun x => l ≤ content x ∧ content x < r) := by
  have he : (translate a F).filter
      (fun x => content a + l ≤ content x ∧ content x < content a + r) =
      translate a (F.filter fun x => l ≤ content x ∧ content x < r) := by
    ext x
    rw [mem_filter, mem_translate, mem_translate, mem_filter, CornerGluing.MarkedInner.content_sub]
    exact and_congr_right fun _ => by omega
  rw [he] at h
  have h' := congrArg (CornerGluing.translate (-b)) h
  rw [translate_translate, neg_add_cancel, translate_zero, translate_translate] at h'
  simpa only [sub_eq_add_neg, add_comm (-b) a] using h'

/-- The literal chain part of `thm:chain-transfer`. Connected prefixes and
adjacent pairs are normalized internally. Adjacent agreements suffice even
when two consecutive overlap windows intersect. -/
theorem literal_chain_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n : ℕ} (U : Profile (n + 1)) (o : ℕ → ℤ × ℤ) (N : ℕ)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (hm : ∀ a b : ℕ, a ≤ b → b ≤ N → content (o a) ≤ content (o b))
    (hJoint : ∀ a < N,
      (translate (o a) U.cells).filter (fun x => content (o (a + 1)) ≤ content x) =
        (translate (o (a + 1)) U.cells).filter
          (fun x => content x < content (o a) + U.xi 0))
    (hP : ∀ j ≤ N, IsConnectedSkew (chainBand U.cells o 0 j))
    (hE : ∀ j < N, IsConnectedSkew (chainBand U.cells o j (j + 1))) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ E : ℕ → Σ k : ℕ, Profile k,
      (∀ j < N, ∃ t, chainBand U.cells o j (j + 1) = translate t (E j).2.cells) ∧
      ∃ f : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
        φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
          φ (cellSchur (chainBand U.cells o 0 N) (hP N le_rfl).1) -
            (f : p.RegularRing) ^ (N + 1) *
              ∏ j ∈ range N, (φ (E j).2.schur * (↑f⁻¹ : p.RegularRing) ^ 2) := by
  let P (j : ℕ) : Σ k : ℕ, Profile k :=
    if hj : j ≤ N then diagramProfile _ (hP j hj) else ⟨n + 1, U⟩
  let E (j : ℕ) : Σ k : ℕ, Profile k :=
    if hj : j < N then diagramProfile _ (hE j hj) else ⟨n + 1, U⟩
  have hP' (j : ℕ) (hj : j ≤ N) :
      ∃ t, chainBand U.cells o 0 j = translate t (P j).2.cells := by
    dsimp only [P]
    rw [dite_eq_left hj]
    exact diagramProfile_spec _ (hP j hj)
  have hE' (j : ℕ) (hj : j < N) :
      ∃ t, chainBand U.cells o j (j + 1) = translate t (E j).2.cells := by
    dsimp only [E]
    rw [dite_eq_left hj]
    exact diagramProfile_spec _ (hE j hj)
  have hSub (a b i j : ℕ) (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) (hb : b ≤ N) :
      chainBand U.cells o i j = (chainBand U.cells o a b).filter
        (fun x => content (o i) ≤ content x ∧ content x < content (o j) + U.xi 0) := by
    have hc := literal_chain_restriction U.cells o (U.xi 0) N
    have h₁ := hc i j hij (hjb.trans hb) (fun _ x => U.content_bounds_cells x) hm hJoint
    have h₂ := hc a b (hai.trans (hij.trans hjb)) hb
      (fun _ x => U.content_bounds_cells x) hm hJoint
    rw [h₁, h₂]
    ext x
    simp only [mem_filter]
    have hLow := hm a i hai (hij.trans (hjb.trans hb))
    have hHigh := hm j b hjb hb
    exact ⟨fun ⟨hx, hx₁, hx₂⟩ => ⟨⟨hx, by omega, by omega⟩, hx₁, hx₂⟩,
      fun ⟨hx, hx₁, hx₂⟩ => ⟨hx.1, hx₁, hx₂⟩⟩
  have hEnds {k : ℕ} (F : Profile k) (x : ℤ × ℤ) {a b : ℕ}
      (hab : a ≤ b) (hb : b ≤ N) (he : chainBand U.cells o a b = translate x F.cells) :
      content x = content (o a) ∧ content x + F.xi 0 = content (o b) + U.xi 0 := by
    have h := chainBand_extrema U o hab hb hm
    rw [he, minContent_translate F.isConnectedSkew_cells.2.1,
      maxContent_translate F.isConnectedSkew_cells.2.1, F.minContent_cells, F.maxContent_cells] at h
    constructor <;> omega
  obtain ⟨a₀, ha₀⟩ := hP' 0 (Nat.zero_le N)
  obtain ⟨aN, haN⟩ := hP' N le_rfl
  have hzero : (P 0).2.cells = translate (o 0 - a₀) U.cells := by
    have he := congrArg (CornerGluing.translate (-a₀)) ha₀
    rw [chainBand, Icc_self, singleton_biUnion, translate_translate, translate_translate,
      neg_add_cancel, translate_zero] at he
    simpa only [sub_eq_add_neg, add_comm (-a₀) (o 0)] using he.symm
  refine ⟨E, hE', literal_banded_chain_transfer p U hPrime P E N _ aN hzero (hP N le_rfl) haN ?_⟩
  intro j hj
  obtain ⟨xL, hL⟩ := hP' j hj.le
  obtain ⟨xR, hR⟩ := hE' j hj
  obtain ⟨xF, hF⟩ := hP' (j + 1) hj
  let L := (P j).2
  let R := (E j).2
  let F := (P (j + 1)).2
  obtain ⟨hl₀, hl₁⟩ := hEnds L xL (Nat.zero_le j) hj.le hL
  obtain ⟨hr₀, _⟩ := hEnds R xR (Nat.le_succ j) hj hR
  obtain ⟨hf₀, hf₁⟩ := hEnds F xF (Nat.zero_le _) hj hF
  change content xF + F.xi 0 = content (o (j + 1)) + U.xi 0 at hf₁
  let q := content (o j) - content (o 0)
  have hq : 0 ≤ q := sub_nonneg.mpr (hm 0 j (Nat.zero_le j) hj.le)
  have hU : U.xi 0 = L.xi 0 - q := by dsimp [q]; omega
  have hqL : q < L.xi 0 := by
    have hpos := U.xi_pos 0
    omega
  have hLL : L.xi 0 ≤ F.xi 0 := by
    have h := hm j (j + 1) (Nat.le_succ j) hj
    omega
  have hFL := hSub 0 (j + 1) 0 j le_rfl (Nat.zero_le j) (Nat.le_succ j) hj
  have hFR := hSub 0 (j + 1) j (j + 1) (Nat.zero_le j) (Nat.le_succ j) le_rfl hj
  have hUL := hSub 0 j j j (Nat.zero_le j) le_rfl le_rfl hj.le
  have hUR := hSub j (j + 1) j j le_rfl le_rfl (Nat.le_succ j) hj
  have hsingle : chainBand U.cells o j j = translate (o j) U.cells := by
    rw [chainBand, Icc_self, singleton_biUnion]
  rw [hL, hF, ← hl₁, ← hf₀] at hFL
  rw [hR, hF, ← hf₁] at hFR
  rw [hsingle, hL, ← hl₁] at hUL
  rw [hsingle, hR, ← hr₀] at hUR
  have hFq : content (o j) = content xF + q := by dsimp [q]; omega
  have hLq : content (o j) = content xL + q := by dsimp [q]; omega
  refine ⟨q, xF - xL, xF - xR, xL - o j, xR - o j, hq, hqL, hLL, hU, ?_, ?_, ?_, ?_⟩
  · apply normalized_chain_cut F.cells L.cells xF xL 0 (L.xi 0)
    simpa only [add_zero, show content xL = content xF by omega] using hFL
  · apply normalized_chain_cut F.cells R.cells xF xR q (F.xi 0)
    rwa [hFq] at hFR
  · apply normalized_chain_cut L.cells U.cells xL (o j) q (L.xi 0)
    rwa [hLq] at hUL
  · apply normalized_chain_cut R.cells U.cells xR (o j) 0 (U.xi 0)
    simpa only [add_zero] using hUR

private theorem chain_endpoint_inherits {X C : Diagram} {l r k : ℤ}
    (hBand : C = X.filter fun x => l ≤ content x ∧ content x < r)
    (hk : l ≤ k ∧ k < r) (h : diagLo C k = diagHi C k) :
    diagLo X k = diagHi X k := by
  have hRows : diagRows C k = diagRows X k := by
    ext i
    rw [mem_diagRows, hBand, mem_filter, mem_diagRows, content_mk_add]
    simp only [hk.1, hk.2, and_self, and_true]
  unfold diagLo diagHi at *
  simpa only [hRows] using h

/-- Connectedness of all consecutive subchains follows from connectedness of
the whole union and equality of adjacent overlap bands. No restriction on the
number of copies meeting one diagonal is required. -/
theorem literal_chain_subchain_connected {n : ℕ} (U : Profile n)
    (o : ℕ → ℤ × ℤ) (N i j : ℕ) (hij : i ≤ j) (hj : j ≤ N)
    (hm : ∀ a b : ℕ, a ≤ b → b ≤ N → content (o a) ≤ content (o b))
    (hJoint : ∀ a < N,
      (translate (o a) U.cells).filter (fun x => content (o (a + 1)) ≤ content x) =
        (translate (o (a + 1)) U.cells).filter
          (fun x => content x < content (o a) + U.xi 0))
    (hX : IsConnectedSkew (chainBand U.cells o 0 N)) :
    IsConnectedSkew (chainBand U.cells o i j) := by
  let X := chainBand U.cells o 0 N
  have hl (a b : ℕ) (ha : a ≤ b) (hb : b ≤ N) :
      chainBand U.cells o a b = X.filter
        (fun x => content (o a) ≤ content x ∧ content x < content (o b) + U.xi 0) :=
    literal_chain_restriction U.cells o (U.xi 0) N a b ha hb
      (fun _ hx => U.content_bounds_cells hx) hm hJoint
  have hSingle (a : ℕ) (ha : a ≤ N) :
      translate (o a) U.cells = X.filter
        (fun x => content (o a) ≤ content x ∧ content x < content (o a) + U.xi 0) := by
    simpa only [chainBand, Icc_self, singleton_biUnion] using hl a a le_rfl ha
  have hPos : 0 < U.xi 0 := U.xi_pos 0
  have endpoint (a : ℕ) (ha : a ≤ N) :
      diagLo X (content (o a)) = diagHi X (content (o a)) ∧
      diagLo X (content (o a) + U.xi 0 - 1) =
        diagHi X (content (o a) + U.xi 0 - 1) := by
    let C := translate (o a) U.cells
    have hConn : IsConnectedSkew C :=
      isConnectedSkew_translate (o a) U.isConnectedSkew_cells
    have hShape := isConnectedSkew_iff_diagonal.mp hConn
    have hMin : minContent C = content (o a) := by
      rw [minContent_translate U.isConnectedSkew_cells.2.1, U.minContent_cells, zero_add]
    have hMax : maxContent C = content (o a) + U.xi 0 - 1 := by
      rw [maxContent_translate U.isConnectedSkew_cells.2.1, U.maxContent_cells]
      ring
    have h₀ := hShape.2.2.2.2 _ (minContent_mem hConn.2.1)
      (Or.inl (fun hh => by have he := minContent_le hh; omega))
    have h₁ := hShape.2.2.2.2 _ (maxContent_mem hConn.2.1)
      (Or.inr (fun hh => by have he := le_maxContent hh; omega))
    rw [hMin] at h₀
    rw [hMax] at h₁
    exact ⟨chain_endpoint_inherits (hSingle a ha) ⟨le_rfl, by omega⟩ h₀,
      chain_endpoint_inherits (hSingle a ha) ⟨by omega, by omega⟩ h₁⟩
  have hx := chainBand_extrema U o (Nat.zero_le N) le_rfl hm
  have hLow := hm 0 i (Nat.zero_le i) (hij.trans hj)
  have hHigh := hm j N hj le_rfl
  have hSpan := hm i j hij hj
  rw [hl i j hij hj]
  apply connected_band_of_singletons hX
  · exact hx.1.trans_le hLow
  · omega
  · omega
  · exact (endpoint i (hij.trans hj)).1
  · exact (endpoint j hj).2

/-- The first clause applies to a connected literal chain itself; connected
prefixes and connected two-copy edges need not be supplied separately. -/
theorem literal_connected_chain_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n : ℕ} (U : Profile (n + 1)) (o : ℕ → ℤ × ℤ) (N : ℕ)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (hm : ∀ a b : ℕ, a ≤ b → b ≤ N → content (o a) ≤ content (o b))
    (hJoint : ∀ a < N,
      (translate (o a) U.cells).filter (fun x => content (o (a + 1)) ≤ content x) =
        (translate (o (a + 1)) U.cells).filter
          (fun x => content x < content (o a) + U.xi 0))
    (hX : IsConnectedSkew (chainBand U.cells o 0 N)) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ E : ℕ → Σ k : ℕ, Profile k,
      (∀ j < N, ∃ t, chainBand U.cells o j (j + 1) = translate t (E j).2.cells) ∧
      ∃ f : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
        φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
          φ (cellSchur (chainBand U.cells o 0 N) hX.1) -
            (f : p.RegularRing) ^ (N + 1) *
              ∏ j ∈ range N, (φ (E j).2.schur * (↑f⁻¹ : p.RegularRing) ^ 2) :=
  literal_chain_transfer p U o N hPrime hm hJoint
    (fun j hj => literal_chain_subchain_connected U o N 0 j (Nat.zero_le j) hj hm hJoint hX)
    (fun j hj => literal_chain_subchain_connected U o N j (j + 1) (Nat.le_succ j) hj hm hJoint hX)

open SkewCornerDescent (originalVerticalClosure originalVerticalClosure_connected
  empty_closure_schur_complement) in
/-- The edge factors in the literal chain are the actual horizontal, vertical,
and overlap functions. The constructor identifies a translated two-copy board,
not a Schur equality or a congruence. -/
theorem named_literal_chain_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m : ℕ} (U : Profile (n + 1))
    (A : Profile m) (o : ℕ → ℤ × ℤ) (N : ℕ) (e : ℕ → EdgeKind)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (hm : ∀ a b : ℕ, a ≤ b → b ≤ N → content (o a) ≤ content (o b))
    (hJoint : ∀ a < N,
      (translate (o a) U.cells).filter (fun x => content (o (a + 1)) ≤ content x) =
        (translate (o (a + 1)) U.cells).filter
          (fun x => content x < content (o a) + U.xi 0))
    (hX : IsConnectedSkew (chainBand U.cells o 0 N))
    (hEdge : ∀ j < N, ∃ t, chainBand U.cells o j (j + 1) = translate t
      (match e j with
        | .horizontal => originalHorizontalClosure U
        | .vertical => originalVerticalClosure U
        | .overlap => A.cells)) :
    let φ := algebraMap Lambda p.RegularRing
    let H := cellSchur (originalHorizontalClosure U) (originalHorizontalClosure_connected U).1
    ∃ f : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
      let u := φ H * (↑f⁻¹ : p.RegularRing) ^ 2
      let uε := φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        φ (cellSchur (chainBand U.cells o 0 N) hX.1) -
          (f : p.RegularRing) ^ (N + 1) * ∏ j ∈ range N,
            (match e j with
              | .horizontal => u
              | .vertical => 1 - u
              | .overlap => uε) := by
  let φ := algebraMap Lambda p.RegularRing
  let H := cellSchur (originalHorizontalClosure U) (originalHorizontalClosure_connected U).1
  let V := cellSchur (originalVerticalClosure U) (originalVerticalClosure_connected U).1
  obtain ⟨E, hE, f, hf, hTransfer⟩ :=
    literal_connected_chain_transfer p U o N hPrime hm hJoint hX
  refine ⟨f, hf, ?_⟩
  let u := φ H * (↑f⁻¹ : p.RegularRing) ^ 2
  let uε := φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2
  have hV : V = U.schur ^ 2 - H := by
    have he := empty_closure_schur_complement U
    change H + V = U.schur ^ 2 at he
    linear_combination he
  have hV' : φ V * (↑f⁻¹ : p.RegularRing) ^ 2 = 1 - u := by
    have hf' : (f : p.RegularRing) = φ U.schur := hf
    have hInv : (f : p.RegularRing) ^ 2 * (↑f⁻¹ : p.RegularRing) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hV, map_sub, map_pow, ← hf', sub_mul, hInv]
  have hProd : (∏ j ∈ range N, (φ (E j).2.schur * (↑f⁻¹ : p.RegularRing) ^ 2)) =
      ∏ j ∈ range N, (match e j with
        | .horizontal => u
        | .vertical => 1 - u
        | .overlap => uε) := by
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    obtain ⟨s, hs⟩ := hE j hj'
    obtain ⟨t, ht⟩ := hEdge j hj'
    have hc := literal_chain_subchain_connected U o N j (j + 1) (Nat.le_succ j) hj' hm hJoint hX
    have hSchur := cellSchur_eq_profile hc _ s hs
    cases he : e j with
    | horizontal =>
      rw [he] at ht
      have hv := (cellSchur_congr ht hc.1 (isSkew_translate t
        (originalHorizontalClosure_connected U).1)).trans
        (cellSchur_translate _ (originalHorizontalClosure_connected U).1 t)
      exact congrArg (fun q => φ q * (↑f⁻¹ : p.RegularRing) ^ 2) (hSchur.symm.trans hv)
    | vertical =>
      rw [he] at ht
      have hv := (cellSchur_congr ht hc.1 (isSkew_translate t
        (originalVerticalClosure_connected U).1)).trans
        (cellSchur_translate _ (originalVerticalClosure_connected U).1 t)
      rw [← hSchur, hv]
      exact hV'
    | overlap =>
      rw [he] at ht
      exact congrArg (fun q => φ q * (↑f⁻¹ : p.RegularRing) ^ 2)
        (hSchur.symm.trans (cellSchur_eq_profile hc A t ht))
  change _ ∣ _ - _ * (∏ j ∈ range N, (match e j with
    | .horizontal => u
    | .vertical => 1 - u
    | .overlap => uε))
  rw [← hProd]
  exact hTransfer

section FormalAdmission

noncomputable local instance : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

private noncomputable def rationalVariable : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

private noncomputable def rationalComplement : (RatFunc ℚ)ˣ :=
  Units.mk0 (1 - RatFunc.X) (sub_ne_zero.mpr fun h =>
    (show Transcendental ℚ (RatFunc.X : RatFunc ℚ) from RatFunc.transcendental_X)
      (h ▸ isAlgebraic_one))

private theorem rational_complement_val :
    (rationalComplement : RatFunc ℚ) = 1 - (rationalVariable : RatFunc ℚ) := by
  rfl

/-- The manuscript's finite Laurent equality in the rational function field.
It is independent of the corner at which the parent will be localized. -/
noncomputable def rationalHookTemplate (I : Finset ℤ) (c : ℤ → ℚ) (d : ℕ) : RatFunc ℚ :=
  templateValue I c d rationalVariable rationalComplement

theorem formal_admission_iff {J h z d : ℕ} (hJ : h + z + d + 1 = J)
    (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) (ρ : RatFunc ℚ) :
    canonicalDetector (hookTemplate J z I c hI) h z = ρ ↔
      rationalHookTemplate I c d = ρ := by
  have he :
      canonicalDetector (hookTemplate J z I c hI) h z = rationalHookTemplate I c d := by
    have hh := evaluated_hook_numerator rationalVariable rationalComplement
      rational_complement_val hJ I c hI
    change Polynomial.aeval (RatFunc.X : RatFunc ℚ) (hookNumerator J z I c) /
        Polynomial.aeval (RatFunc.X : RatFunc ℚ) (detectorDenominator h z) =
      rationalHookTemplate I c d at hh
    rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at hh
    rw [canonicalDetector, specialization_hookTemplate, RatFunc.mk_eq_div]
    exact hh
  rw [he]

/-- Once a formal Laurent template is admitted, its coefficients on a common
finite support are forced. This asserts uniqueness, not support admission. -/
theorem rational_hook_coefficients_unique (I : Finset ℤ) (c₁ c₂ : ℤ → ℚ) (d : ℕ)
    (he : rationalHookTemplate I c₁ d = rationalHookTemplate I c₂ d) :
    ∀ l ∈ I, c₁ l = c₂ l :=
  template_coefficients_unique I c₁ c₂ d rationalVariable rationalComplement rational_complement_val
    RatFunc.transcendental_X he

private theorem rational_hook_extend {I J : Finset ℤ} (hIJ : I ⊆ J)
    (c : ℤ → ℚ) (d : ℕ) :
    rationalHookTemplate I c d = rationalHookTemplate J (fun l => if l ∈ I then c l else 0) d := by
  unfold rationalHookTemplate templateValue
  calc
    _ = ∑ l ∈ I, algebraMap ℚ (RatFunc ℚ) (if l ∈ I then c l else 0) *
        (↑(rationalVariable ^ ((d : ℤ) - l)) : RatFunc ℚ) *
        (↑(rationalComplement ^ l) : RatFunc ℚ) := by
      exact sum_congr rfl fun l hl => by rw [ite_eq_left hl]
    _ = _ := sum_subset hIJ (fun l _ hl => by simp [hl])

/-- If both actual leg ranges admit the same rational detector, the extended
coefficients agree; a nonzero label is therefore allowed for both ribbons. -/
theorem rational_hook_common_coefficients (I₁ I₂ : Finset ℤ) (c₁ c₂ : ℤ → ℚ) (d : ℕ)
    (he : rationalHookTemplate I₁ c₁ d = rationalHookTemplate I₂ c₂ d) :
    ∀ l ∈ I₁ ∪ I₂, (if l ∈ I₁ then c₁ l else 0) = (if l ∈ I₂ then c₂ l else 0) := by
  apply rational_hook_coefficients_unique (I₁ ∪ I₂) _ _ d
  rw [← rational_hook_extend subset_union_left, ← rational_hook_extend subset_union_right, he]

end FormalAdmission

/-- The admitted parent congruence at any corner prime. Admission is a rational
identity at the indeterminate, so this clause needs no transcendence
assertion at the chosen corner. This is separate from the strict bound. -/
theorem localized_admitted_parent_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m t : ℕ}
    (U : Profile (n + 1)) (A : Profile m) (B : Profile t)
    {V : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) (hV : IsConnectedSkew V)
    (hm : 2 ≤ span V) (hRibbon : diagramInterior V = ∅) (t₀ x y : ℤ × ℤ)
    (hLanding : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (hA : U.cells ∪ translate (overlapStep U V ω) U.cells = translate x A.cells)
    (hB : originalHorizontalClosure U = translate y B.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    {b v : ℕ} (hvb : v ≤ b) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I,
      0 ≤ (↑((b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}) : ℤ) + l ∧
      (↑((b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}) : ℤ) + l <
        (↑((b + 1) * span V - v) : ℤ))
    (ρ : RatFunc ℚ) (hAdmit : rationalHookTemplate I c (b - v) = ρ) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
    let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
    let J := (b + 1) * span V - v
    let H := hookTemplate J z I c hI
    let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
    ∃ f u w : p.RegularRingˣ, ∃ Θ : p.RegularRing,
      (f : p.RegularRing) = φ U.schur ∧
      (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
      (w : p.RegularRing) = 1 - (u : p.RegularRing) ∧
      IsUnit ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) ∧
      p.regularEmbedding Θ = DeterminantImport.determinantDefect U A B v b ρ ∧
      p.normalSeries Θ = p.originalDeterminantDefect U A B v b ρ.num ρ.denom ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        (S - Φ H) -
          ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) * Θ := by
  let φ := algebraMap Lambda p.RegularRing
  let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
  let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
  let J := (b + 1) * span V - v
  let H := hookTemplate J z I c hI
  have hcard : V.card = span V := by
    rw [card_eq_span_add_interior hV.1, hRibbon, card_empty, add_zero]
  have hsz : h + z + (b - v) + 1 = J := by
    have ht₀ : h + z = (b + 1) * (span V - 1) := by
      dsimp only [h, z]
      rw [← Nat.mul_add, outer_edge_counts_add]
    rw [ht₀, Nat.mul_sub, Nat.mul_one]
    have hm' := Nat.le_mul_of_pos_right (b + 1) (by omega : 0 < span V)
    dsimp [J]
    omega
  have hNum : probeSpecialization H = hookNumerator J z I c :=
    specialization_hookTemplate I c hI
  have hρ : canonicalDetector H h z = ρ :=
    (formal_admission_iff hsz I c hI ρ).mpr hAdmit
  obtain ⟨f, u, w, hf, hu, hv, hTransfer⟩ :=
    localized_parent_transfer p U A B hω hV hcard hm t₀ x y hLanding hw hLo hHi hA hB
      hPrime hvb I c hI
  exact ⟨f, u, w, (f : p.RegularRing) ^ v *
    (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b - templateValue I c (b - v) u w,
    hf, hu, hv, ((f.isUnit.pow J).mul (u.isUnit.pow h)).mul (w.isUnit.pow z),
    template_field_detector p U A B f u w hf hu hv hsz H I c hI hNum ρ hρ,
    template_normal_detector p U A B f u w hf hu hv hsz H I c hI hNum ρ hρ, hTransfer⟩

open SquareCapNestedChain (nestedOrigin nested_row_cells nested_origin_order
  nested_adjacent_overlap nestedEdge nested_edge_cells) in
private theorem singleton_probe_chain {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m : ℕ} (U : Profile (n + 1)) (A : Profile m)
    {V : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) (hV : IsConnectedSkew V)
    (hRibbon : diagramInterior V = ∅) (hm : span V = 1) (t x : ℤ × ℤ)
    (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (hA : U.cells ∪ translate (overlapStep U V ω) U.cells = translate x A.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (b : ℕ) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ f : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩) -
          (f : p.RegularRing) ^ (b + 1) * (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b := by
  let o := nestedOrigin U V ω t
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hcard : V.card = span V := by
    rw [card_eq_span_add_interior hV.1, hRibbon, card_empty, add_zero]
  have hm₀ : 0 < span V := by omega
  have hs := span_compose hV hη.1
  have hq : η.period = U.xi 0 := by
    have he : (span U.cells : ℤ) = η.period := hη.span_eq
    rw [← he, U.span_cells_eq_topVar, U.topVar_coe]
  change (span (η.compose V) : ℤ) = (span V : ℤ) * η.period + (η.width : ℤ) at hs
  rw [hq, show (η.width : ℤ) = 0 from hη.width_zero, add_zero] at hs
  have hp : ω.period = (span V : ℤ) * U.xi 0 - ω.width := by
    have he := hω.1.span_eq
    rw [hE, span_translate, hs] at he
    omega
  have hStart := (nested_origin_order U V ω t hm₀ hw hp).monotone
  have hJoin := nested_adjacent_overlap U hω hV hcard hm₀ t hE hw hLo hHi
  have hX := nested_row_cells U hV hcard t hE (Nat.succ_pos b)
  have hIdx : range ((b + 1) * span V) = Icc 0 b := by
    ext j
    simp only [hm, Nat.mul_one, mem_range, mem_Icc, Nat.zero_le, true_and]
    omega
  rw [hIdx] at hX
  change ω.compose (horizontalRow (b + 1)) = chainBand U.cells o 0 b at hX
  have hc := hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
  have hC : IsConnectedSkew (chainBand U.cells o 0 b) := hX ▸ hc
  have hEdge (j : ℕ) (_ : j < b) :
      ∃ a, chainBand U.cells o j (j + 1) = translate a A.cells := by
    have hTag : nestedEdge V j = .overlap := by simp [nestedEdge, hm, Nat.mod_one]
    have he := nested_edge_cells U hV hm₀ ω t j
    dsimp only at he
    rw [hTag] at he
    change translate (o j) U.cells ∪ translate (o (j + 1)) U.cells =
      translate (o j) (U.cells ∪ translate (overlapStep U V ω) U.cells) at he
    have hTwo : Icc j (j + 1) = {j, j + 1} := by
      ext i
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    rw [hA, CornerGluing.translate_translate] at he
    exact ⟨o j + x, by rwa [chainBand, hTwo, biUnion_insert, singleton_biUnion]⟩
  obtain ⟨f, hf, he⟩ := named_literal_chain_transfer p U A o b (fun _ => .overlap)
    hPrime (fun _ _ h _ => hStart h) (fun j _ => hJoin j) hC hEdge
  have hSchur : cellSchur (chainBand U.cells o 0 b) hC.1 =
      ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩ := cellSchur_congr hX.symm hC.1 hc.1
  exact ⟨f, hf, by simpa only [hSchur, prod_const, card_range] using he⟩

open SkewCornerDescent (originalVerticalClosure originalVerticalClosure_connected
  empty_closure_schur_complement) in
private theorem singleton_closure_units {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n t : ℕ} (U : Profile n) (B : Profile t)
    (y : ℤ × ℤ) (hB : originalHorizontalClosure U = translate y B.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (f : p.RegularRingˣ) (hf : (f : p.RegularRing) = algebraMap Lambda p.RegularRing U.schur) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ u w : p.RegularRingˣ, (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
      (w : p.RegularRing) = 1 - (u : p.RegularRing) := by
  let φ := algebraMap Lambda p.RegularRing
  have hs : span D ≤ span U.cells := by
    rw [← polynomialSpan_cellSchur hD]
    apply (polynomialSpan_le_of_dvd (cellSchur_ne_zero _ _) hPrime).trans
    exact (polynomialSpan_cellSchur_le _ U.isSkew_cells.interior).trans
      (card_le_card (image_subset_image (filter_subset _ _)))
  have hn : 0 < span U.cells := card_pos.mpr (U.isConnectedSkew_cells.2.1.image content)
  have hSpan {C : Diagram} (hC : IsConnectedSkew C) (hTwo : span C = 2) :
      span D < span ((emptyMarkH U.cells).compose C) := by
    let η := emptyMarkH U.cells
    have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
    have he := span_compose hC hη.1
    change (span (η.compose C) : ℤ) = (span C : ℤ) * η.period + (η.width : ℤ) at he
    rw [hTwo, ← hη.span_eq, show (η.width : ℤ) = 0 from hη.width_zero, add_zero] at he
    change (span ((emptyMarkH U.cells).compose C) : ℤ) = (2 : ℤ) * span U.cells at he
    omega
  have hUnit {C : Diagram} (hC : IsConnectedSkew C) (hh : span D < span C) :
      IsUnit (φ (cellSchur C hC.1)) := by
    apply IsLocalization.map_units p.RegularRing
      (⟨cellSchur C hC.1, ?_⟩ : p.selectedIdeal.primeCompl)
    change cellSchur C hC.1 ∉ p.selectedIdeal
    rw [p.mem_selectedIdeal]
    apply not_dvd_distinct_component hD hC
    intro he
    have he' := congrArg polynomialSpan he
    rw [polynomialSpan_cellSchur hD, polynomialSpan_cellSchur hC] at he'
    exact (ne_of_lt hh) he'
  have hRow := isConnectedSkew_horizontalRow (by decide : 1 ≤ (2 : ℕ))
  have hH := cellSchur_eq_profile (originalHorizontalClosure_connected U) B y hB
  have hV : cellSchur (originalVerticalClosure U) (originalVerticalClosure_connected U).1 =
      U.schur ^ 2 - B.schur := by
    have he := empty_closure_schur_complement U
    rw [hH] at he
    linear_combination he
  have hu := (hUnit (originalHorizontalClosure_connected U) (hSpan hRow (span_horizontalRow 2))).mul
    ((f⁻¹).isUnit.pow 2)
  rw [hH] at hu
  obtain ⟨u, hu⟩ := hu
  have hCol := isConnectedSkew_antitranspose hRow
  have hColSpan : span (antitranspose (horizontalRow 2)) = 2 := by
    rw [span_antitranspose, span_horizontalRow]
  have hv := (hUnit (originalVerticalClosure_connected U) (hSpan hCol hColSpan)).mul
    ((f⁻¹).isUnit.pow 2)
  have hf' : (f : p.RegularRing) = φ U.schur := hf
  have hfInv : (f : p.RegularRing) ^ 2 * (↑f⁻¹ : p.RegularRing) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hV, map_sub, map_pow, ← hf', sub_mul, hfInv, ← hu] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨u, w, hu, hw⟩

private theorem singleton_parent_rows {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n t : ℕ} (U : Profile n) (B : Profile t)
    (y : ℤ × ℤ) (hB : originalHorizontalClosure U = translate y B.cells)
    (f u : p.RegularRingˣ)
    (hf : (f : p.RegularRing) = algebraMap Lambda p.RegularRing U.schur)
    (hu : (u : p.RegularRing) =
      algebraMap Lambda p.RegularRing B.schur * (↑f⁻¹ : p.RegularRing) ^ 2)
    (j : ℕ+) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
      Φ (X j) - (f : p.RegularRing) ^ (j : ℕ) * (u : p.RegularRing) ^ ((j : ℕ) - 1) := by
  let φ := algebraMap Lambda p.RegularRing
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let k := (j : ℕ) - 1
  have hs : η.rowSchur hη 2 = B.schur :=
    cellSchur_eq_profile (originalHorizontalClosure_connected U) B y hB
  have he := empty_row_generator_congruence (η := η) ⟨hη, rfl⟩ j
  change cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣
    η.rowSchur hη j * (cellSchur U.cells U.isSkew_cells) ^ (2 * k) -
    (cellSchur U.cells U.isSkew_cells) ^ (j : ℕ) * (η.rowSchur hη 2) ^ k at he
  rw [cellSchur_cells, hs] at he
  have h := map_dvd φ he
  simp only [map_sub, map_mul, map_pow] at h
  have hf' : (f : p.RegularRing) = φ U.schur := hf
  rw [← hf'] at h
  have hInv : (f : p.RegularRing) ^ 2 * (↑f⁻¹ : p.RegularRing) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hh := dvd_mul_of_dvd_left h (((↑f⁻¹ : p.RegularRing) ^ 2) ^ k)
  rw [sub_mul, pow_mul (f : p.RegularRing) 2, mul_assoc (φ (η.rowSchur hη j)),
    ← mul_pow, hInv, one_pow, mul_one, mul_assoc, ← mul_pow,
    ← show (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 from hu] at hh
  dsimp only
  rw [AlgHom.comp_apply, RingHom.toRatAlgHom_apply, modifiedCompositionMap,
    MvPolynomial.bind₁_X_right, modifiedGenerator]
  change φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
    φ ((if hW : (∅ : Diagram).Nonempty then _ else 1) ^ ((j : ℕ) - 1) *
      η.rowSchur hη j) - (f : p.RegularRing) ^ (j : ℕ) * (u : p.RegularRing) ^ k
  rw [dite_eq_right Finset.not_nonempty_empty, one_pow, one_mul]
  exact hh

/-- The singleton ribbon has no horizontal or vertical edges. Its actual
probe is the full overlap chain, including when successive windows intersect. -/
theorem localized_singleton_parent_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m t : ℕ}
    (U : Profile (n + 1)) (A : Profile m) (B : Profile t)
    {V : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) (hV : IsConnectedSkew V)
    (hm : span V = 1) (hRibbon : diagramInterior V = ∅) (t₀ x y : ℤ × ℤ)
    (hLanding : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (hA : U.cells ∪ translate (overlapStep U V ω) U.cells = translate x A.cells)
    (hB : originalHorizontalClosure U = translate y B.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    {b v : ℕ} (hvb : v ≤ b) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ l ∧ l < (b + 1 - v : ℕ))
    (ρ : RatFunc ℚ) (hAdmit : rationalHookTemplate I c (b - v) = ρ) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    let J := b + 1 - v
    let H := hookTemplate J 0 I c (fun l hl => by simpa using hI l hl)
    let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
    ∃ f u w : p.RegularRingˣ, ∃ Θ : p.RegularRing,
      (f : p.RegularRing) = φ U.schur ∧
      (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
      (w : p.RegularRing) = 1 - (u : p.RegularRing) ∧
      IsUnit ((f : p.RegularRing) ^ J) ∧
      p.regularEmbedding Θ = DeterminantImport.determinantDefect U A B v b ρ ∧
      p.normalSeries Θ = p.originalDeterminantDefect U A B v b ρ.num ρ.denom ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        (S - Φ H) - (f : p.RegularRing) ^ J * Θ := by
  let φ := algebraMap Lambda p.RegularRing
  let Φ := φ.toRatAlgHom.comp
    ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
  let J := b + 1 - v
  let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
  have hsz : 0 + 0 + (b - v) + 1 = J := by dsimp [J]; omega
  have hLeg (l : ℤ) (hl : l ∈ I) : 0 ≤ (↑(0 : ℕ) : ℤ) + l ∧
      (↑(0 : ℕ) : ℤ) + l < J := by simpa using hI l hl
  let H := hookTemplate J 0 I c hLeg
  obtain ⟨f, hf, hChain⟩ :=
    singleton_probe_chain p U A hω hV hRibbon hm t₀ x hLanding hw hLo hHi hA hPrime b
  obtain ⟨u, w, hu, hw'⟩ := singleton_closure_units p U B y hB hPrime f hf
  have hJV : J + v = b + 1 := by dsimp [J]; omega
  have hChain' : φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
      S - (f : p.RegularRing) ^ (J + v) *
        ((u : p.RegularRing) ^ 0 * (w : p.RegularRing) ^ 0 *
          (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b) := by
    simpa only [hJV, pow_zero, one_mul] using hChain
  have h := hook_parent_transfer _ Φ f u w _ S 0 0 (b - v) J b v I c
    hsz hLeg hw' (singleton_parent_rows p U B y hB f u hf hu) hChain'
  have hNum : probeSpecialization H = hookNumerator J 0 I c := specialization_hookTemplate I c hLeg
  have hρ : canonicalDetector H 0 0 = ρ :=
    (formal_admission_iff hsz I c hLeg ρ).mpr hAdmit
  refine ⟨f, u, w, (f : p.RegularRing) ^ v *
    (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b - templateValue I c (b - v) u w,
    hf, hu, hw', f.isUnit.pow J,
    template_field_detector p U A B f u w hf hu hw' hsz H I c hLeg hNum ρ hρ,
    template_normal_detector p U A B f u w hf hu hw' hsz H I c hLeg hNum ρ hρ, ?_⟩
  simpa only [pow_zero, mul_one] using h

/-- The admitted parent clause for every actual ribbon size. No normal-order
bound is inferred from admission. The congruence uses the original rational
defect in the actual localization, not a defect specified only up to residue. -/
theorem localized_ribbon_parent_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m t : ℕ}
    (U : Profile (n + 1)) (A : Profile m) (B : Profile t)
    {V : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) (hV : IsConnectedSkew V)
    (hRibbon : diagramInterior V = ∅) (t₀ x y : ℤ × ℤ)
    (hLanding : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (hA : U.cells ∪ translate (overlapStep U V ω) U.cells = translate x A.cells)
    (hB : originalHorizontalClosure U = translate y B.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    {b v : ℕ} (hvb : v ≤ b) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I,
      0 ≤ (↑((b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}) : ℤ) + l ∧
      (↑((b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}) : ℤ) + l <
        (↑((b + 1) * span V - v) : ℤ))
    (ρ : RatFunc ℚ) (hAdmit : rationalHookTemplate I c (b - v) = ρ) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
    let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
    let J := (b + 1) * span V - v
    let H := hookTemplate J z I c hI
    let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
    ∃ f u w : p.RegularRingˣ, ∃ Θ : p.RegularRing,
      (f : p.RegularRing) = φ U.schur ∧
      (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
      (w : p.RegularRing) = 1 - (u : p.RegularRing) ∧
      IsUnit ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) ∧
      p.regularEmbedding Θ = DeterminantImport.determinantDefect U A B v b ρ ∧
      p.normalSeries Θ = p.originalDeterminantDefect U A B v b ρ.num ρ.denom ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        (S - Φ H) -
          ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) * Θ := by
  by_cases hm : 2 ≤ span V
  · exact localized_admitted_parent_transfer p U A B hω hV hm hRibbon t₀ x y
      hLanding hw hLo hHi hA hB hPrime hvb I c hI ρ hAdmit
  have hPos : 0 < span V := card_pos.mpr (hV.2.1.image content)
  have hOne : span V = 1 := by omega
  have hh : (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal} = 0 := by
    simp [hOne]
  have hz : (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical} = 0 := by
    simp [hOne]
  have hJ : (b + 1) * span V - v = b + 1 - v := by rw [hOne, Nat.mul_one]
  have hI' : ∀ l ∈ I, 0 ≤ l ∧ l < (b + 1 - v : ℕ) := by
    intro l hl
    simpa only [hz, hJ, Nat.cast_zero, zero_add] using hI l hl
  have h := localized_singleton_parent_transfer p U A B hω hV hOne hRibbon t₀ x y
    hLanding hw hLo hHi hA hB hPrime hvb I c hI' ρ hAdmit
  simpa only [hh, hz, hJ, pow_zero, mul_one] using h

/-- The parent clause directly from the stipulated chain realization. The
source row is the literal union, and only the three edge counts and realized
edge boards are used. Complete marked end bands are needed by a producer of
this realization, not by the transfer itself. -/
theorem localized_parent_transfer_of_chain {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n m t : ℕ}
    (U : Profile (n + 1)) (A : Profile m) (B : Profile t)
    {ω : MarkedInner} (hω : ω.IsLegal)
    (y : ℤ × ℤ) (hB : originalHorizontalClosure U = translate y B.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    {b v h z J : ℕ} (hvb : v ≤ b) (hJ : h + z + (b - v) + 1 = J)
    (o : ℕ → ℤ × ℤ) (e : ℕ → EdgeKind)
    (hm : ∀ i j : ℕ, i ≤ j → j ≤ h + z + b → content (o i) ≤ content (o j))
    (hJoint : ∀ i < h + z + b,
      (translate (o i) U.cells).filter (fun x => content (o (i + 1)) ≤ content x) =
        (translate (o (i + 1)) U.cells).filter
          (fun x => content x < content (o i) + U.xi 0))
    (hX : ω.compose (horizontalRow (b + 1)) = chainBand U.cells o 0 (h + z + b))
    (hEdge : ∀ j < h + z + b, ∃ t₀, chainBand U.cells o j (j + 1) = translate t₀
      (match e j with
        | .horizontal => originalHorizontalClosure U
        | .vertical => SkewCornerDescent.originalVerticalClosure U
        | .overlap => A.cells))
    (hh : #{j ∈ range (h + z + b) | e j = .horizontal} = h)
    (hz : #{j ∈ range (h + z + b) | e j = .vertical} = z)
    (hb : #{j ∈ range (h + z + b) | e j = .overlap} = b)
    (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J)
    (ρ : RatFunc ℚ) (hAdmit : rationalHookTemplate I c (b - v) = ρ) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
    let H := hookTemplate J z I c hI
    ∃ f u w : p.RegularRingˣ, ∃ Θ : p.RegularRing,
      (f : p.RegularRing) = φ U.schur ∧
      (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
      (w : p.RegularRing) = 1 - (u : p.RegularRing) ∧
      IsUnit ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) ∧
      p.regularEmbedding Θ = DeterminantImport.determinantDefect U A B v b ρ ∧
      p.normalSeries Θ = p.originalDeterminantDefect U A B v b ρ.num ρ.denom ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        (S - Φ H) -
          ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) * Θ := by
  let φ := algebraMap Lambda p.RegularRing
  let Φ := φ.toRatAlgHom.comp
    ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
  let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
  let H := hookTemplate J z I c hI
  have hConn := hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
  have hConn' : IsConnectedSkew (chainBand U.cells o 0 (h + z + b)) := hX ▸ hConn
  obtain ⟨f, hf, hChain⟩ :=
    named_literal_chain_transfer p U A o (h + z + b) e hPrime hm hJoint hConn' hEdge
  obtain ⟨u, w, hu, hw⟩ := singleton_closure_units p U B y hB hPrime f hf
  let a := φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2
  have hB' := cellSchur_eq_profile (originalHorizontalClosure_connected U) B y hB
  have hS : cellSchur (chainBand U.cells o 0 (h + z + b)) hConn'.1 =
      ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩ := cellSchur_congr hX.symm hConn'.1 hConn.1
  dsimp only at hChain
  have hu' : (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 := hu
  rw [hB', ← hu', ← hw, hS] at hChain
  have hProd : (∏ j ∈ range (h + z + b), (match e j with
        | .horizontal => (u : p.RegularRing)
        | .vertical => (w : p.RegularRing)
        | .overlap => a)) = (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z * a ^ b := by
    have hTerm (j : ℕ) (_ : j ∈ range (h + z + b)) :
        (match e j with
          | .horizontal => (u : p.RegularRing)
          | .vertical => (w : p.RegularRing)
          | .overlap => a) =
        (if e j = .horizontal then (u : p.RegularRing) else 1) *
          (if e j = .vertical then (w : p.RegularRing) else 1) *
          (if e j = .overlap then a else 1) := by
      cases e j <;> simp
    rw [prod_congr rfl hTerm, prod_mul_distrib, prod_mul_distrib]
    simp only [prod_ite, prod_const, one_pow, mul_one, hh, hz, hb]
  have hLen : h + z + b + 1 = J + v := by omega
  rw [hLen, hProd] at hChain
  have hTransfer := hook_parent_transfer _ Φ f u w a S h z (b - v) J b v I c
    hJ hI hw (singleton_parent_rows p U B y hB f u hf hu) hChain
  have hNum : probeSpecialization H = hookNumerator J z I c := specialization_hookTemplate I c hI
  have hρ : canonicalDetector H h z = ρ := (formal_admission_iff hJ I c hI ρ).mpr hAdmit
  exact ⟨f, u, w, (f : p.RegularRing) ^ v * a ^ b - templateValue I c (b - v) u w,
    hf, hu, hw, ((f.isUnit.pow J).mul (u.isUnit.pow h)).mul (w.isUnit.pow z),
    template_field_detector p U A B f u w hf hu hw hJ H I c hI hNum ρ hρ,
    template_normal_detector p U A B f u w hf hu hw hJ H I c hI hNum ρ hρ, hTransfer⟩

/-- When the hook defect itself vanishes modulo the original corner, its unit
prefactor gives the full `r*b` lower order, not only the strict inequality
against `r*(b-v)`. Admission does not imply the extra vanishing hypothesis. -/
theorem normal_order_ge_full_corner {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) (K : Lambda) {ρ : ℕ}
    (hK : (cellSchur D hD.1) ^ ρ ∣ K)
    (F : p.RegularRing) (hF : IsUnit F) (Δ Θ : p.RegularRing)
    (hΔ : algebraMap Lambda p.RegularRing K ∣ Δ)
    (hTransfer : algebraMap Lambda p.RegularRing K ∣ Δ - F * Θ) :
    (ρ : ℕ∞) ≤ PowerSeries.order (p.normalSeries Θ) := by
  let φ := algebraMap Lambda p.RegularRing
  have hDiv : φ K ∣ F * Θ := by simpa only [sub_sub_cancel] using dvd_sub hΔ hTransfer
  obtain ⟨f, hf⟩ := hF
  rw [← hf] at hDiv
  have h := dvd_mul_of_dvd_left hDiv (↑f⁻¹ : p.RegularRing)
  rw [mul_comm (f : p.RegularRing) Θ, mul_assoc, Units.mul_inv, mul_one] at h
  have hn := map_dvd p.normalSeries ((map_dvd φ hK).trans h)
  have hp : p.normalSeries (φ (cellSchur D hD.1)) = PowerSeries.X := p.normalSeries_prime
  rw [map_pow φ, map_pow p.normalSeries, hp] at hn
  exact PowerSeries.nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hn)

/-- Equality at a transcendental residual argument is sufficient for formal
admission. The right-hand identity is the same rational detector, not just
another rational function with an accidentally equal truncated series. -/
theorem formal_admission_of_residue {K : Type*} [Field K] [Algebra ℚ K]
    (u w : Kˣ) (hw : (w : K) = 1 - (u : K)) (ht : Transcendental ℚ (u : K))
    {J h z d : ℕ} (hJ : h + z + d + 1 = J) (I : Finset ℤ) (c : ℤ → ℚ)
    (hI : ∀ l ∈ I, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) (ρ : RatFunc ℚ)
    (hAdmit : templateValue I c d u w = DeterminantImport.rationalAt (u : K) ρ) :
    canonicalDetector (hookTemplate J z I c hI) h z = ρ := by
  apply detector_eq_of_residue ht (detectorDenominator_ne_zero _ _)
  rw [specialization_hookTemplate, evaluated_hook_numerator u w hw hJ I c hI]
  exact hAdmit

/-- The shared-window bridge retains the entire corner of the common window.
Its modulus is the window's cofactor, not that of the original inner. -/
theorem window_corner_cross {n k m t : ℕ} (U : Profile n) (W : Profile k)
    (A : Profile m) (B : Profile t) {s : ℤ}
    (window : DeterminantImport.OrdinaryWindow U W A B s)
    (hs : 0 ≤ s) (hst : s < U.xi 0) (hk : 0 < k) :
    cellSchur (diagramInterior W.cells) W.isSkew_cells.interior ∣
      A.schur * W.schur - U.schur ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨_, h₁, h₂, _, _⟩ := originalAmalgamation_row_alignment U W A s
    window.step window.overlapShift window.windowShift hs hst
    window.step_content window.complete window.first window.overlap
  have h := originalWindow_frame_cross_difference_dvd U (n - (j + 1)) j W A s
    window.step window.overlapShift window.windowShift hs hst window.step_content
    window.complete window.first window.overlap (by omega) (by omega)
  change betaDet (fun i : Fin (j + 1) => W.xi i.succ) (fun i => W.zeta i.castSucc) ∣ _ at h
  rwa [W.minorDet_eq_interiorSchur] at h

/-- The shorter overlap congruence as an equality modulo the full window corner
in the actual localization. This result does not substitute that modulus for the
original inner corner in the parent transfer. -/
theorem localized_window_overlap {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n k m t : ℕ} (U : Profile n) (W : Profile k)
    (A : Profile m) (B : Profile t) {s : ℤ}
    (window : DeterminantImport.OrdinaryWindow U W A B s)
    (hs : 0 ≤ s) (hst : s < U.xi 0) (hk : 0 < k)
    (f g : p.RegularRingˣ)
    (hf : (f : p.RegularRing) = algebraMap Lambda p.RegularRing U.schur)
    (hg : (g : p.RegularRing) = algebraMap Lambda p.RegularRing W.schur) :
    let φ := algebraMap Lambda p.RegularRing
    φ (cellSchur (diagramInterior W.cells) W.isSkew_cells.interior) ∣
      φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2 - (↑g⁻¹ : p.RegularRing) := by
  let φ := algebraMap Lambda p.RegularRing
  have h := map_dvd φ (window_corner_cross U W A B window hs hst hk)
  simp only [map_sub, map_mul, map_pow] at h
  have hf' : (f : p.RegularRing) = φ U.schur := hf
  have hg' : (g : p.RegularRing) = φ W.schur := hg
  rw [← hf', ← hg'] at h
  have hh := dvd_mul_of_dvd_left h (((↑f⁻¹ : p.RegularRing) ^ 2) * (↑g⁻¹ : p.RegularRing))
  have he :
      (φ A.schur * (g : p.RegularRing) - (f : p.RegularRing) ^ 2) *
          (((↑f⁻¹ : p.RegularRing) ^ 2) * (↑g⁻¹ : p.RegularRing)) =
        φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2 - (↑g⁻¹ : p.RegularRing) := by
    rw [sub_mul]
    have hfInv : (f : p.RegularRing) ^ 2 * (↑f⁻¹ : p.RegularRing) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc
      _ = (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) * ((g : p.RegularRing) * ↑g⁻¹) -
          ((f : p.RegularRing) ^ 2 * (↑f⁻¹ : p.RegularRing) ^ 2) * ↑g⁻¹ := by ring
      _ = _ := by rw [Units.mul_inv, hfInv, mul_one, one_mul]
  rw [he] at hh
  exact hh

/-- At an actual selected corner occurrence all denominators in the shorter
bridge are units. The overlap congruence itself uses the whole window corner. -/
theorem window_overlap_at_corner {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n k m t : ℕ} (U : Profile n) (W : Profile k)
    (A : Profile m) (B : Profile t) {s : ℤ}
    (window : DeterminantImport.OrdinaryWindow U W A B s)
    (hs : 0 ≤ s) (hst : s < U.xi 0)
    (hU : 0 < originalSelectedCount (hD := hD) U)
    (hW : 0 < originalSelectedCount (hD := hD) W)
    (hMax : ∀ C ∈ edgeComponents (diagramInterior U.cells), span C ≤ (p.top : ℕ)) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ f g : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
      (g : p.RegularRing) = φ W.schur ∧
      φ (cellSchur (diagramInterior W.cells) W.isSkew_cells.interior) ∣
        φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2 - (↑g⁻¹ : p.RegularRing) := by
  let φ := algebraMap Lambda p.RegularRing
  have hf₀ := p.originalSchur_residue_ne_zero U hU hMax
  have he := p.originalWindow_residue_cross_identity U W A s window.step
    window.overlapShift window.windowShift hs hst window.step_content
    window.complete window.first window.overlap hW
  have hg₀ : p.residueMap W.schur ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact pow_ne_zero 2 hf₀ he.symm
  have hunit (P : Lambda) (hx : p.residueMap P ≠ 0) : IsUnit (φ P) :=
    IsLocalization.map_units p.RegularRing
      (⟨P, fun h => hx (RingHom.mem_ker.mp h)⟩ : p.selectedIdeal.primeCompl)
  obtain ⟨f, hf⟩ := hunit _ hf₀
  obtain ⟨g, hg⟩ := hunit _ hg₀
  exact ⟨f, g, hf, hg, localized_window_overlap p U W A B window hs hst
    (p.originalSelectedCorner_residue_singular W hW).1 f g hf hg⟩

/-- The two exact prime orders in the square-cap inventory are different.
The smaller order cannot stand in for the full parent precision. -/
theorem square_corner_orders {D : Diagram} (hD : IsConnectedSkew D)
    (L K B : Lambda) {r b v : ℕ} (hr : 0 < r) (hvb : v < b)
    (hOrder : primeOrder (cellSchur D hD.1) L = r)
    (hK : K = L ^ b) (hB : B = L ^ v) :
    primeOrder (cellSchur D hD.1) K = r * b ∧
      primeOrder (cellSchur D hD.1) B = r * v ∧ r * v < r * b := by
  have hp := (irreducible_cellSchur hD).prime
  refine ⟨?_, ?_, Nat.mul_lt_mul_of_pos_left hvb hr⟩
  · rw [hK, primeOrder_pow hp, hOrder, Nat.mul_comm]
  · rw [hB, primeOrder_pow hp, hOrder, Nat.mul_comm]

/-- A landed narrow ribbon with the original square-cap and normalized cross
certificates. These are the actual inputs to the narrow parent reduction. -/
structure NarrowProbeInput {n k m t : ℕ} (U : Profile (n + 1)) (W : Profile k)
    (A : Profile m) (B : Profile t) (b v δ : ℕ) (L : Lambda) where
  V : Diagram
  source : MarkedInner
  legal : source.IsLegal
  ribbonConnected : IsConnectedSkew V
  span_ge : 2 ≤ span V
  ribbonInterior : diagramInterior V = ∅
  shift : ℤ × ℤ
  landing : source.E = translate shift ((emptyMarkH U.cells).compose V)
  width_lt : (source.width : ℤ) < U.xi 0
  endLo : source.E.filter (fun q => minContent source.E ≤ content q ∧
    content q < minContent source.E + source.width) = source.W
  endHi : source.E.filter (fun q => minContent source.E + source.period ≤ content q ∧
    content q < minContent source.E + source.period + source.width) = source.upper
  window : DeterminantImport.OrdinaryWindow U W A B (U.xi 0 - source.width)
  seam : window.step = overlapStep U V source
  width_eq : source.width = v * δ
  cap : source.normalB legal = L ^ v
  square : source.normalTheta legal = (source.normalB legal) ^ 2
  numerator : Lambda
  denominator : Lambda
  denominator_ne_zero : denominator ≠ 0
  cross :
    let S := source.compose (horizontalRow (b + 1))
    let hS := legal.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)
    let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    normalizedRowEval β K denominator * algebraMap Lambda (FractionRing Lambda) (cellSchur S hS.1) =
      algebraMap Lambda (FractionRing Lambda) (cellSchur (diagramInterior S) hS.1.interior) *
        normalizedRowEval β K numerator

/-- The two actual probes, not two assumed hook expansions, produce a common
admitted template and an identical canonical detector. The strict normal-series
order holds for each actual amalgamation at the full corner precision. -/
theorem narrow_paired_chain_transfer {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {n k m₁ m₂ t : ℕ}
    (U : Profile (n + 1)) (W : Profile k) (A₁ : Profile m₁) (A₂ : Profile m₂) (B : Profile t)
    {b v δ r : ℕ} (hv : 0 < v) (hvb : v ≤ b) (hr : 0 < r) (hUspan : span U.cells = b * δ)
    (L : Lambda) (hOrder : primeOrder (cellSchur D hD.1) L = r)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b)
    (hKW : cellSchur (diagramInterior W.cells) W.isSkew_cells.interior = L ^ v)
    (hMax : ∀ C ∈ edgeComponents (diagramInterior U.cells), span C ≤ (p.top : ℕ))
    (X₁ : NarrowProbeInput U W A₁ B b v δ L) (X₂ : NarrowProbeInput U W A₂ B b v δ L) :
    let u := p.residueMap B.schur / p.residueMap U.schur ^ 2
    let residual := p.residueMap U.schur ^ v / p.residueMap W.schur ^ b
    let Φ := (emptyMarkH U.cells).modifiedCompositionMap
      (emptyMarkH_isLegal U.isConnectedSkew_cells)
    ∃ (ρ : RatFunc ℚ) (P₁ P₂ : ProbeDetectorAt u residual (b - v)),
      ρ = canonicalDetector P₁.Q P₁.h P₁.z ∧ ρ = canonicalDetector P₂.Q P₂.h P₂.z ∧
      Φ P₁.Q = X₁.source.rowSchur X₁.legal ⟨b + 1, Nat.succ_pos b⟩ ∧
      Φ P₂.Q = X₂.source.rowSchur X₂.legal ⟨b + 1, Nat.succ_pos b⟩ ∧
      P₁.J = (b + 1) * span X₁.V - v ∧ P₂.J = (b + 1) * span X₂.V - v ∧
      P₁.z = (b + 1) * #{i ∈ range (span X₁.V - 1) | outerEdge X₁.V i = .vertical} ∧
      P₂.z = (b + 1) * #{i ∈ range (span X₂.V - 1) | outerEdge X₂.V i = .vertical} ∧
      DeterminantImport.rationalAt u ρ = residual ∧
      ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order
        (p.originalDeterminantDefect U A₁ B v b ρ.num ρ.denom) ∧
      ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order
        (p.originalDeterminantDefect U A₂ B v b ρ.num ρ.denom) ∧
      ∃ (I : Finset ℤ) (c : ℤ → ℚ)
        (h₁ : ∀ l ∈ I, 0 ≤ (P₁.z : ℤ) + l ∧ (P₁.z : ℤ) + l < P₁.J)
        (h₂ : ∀ l ∈ I, 0 ≤ (P₂.z : ℤ) + l ∧ (P₂.z : ℤ) + l < P₂.J),
        rationalHookTemplate I c (b - v) = ρ ∧
        probeSpecialization P₁.Q = probeSpecialization (hookTemplate P₁.J P₁.z I c h₁) ∧
        probeSpecialization P₂.Q = probeSpecialization (hookTemplate P₂.J P₂.z I c h₂) := by
  obtain ⟨hTrans, P₁, hJ₁, _, hz₁, hImage₁, hStrict₁⟩ :=
    narrow_probe_detector p U W A₁ B X₁.legal X₁.ribbonConnected X₁.span_ge X₁.ribbonInterior
      X₁.shift X₁.landing X₁.width_lt X₁.endLo X₁.endHi X₁.window X₁.seam hv hvb hUspan
      X₁.width_eq L X₁.numerator X₁.denominator X₁.denominator_ne_zero hK hKW X₁.cap X₁.square
      hr hOrder hMax X₁.cross
  obtain ⟨_, P₂, hJ₂, _, hz₂, hImage₂, hStrict₂⟩ :=
    narrow_probe_detector p U W A₂ B X₂.legal X₂.ribbonConnected X₂.span_ge X₂.ribbonInterior
      X₂.shift X₂.landing X₂.width_lt X₂.endLo X₂.endHi X₂.window X₂.seam hv hvb hUspan
      X₂.width_eq L X₂.numerator X₂.denominator X₂.denominator_ne_zero hK hKW X₂.cap X₂.square
      hr hOrder hMax X₂.cross
  obtain ⟨hSame, I, c, hRange₁, hRange₂, hNum₁, hNum₂⟩ :=
    common_template_of_probes hTrans P₁ P₂
  have hAdmit : rationalHookTemplate I c (b - v) = canonicalDetector P₁.Q P₁.h P₁.z := by
    apply (formal_admission_iff P₁.size I c hRange₁ _).mp
    unfold canonicalDetector
    rw [← hNum₁]
  refine ⟨canonicalDetector P₁.Q P₁.h P₁.z, P₁, P₂, rfl, hSame, hImage₁, hImage₂,
    hJ₁, hJ₂, hz₁, hz₂, ?_, hStrict₁, ?_, I, c, hRange₁, hRange₂, hAdmit, hNum₁, hNum₂⟩
  · exact (rationalAt_canonical _ hTrans _ _ _).trans P₁.match_residue
  · rwa [hSame]

end Actual

end SkewPeriodComparison.ChainTransferTemplate
