/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadPhysicalBridge
import Mathlib.Algebra.Order.Rearrangement

/-!
# The minimum-weight monomial of a board determinant

For a board with strictly increasing rows `r` and columns `c` whose sorted matching is feasible
(`c i ≤ r i`), weight each monomial of the determinant by `Σ k²·e_k` (the sum of squares of its
indices).  The identity matching gives the unique monomial of least weight, with coefficient one
(`a27central:identities`, "the sorted identity matching has its unique minimum-square-index
monomial with coefficient one").  The proof is the strict rearrangement inequality.
-/

open Finset

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohRing letterOf)

/-- The monomial of a Toeplitz entry at difference `k`: trivial at `k = 0` (the fixed unit). -/
noncomputable def entryMon (k : ℕ) : ℕ →₀ ℕ := if k = 0 then 0 else Finsupp.single k 1

/-- The sum-of-squared-indices weight of a monomial. -/
def monWeight (μ : ℕ →₀ ℕ) : ℕ := μ.sum fun k e => k ^ 2 * e

theorem monWeight_add (μ ν : ℕ →₀ ℕ) : monWeight (μ + ν) = monWeight μ + monWeight ν := by
  unfold monWeight
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem monWeight_entryMon (k : ℕ) : monWeight (entryMon k) = k ^ 2 := by
  unfold entryMon monWeight
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, Finsupp.sum_single_index]

theorem monWeight_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    monWeight (∑ i ∈ s, f i) = ∑ i ∈ s, monWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monWeight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, monWeight_add, ih]

theorem letterOf_hGen_eq_monomial (n : ℤ) (hn : 0 ≤ n) :
    letterOf hGen n = MvPolynomial.monomial (entryMon n.toNat) (1 : ℚ) := by
  unfold letterOf hGen entryMon
  rw [ite_eq_right (by omega)]
  by_cases hk : n.toNat = 0
  · simp [hk]
  · simp [hk, MvPolynomial.X]

section Perm

variable {m : ℕ} (r c : Fin m → ℕ)

/-- The monomial of the term of a permutation. -/
noncomputable def permMon (σ : Equiv.Perm (Fin m)) : ℕ →₀ ℕ := ∑ i, entryMon (r (σ i) - c i)

theorem monWeight_permMon (σ : Equiv.Perm (Fin m)) :
    monWeight (permMon r c σ) = ∑ i, (r (σ i) - c i) ^ 2 := by
  unfold permMon
  rw [monWeight_sum]
  exact Finset.sum_congr rfl fun i _ => monWeight_entryMon _

/-- A permutation that keeps the strictly increasing `r ∘ σ` monovary with `c` is the identity. -/
theorem perm_eq_one_of_monovary (hr : StrictMono r) (hc : StrictMono c) (σ : Equiv.Perm (Fin m))
    (h : Monovary (r ∘ σ) c) : σ = 1 := by
  have hmono : Monotone σ := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | heq
    · have := h (hc hlt)
      exact (hr.le_iff_le).mp this
    · rw [heq]
  have hstrict : StrictMono σ := hmono.strictMono_of_injective σ.injective
  have := Subsingleton.elim (StrictMono.orderIsoOfSurjective σ hstrict σ.surjective)
    (OrderIso.refl (Fin m))
  ext i
  exact congrArg (fun e : Fin m ≃o Fin m => (e i : ℕ)) this

/-- Strict rearrangement: a feasible nontrivial permutation has strictly larger weight. -/
theorem sumSq_lt_of_ne_one (hr : StrictMono r) (hc : StrictMono c) (hfeas : ∀ i, c i ≤ r i)
    (σ : Equiv.Perm (Fin m)) (hσf : ∀ i, c i ≤ r (σ i)) (hσ : σ ≠ 1) :
    ∑ i, (r i - c i) ^ 2 < ∑ i, (r (σ i) - c i) ^ 2 := by
  have hmv : Monovary r c := fun i j hij => (hr.le_iff_le).mpr (hc.lt_iff_lt.mp hij).le
  have hlt : ∑ i, r (σ i) * c i < ∑ i, r i * c i := by
    rw [Monovary.sum_comp_perm_mul_lt_sum_mul_iff hmv]
    intro hh
    exact hσ (perm_eq_one_of_monovary r c hr hc σ hh)
  have e1 : ∀ i, (r (σ i) - c i) ^ 2 + 2 * (r (σ i) * c i) = r (σ i) ^ 2 + c i ^ 2 := by
    intro i
    have := hσf i
    zify [this]
    ring
  have e0 : ∀ i, (r i - c i) ^ 2 + 2 * (r i * c i) = r i ^ 2 + c i ^ 2 := by
    intro i
    have := hfeas i
    zify [this]
    ring
  have s1 : ∑ i, ((r (σ i) - c i) ^ 2 + 2 * (r (σ i) * c i)) = ∑ i, (r (σ i) ^ 2 + c i ^ 2) :=
    Finset.sum_congr rfl fun i _ => e1 i
  have s0 : ∑ i, ((r i - c i) ^ 2 + 2 * (r i * c i)) = ∑ i, (r i ^ 2 + c i ^ 2) :=
    Finset.sum_congr rfl fun i _ => e0 i
  have hperm : ∑ i, r (σ i) ^ 2 = ∑ i, r i ^ 2 := Equiv.sum_comp σ (fun i => r i ^ 2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s0
  omega

/-- The product of the entries of a feasible permutation is its monomial. -/
theorem prod_entries_feasible (σ : Equiv.Perm (Fin m)) (hσf : ∀ i, c i ≤ r (σ i)) :
    ∏ i, letterOf hGen ((r (σ i) : ℤ) - (c i : ℤ)) =
      MvPolynomial.monomial (permMon r c σ) (1 : ℚ) := by
  unfold permMon
  rw [MvPolynomial.monomial_sum_one]
  apply Finset.prod_congr rfl
  intro i _
  have h := hσf i
  rw [letterOf_hGen_eq_monomial _ (by omega)]
  congr 3
  omega

/-- The product of the entries of an infeasible permutation vanishes. -/
theorem prod_entries_infeasible (σ : Equiv.Perm (Fin m)) (h : ∃ i, r (σ i) < c i) :
    ∏ i, letterOf hGen ((r (σ i) : ℤ) - (c i : ℤ)) = 0 := by
  obtain ⟨i, hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold letterOf
  rw [if_pos (by omega)]

theorem coeff_intCast_mul' (z : ℤ) (P : CohRing) (μ : ℕ →₀ ℕ) :
    ((z : CohRing) * P).coeff μ = (z : ℚ) * P.coeff μ := by
  rw [← map_intCast (MvPolynomial.C : ℚ →+* CohRing) z, MvPolynomial.coeff_C_mul]

/-- The coefficient of a monomial in the determinant of the board of a permutation term. -/
theorem coeff_det_polyBoard (μ : ℕ →₀ ℕ) :
    (polyBoard r c).det.coeff μ =
      ∑ σ : Equiv.Perm (Fin m),
        if (∀ i, c i ≤ r (σ i)) ∧ permMon r c σ = μ then ((Equiv.Perm.sign σ : ℤˣ) : ℚ) else 0 := by
  classical
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_intCast_mul']
  by_cases hf : ∀ i, c i ≤ r (σ i)
  · have hp : ∏ i, (polyBoard r c) (σ i) i = MvPolynomial.monomial (permMon r c σ) (1 : ℚ) :=
      prod_entries_feasible r c σ hf
    rw [hp, MvPolynomial.coeff_monomial]
    by_cases hμ : permMon r c σ = μ
    · simp [hf, hμ]
    · simp [hf, hμ]
  · have hinf : ∃ i, r (σ i) < c i := by
      by_contra hne
      push Not at hne
      exact hf hne
    have hp : ∏ i, (polyBoard r c) (σ i) i = 0 := prod_entries_infeasible r c σ hinf
    rw [hp]
    simp [hf]

/-- The identity matching gives the unique minimum-weight monomial of a board determinant, with
coefficient one. -/
theorem det_polyBoard_min_monomial (hr : StrictMono r) (hc : StrictMono c)
    (hfeas : ∀ i, c i ≤ r i) :
    (polyBoard r c).det.coeff (permMon r c 1) = 1 ∧
      ∀ μ ∈ (polyBoard r c).det.support, μ ≠ permMon r c 1 →
        monWeight (permMon r c 1) < monWeight μ := by
  have hlt : ∀ σ : Equiv.Perm (Fin m), (∀ i, c i ≤ r (σ i)) → σ ≠ 1 →
      monWeight (permMon r c 1) < monWeight (permMon r c σ) := by
    intro σ hσf hσ
    rw [monWeight_permMon, monWeight_permMon]
    simpa using sumSq_lt_of_ne_one r c hr hc hfeas σ hσf hσ
  constructor
  · rw [coeff_det_polyBoard, Finset.sum_eq_single 1]
    · simp [hfeas]
    · intro σ _ hσ
      rw [if_neg]
      rintro ⟨hf, hμ⟩
      have := hlt σ hf hσ
      rw [hμ] at this
      exact lt_irrefl _ this
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro μ hμ hne
    rw [MvPolynomial.mem_support_iff, coeff_det_polyBoard] at hμ
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    by_cases hc' : (∀ i, c i ≤ r (σ i)) ∧ permMon r c σ = μ
    · obtain ⟨hf, hσμ⟩ := hc'
      have hσ1 : σ ≠ 1 := by
        rintro rfl
        exact hne hσμ.symm
      rw [← hσμ]
      exact hlt σ hf hσ1
    · rw [if_neg hc'] at hσ
      exact absurd rfl hσ

end Perm


/-- The product of two polynomials with unique minimum-weight monomials has the product of the two
as its minimum-weight monomial, with the product coefficient. -/
theorem coeff_mul_min_monomial {P Q : CohRing} {μP μQ : ℕ →₀ ℕ}
    (hP : ∀ a ∈ P.support, a ≠ μP → monWeight μP < monWeight a)
    (hQ : ∀ b ∈ Q.support, b ≠ μQ → monWeight μQ < monWeight b) :
    (P * Q).coeff (μP + μQ) = P.coeff μP * Q.coeff μQ := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (μP, μQ)]
  · intro ab hab hne
    obtain ⟨a, b⟩ := ab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra hz
    have ha : P.coeff a ≠ 0 := left_ne_zero_of_mul hz
    have hb : Q.coeff b ≠ 0 := right_ne_zero_of_mul hz
    have hwab : monWeight a + monWeight b = monWeight μP + monWeight μQ := by
      rw [← monWeight_add, ← monWeight_add, hab]
    simp only at hab
    by_cases haeq : a = μP
    · rw [haeq] at hab
      exact hne (Prod.ext haeq (add_left_cancel hab))
    · have h1 := hP a (MvPolynomial.mem_support_iff.mpr ha) haeq
      by_cases hbeq : b = μQ
      · rw [hbeq] at hab
        exact haeq (add_right_cancel hab)
      · have h2 := hQ b (MvPolynomial.mem_support_iff.mpr hb) hbeq
        omega
  · intro h
    exact absurd (by simp) h


/-- The product of two board determinants has a coefficient equal to one. -/
theorem det_polyBoard_mul_coeff_one {a b : ℕ} (ra ca : Fin a → ℕ) (rb cb : Fin b → ℕ)
    (hra : StrictMono ra) (hca : StrictMono ca) (hfa : ∀ i, ca i ≤ ra i)
    (hrb : StrictMono rb) (hcb : StrictMono cb) (hfb : ∀ i, cb i ≤ rb i) :
    ∃ μ, ((polyBoard ra ca).det * (polyBoard rb cb).det).coeff μ = 1 := by
  obtain ⟨h1, h2⟩ := det_polyBoard_min_monomial ra ca hra hca hfa
  obtain ⟨g1, g2⟩ := det_polyBoard_min_monomial rb cb hrb hcb hfb
  exact ⟨_, by rw [coeff_mul_min_monomial h2 g2, h1, g1, one_mul]⟩


/-- `μ` is the unique least-weight monomial of `P`, with coefficient exactly one. -/
def HasUnitMin (P : CohRing) (μ : ℕ →₀ ℕ) : Prop :=
  P.coeff μ = 1 ∧ ∀ a ∈ P.support, a ≠ μ → monWeight μ < monWeight a

theorem HasUnitMin.mul {P Q : CohRing} {μP μQ : ℕ →₀ ℕ} (hP : HasUnitMin P μP)
    (hQ : HasUnitMin Q μQ) : HasUnitMin (P * Q) (μP + μQ) := by
  classical
  refine ⟨by rw [coeff_mul_min_monomial hP.2 hQ.2, hP.1, hQ.1, one_mul], ?_⟩
  intro a ha hne
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q ha)
  rw [monWeight_add]
  have w1 : monWeight μP ≤ monWeight a1 := by
    by_cases h : a1 = μP
    · rw [h]
    · exact (hP.2 a1 h1 h).le
  have w2 : monWeight μQ ≤ monWeight a2 := by
    by_cases h : a2 = μQ
    · rw [h]
    · exact (hQ.2 a2 h2 h).le
  rw [monWeight_add]
  by_cases e1 : a1 = μP
  · by_cases e2 : a2 = μQ
    · exact absurd (by rw [e1, e2]) hne
    · have := hQ.2 a2 h2 e2
      omega
  · have := hP.2 a1 h1 e1
    omega

/-- A board determinant has the identity matching as its unique least-weight monomial, with
coefficient one. -/
theorem det_polyBoard_hasUnitMin {m : ℕ} (r c : Fin m → ℕ) (hr : StrictMono r)
    (hc : StrictMono c) (hfeas : ∀ i, c i ≤ r i) :
    HasUnitMin (polyBoard r c).det (permMon r c 1) :=
  det_polyBoard_min_monomial r c hr hc hfeas

/-- Proportional polynomials with unique least-weight monomials of coefficient one are equal. -/
theorem proportional_const_eq_one_of_min_monomials {P R : CohRing} {μ ν : ℕ →₀ ℕ} (c : ℚ)
    (hPR : P = MvPolynomial.C c * R) (hP : HasUnitMin P μ) (hR : HasUnitMin R ν) : c = 1 := by
  have hcoeff : ∀ m, P.coeff m = c * R.coeff m := fun m => by rw [hPR, MvPolynomial.coeff_C_mul]
  have hc0 : c ≠ 0 := by
    intro h
    have := hcoeff μ
    rw [hP.1, h, zero_mul] at this
    exact one_ne_zero this
  have hμR : μ ∈ R.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    have := hcoeff μ
    rw [hP.1, h, mul_zero] at this
    exact one_ne_zero this
  have hνP : ν ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff ν, hR.1, mul_one]
    exact hc0
  have hμν : μ = ν := by
    by_contra hne
    have h1 := hP.2 ν hνP (Ne.symm hne)
    have h2 := hR.2 μ hμR hne
    omega
  have := hcoeff μ
  rw [hP.1, hμν, hR.1, mul_one] at this
  exact this.symm

/-- The paired determinant identity from equal logarithmic derivatives and unique least-weight
monomials of coefficient one: no positivity is needed. -/
theorem central_det_identity_min (P Q D : CohRing) {μP μQ μD : ℕ →₀ ℕ}
    (hP : HasUnitMin P μP) (hQ : HasUnitMin Q μQ) (hD : HasUnitMin D μD)
    (hlog : ∀ t, (P * Q) * MvPolynomial.pderiv t (D * D) =
      (D * D) * MvPolynomial.pderiv t (P * Q)) : P * Q = D * D := by
  have hPQ := hP.mul hQ
  have hDD := hD.mul hD
  have hne : P * Q ≠ 0 := by
    intro h
    have := hPQ.1
    rw [h] at this
    simp at this
  have hne' : D * D ≠ 0 := by
    intro h
    have := hDD.1
    rw [h] at this
    simp at this
  obtain ⟨c, hc⟩ := proportional_of_pderiv_log_eq (P * Q) (D * D) hne hne' hlog
  have := proportional_const_eq_one_of_min_monomials c hc hPQ hDD
  rw [hc, this, MvPolynomial.C_1, one_mul]


open SkewCoframeRigidity.FixedCap (letterDeriv) in
/-- The paired determinant identity from the physical logarithmic-derivative identity and unique
least-weight monomials of coefficient one, with no positivity hypothesis. -/
theorem central_det_identity_physical_min (P Q D : CohRing) {μP μQ μD : ℕ →₀ ℕ}
    (hP : HasUnitMin P μP) (hQ : HasUnitMin Q μQ) (hD : HasUnitMin D μD)
    (h0 : MvPolynomial.pderiv 0 (P * Q) = 0) (hD0 : MvPolynomial.pderiv 0 (D * D) = 0)
    (hphys : ∀ t : ℕ, 0 < t → physEval (P * Q) * letterDeriv t (physEval (D * D)) =
      physEval (D * D) * letterDeriv t (physEval (P * Q))) : P * Q = D * D := by
  apply central_det_identity_min P Q D hP hQ hD
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [h0, hD0]
    ring
  · exact polynomial_logeq_of_physical P Q D t (hphys t (Nat.pos_of_ne_zero ht))


/-- Two products of polynomials with unique least-weight monomials of coefficient one are equal
as soon as they have equal logarithmic derivatives in every variable. -/
theorem products_eq_of_log_derivs (P Q R S : CohRing) {μP μQ μR μS : ℕ →₀ ℕ}
    (hP : HasUnitMin P μP) (hQ : HasUnitMin Q μQ) (hR : HasUnitMin R μR)
    (hS : HasUnitMin S μS)
    (hlog : ∀ t, (P * Q) * MvPolynomial.pderiv t (R * S) =
      (R * S) * MvPolynomial.pderiv t (P * Q)) : P * Q = R * S := by
  have hPQ := hP.mul hQ
  have hRS := hR.mul hS
  have hne : P * Q ≠ 0 := by
    intro h
    have := hPQ.1
    rw [h] at this
    simp at this
  have hne' : R * S ≠ 0 := by
    intro h
    have := hRS.1
    rw [h] at this
    simp at this
  obtain ⟨c, hc⟩ := proportional_of_pderiv_log_eq (P * Q) (R * S) hne hne' hlog
  have := proportional_const_eq_one_of_min_monomials c hc hPQ hRS
  rw [hc, this, MvPolynomial.C_1, one_mul]


section Feasible

variable {m : ℕ} (r c : Fin m → ℕ)

/-- If some permutation matches every column below a row, the sorted matching does. -/
theorem sorted_feasible_of_perm (hr : StrictMono r) (hc : StrictMono c)
    (σ : Equiv.Perm (Fin m)) (hσ : ∀ i, c i ≤ r (σ i)) : ∀ i, c i ≤ r i := by
  intro i
  by_contra hlt
  push Not at hlt
  have hmap : ∀ k ∈ (Finset.univ.filter fun k : Fin m => i ≤ k),
      σ k ∈ (Finset.univ.filter fun l : Fin m => i < l) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have h1 : c i ≤ c k := hc.monotone hk
    have h2 := hσ k
    have h3 : r i < r (σ k) := by omega
    exact hr.lt_iff_lt.mp h3
  have hcard := Finset.card_le_card_of_injOn σ hmap (fun a _ b _ h => σ.injective h)
  have e1 : (Finset.univ.filter fun k : Fin m => i ≤ k).card = m - i := by
    have : (Finset.univ.filter fun k : Fin m => i ≤ k) = Finset.Ici i := by ext k; simp
    rw [this, Fin.card_Ici]
  have e2 : (Finset.univ.filter fun l : Fin m => i < l).card = m - (i + 1) := by
    have : (Finset.univ.filter fun l : Fin m => i < l) = Finset.Ioi i := by ext k; simp
    rw [this, Fin.card_Ioi]
    omega
  have := i.isLt
  omega

/-- A nonzero board determinant forces the sorted matching to be feasible. -/
theorem sorted_feasible_of_det_ne_zero (hr : StrictMono r) (hc : StrictMono c)
    (hdet : (polyBoard r c).det ≠ 0) : ∀ i, c i ≤ r i := by
  classical
  by_contra hno
  push Not at hno
  have hall : ¬ ∃ σ : Equiv.Perm (Fin m), ∀ i, c i ≤ r (σ i) := by
    rintro ⟨σ, hσ⟩
    obtain ⟨i, hi⟩ := hno
    exact absurd (sorted_feasible_of_perm r c hr hc σ hσ i) (not_le.mpr hi)
  apply hdet
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hinf : ∃ i, r (σ i) < c i := by
    by_contra hne
    push Not at hne
    exact hall ⟨σ, hne⟩
  have hp : ∏ i, (polyBoard r c) (σ i) i = 0 := prod_entries_infeasible r c σ hinf
  rw [hp, mul_zero]

end Feasible


/-- A square identity between polynomials with unique least-weight monomials of coefficient one
forces equality: the sign is fixed by the extremal coefficient
(`a27geometry:head-budget`, the aggregate square identity). -/
theorem eq_of_sq_eq_of_unitMin {P Q : CohRing} {μ ν : ℕ →₀ ℕ} (hP : HasUnitMin P μ)
    (hQ : HasUnitMin Q ν) (hsq : P * P = Q * Q) : P = Q := by
  have h : (P - Q) * (P + Q) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso
    have hPQ : P = MvPolynomial.C (-1 : ℚ) * Q := by
      have : P = -Q := eq_neg_of_add_eq_zero_left h1
      rw [this]
      simp
    have := proportional_const_eq_one_of_min_monomials (-1 : ℚ) hPQ hP hQ
    norm_num at this

end SkewRestorationBash

