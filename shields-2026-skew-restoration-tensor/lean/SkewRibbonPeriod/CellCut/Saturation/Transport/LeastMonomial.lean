-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LeastMonomial.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LeastMonomial.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LeastMonomial.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound
import SkewRibbonPeriod.CellCut.Saturation.Transport.Monomials

/-!
# Least-cost monomials of a fixed ordinary degree

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the least squared-cost bookkeeping behind
`eq:all-cut-sign`: the cost adds over a product, so a product of polynomials with least-cost
monomials `μ` and `ν` has least-cost monomial `μ + ν` with the product coefficient.

`CostDom P d μ` says that `P` has ordinary degree at most `d` and that every degree-`d` monomial of
`P` other than `μ` costs strictly more than `μ`.  It is closed under sums, products and scalars,
holds for any polynomial of smaller degree, and can be moved to a cheaper target.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial

/-- `P` has ordinary degree at most `d`, and every degree-`d` monomial of `P` other than `μ` costs
strictly more than `μ`. -/
def CostDom (P : CompleteRing) (d : ℕ) (μ : ℕ+ →₀ ℕ) : Prop :=
  OrdDegLe P d ∧ ∀ e : ℕ+ →₀ ℕ, e.degree = d → P.coeff e ≠ 0 → e ≠ μ →
    costExpo μ < costExpo e

variable {P Q : CompleteRing} {d d' : ℕ} {μ ν : ℕ+ →₀ ℕ}

theorem CostDom.zero : CostDom 0 d μ :=
  ⟨fun m hm => by simp at hm, fun e _ he => by simp at he⟩

theorem CostDom.add (hP : CostDom P d μ) (hQ : CostDom Q d μ) : CostDom (P + Q) d μ := by
  refine ⟨hP.1.add hQ.1, fun e he hc hne => ?_⟩
  rw [MvPolynomial.coeff_add] at hc
  by_cases h : P.coeff e = 0
  · rw [h, zero_add] at hc; exact hQ.2 e he hc hne
  · exact hP.2 e he h hne

theorem CostDom.sum {ι : Type*} (S : Finset ι) {f : ι → CompleteRing}
    (h : ∀ i ∈ S, CostDom (f i) d μ) : CostDom (∑ i ∈ S, f i) d μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (CostDom.zero : CostDom 0 d μ)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A polynomial of smaller degree has no degree-`d` monomial. -/
theorem CostDom.of_lt (h : OrdDegLe P d') (hd : d' < d) : CostDom P d μ :=
  ⟨fun m hm => (h m hm).trans hd.le, fun e he hc _ => absurd (h e hc) (by omega)⟩

theorem OrdDegLe.mono {D D' : ℕ} (h : OrdDegLe P D) (hD : D ≤ D') : OrdDegLe P D' :=
  fun m hm => (h m hm).trans hD

theorem CostDom.C_mul (c : ℚ) (h : CostDom P d μ) : CostDom (C c * P) d μ := by
  refine ⟨fun m hm => h.1 m ?_, fun e he hc hne => h.2 e he ?_ hne⟩
  · intro h0; apply hm; rw [coeff_C_mul, h0, mul_zero]
  · intro h0; apply hc; rw [coeff_C_mul, h0, mul_zero]

theorem CostDom.neg_one_pow_mul (k : ℕ) (h : CostDom P d μ) :
    CostDom ((-1 : CompleteRing) ^ k * P) d μ := by
  have : ((-1 : CompleteRing) ^ k) = C ((-1 : ℚ) ^ k) := by simp
  rw [this]; exact h.C_mul _

theorem coeff_neg_one_pow_mul (k : ℕ) (P : CompleteRing) (e : ℕ+ →₀ ℕ) :
    ((-1 : CompleteRing) ^ k * P).coeff e = (-1 : ℚ) ^ k * P.coeff e := by
  have : ((-1 : CompleteRing) ^ k) = C ((-1 : ℚ) ^ k) := by simp
  rw [this, coeff_C_mul]

theorem CostDom.monomial (c : ℚ) : CostDom (monomial ν c) ν.degree ν := by
  refine ⟨fun m hm => ?_, fun e _ hc hne => ?_⟩
  · rw [coeff_monomial] at hm
    split_ifs at hm with h
    · rw [h]
    · exact absurd rfl hm
  · rw [coeff_monomial] at hc
    split_ifs at hc with h
    · exact absurd h.symm hne
    · exact absurd rfl hc

/-- A nonzero degree-`d` coefficient of a dominated polynomial costs at least the target. -/
theorem CostDom.cost_le (h : CostDom P d μ) {e : ℕ+ →₀ ℕ} (he : e.degree = d)
    (hc : P.coeff e ≠ 0) : costExpo μ ≤ costExpo e := by
  by_cases hne : e = μ
  · rw [hne]
  · exact (h.2 e he hc hne).le

/-- Moving the target to a strictly cheaper monomial. -/
theorem CostDom.retarget (h : CostDom P d ν) (hlt : costExpo μ < costExpo ν) :
    CostDom P d μ :=
  ⟨h.1, fun _ he hc _ => lt_of_lt_of_le hlt (h.cost_le he hc)⟩

theorem CostDom.coeff_eq_zero (h : CostDom P d ν) (hlt : costExpo μ < costExpo ν)
    (hμ : μ.degree = d) : P.coeff μ = 0 := by
  by_contra hc
  exact absurd (h.cost_le hμ hc) (by omega)

theorem costExpo_add' (e f : ℕ+ →₀ ℕ) : costExpo (e + f) = costExpo e + costExpo f :=
  costExpo_add e f

/-- Nonzero products of coefficients in degrees `d` and `d'` are forced into those degrees. -/
theorem degree_split (hP : OrdDegLe P d) (hQ : OrdDegLe Q d') {a b : ℕ+ →₀ ℕ}
    (hab : (a + b).degree = d + d') (ha : P.coeff a ≠ 0) (hb : Q.coeff b ≠ 0) :
    a.degree = d ∧ b.degree = d' := by
  have h1 := hP a ha
  have h2 := hQ b hb
  rw [map_add] at hab
  omega

theorem OrdDegLe.mul (hP : OrdDegLe P d) (hQ : OrdDegLe Q d') : OrdDegLe (P * Q) (d + d') := by
  classical
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hab
  have ha : P.coeff a ≠ 0 := left_ne_zero_of_mul hne
  have hb : Q.coeff b ≠ 0 := right_ne_zero_of_mul hne
  rw [← hab, map_add]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

theorem CostDom.mul (hP : CostDom P d μ) (hQ : CostDom Q d' ν) :
    CostDom (P * Q) (d + d') (μ + ν) := by
  classical
  refine ⟨hP.1.mul hQ.1, fun e he hc hne => ?_⟩
  rw [coeff_mul] at hc
  obtain ⟨⟨a, b⟩, hab, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_antidiagonal] at hab
  have ha : P.coeff a ≠ 0 := left_ne_zero_of_mul hz
  have hb : Q.coeff b ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨hda, hdb⟩ := degree_split hP.1 hQ.1 (by rw [hab]; exact he) ha hb
  rw [← hab, costExpo_add, costExpo_add]
  dsimp only
  by_cases haμ : a = μ
  · have hbν : b ≠ ν := by
      intro h; apply hne; rw [← hab, haμ, h]
    have := hQ.2 b hdb hb hbν
    rw [haμ]; omega
  · have := hP.2 a hda ha haμ
    have := hQ.cost_le hdb hb
    omega

theorem CostDom.coeff_mul (hP : CostDom P d μ) (hQ : CostDom Q d' ν) (hμ : μ.degree = d)
    (hν : ν.degree = d') : (P * Q).coeff (μ + ν) = P.coeff μ * Q.coeff ν := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (μ, ν)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_contra hz
    have ha : P.coeff a ≠ 0 := left_ne_zero_of_mul hz
    have hb : Q.coeff b ≠ 0 := right_ne_zero_of_mul hz
    obtain ⟨hda, hdb⟩ := degree_split hP.1 hQ.1 (by rw [hab, map_add, hμ, hν]) ha hb
    have hcost : costExpo a + costExpo b = costExpo μ + costExpo ν := by
      rw [← costExpo_add, ← costExpo_add, hab]
    have h1 := hP.cost_le hda ha
    have h2 := hQ.cost_le hdb hb
    by_cases haμ : a = μ
    · have hbν : b ≠ ν := fun h => hne (by rw [haμ, h])
      have := hQ.2 b hdb hb hbν
      omega
    · have := hP.2 a hda ha haμ
      omega
  · intro h; exact absurd (by simp) h

end SkewRibbonPeriod
