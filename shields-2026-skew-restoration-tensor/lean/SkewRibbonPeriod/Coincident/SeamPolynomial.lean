-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/SeamPolynomial.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/SeamPolynomial.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/SeamPolynomial.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The weighted seam polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:weighted-seam-ribbon`).

For `L ≥ 1` the polynomial
`W_L(x; q) = ∑_{T ⊆ [1, L-1]} (-1)^{|T|} (∏_{i ∈ T} q_i) ∏_{runs cut by T} x_{run length}`
is defined over the variables `x_m` (`Sum.inl m`) and `q_i` (`Sum.inr i`), each summand being the
monomial of one cut set.  The run lengths of a cut set are the consecutive differences of
`0 < t₁ < ⋯ < t_k < L`.

Proved: the monomial of a cut set determines it, so every coefficient of `W_L` is `±1`
(`coeff_seam`); the `x`-degree of each monomial exceeds its `q`-degree by one
(`seam_degree_balance`), which is the homogeneity of the coefficient of an `x`-monomial of
degree `d` in the `q`-variables, of degree `d - 1`; and specializing the `q_i` to the indicator of a
set `S` of positions keeps exactly the cut sets contained in `S` (`seam_specialize`).  The tie of
`q_i` to the port ratios of an actual chart is not formalized here.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial

/-- Run lengths of the cut set with sorted cuts `ts`, after the cut `prev`, up to the end `L`. -/
def runsAux (L : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [L - prev]
  | prev, t :: ts => (t - prev) :: runsAux L t ts

/-- The run lengths of the cut set `T ⊆ [1, L-1]` of a line of `L` cells. -/
def runLens (L : ℕ) (T : Finset ℕ) : List ℕ := runsAux L 0 (T.sort (· ≤ ·))

theorem runsAux_length (L : ℕ) (prev : ℕ) (ts : List ℕ) :
    (runsAux L prev ts).length = ts.length + 1 := by
  induction ts generalizing prev with
  | nil => rfl
  | cons t ts ih => simp [runsAux, ih]

theorem runLens_length (L : ℕ) (T : Finset ℕ) : (runLens L T).length = T.card + 1 := by
  simp [runLens, runsAux_length]

/-- The monomial of the cut set `T`. -/
noncomputable def cutMonomial (L : ℕ) (T : Finset ℕ) : (ℕ ⊕ ℕ) →₀ ℕ :=
  (∑ i ∈ T, Finsupp.single (Sum.inr i) 1) +
    ((runLens L T).map fun m => Finsupp.single (Sum.inl m) 1).sum

/-- The weighted seam polynomial `W_L(x; q)` of `eq:weighted-seam-ribbon`. -/
noncomputable def seamPoly (L : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  ∑ T ∈ (Finset.Icc 1 (L - 1)).powerset, monomial (cutMonomial L T) ((-1 : ℤ) ^ T.card)

theorem weight_single_one (f : ℕ ⊕ ℕ → ℕ) (a : ℕ ⊕ ℕ) :
    Finsupp.weight f (Finsupp.single a 1) = f a := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem cutMonomial_inr (L : ℕ) (T : Finset ℕ) (i : ℕ) :
    cutMonomial L T (Sum.inr i) = if i ∈ T then 1 else 0 := by
  have hx : ∀ l : List ℕ, (l.map fun m => (Finsupp.single (Sum.inl m) 1 : (ℕ ⊕ ℕ) →₀ ℕ)).sum
      (Sum.inr i) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  simp only [cutMonomial, Finsupp.add_apply, hx, add_zero, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  simp

theorem cutMonomial_injOn (L : ℕ) {T T' : Finset ℕ} (h : cutMonomial L T = cutMonomial L T') :
    T = T' := by
  ext i
  have := congrArg (fun f => f (Sum.inr i)) h
  simp only [cutMonomial_inr] at this
  by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ T' <;> simp_all

/-- Every coefficient of the seam polynomial at the monomial of a cut set is `(-1)^{|T|}`. -/
theorem coeff_seam (L : ℕ) {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 (L - 1)) :
    (seamPoly L).coeff (cutMonomial L T) = (-1 : ℤ) ^ T.card := by
  unfold seamPoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single T]
  · simp
  · intro T' _ hne
    refine ite_eq_right_iff.mpr fun h => ?_
    exact absurd (cutMonomial_injOn L h) hne
  · intro h; exact absurd (Finset.mem_powerset.mpr hT) h

/-- The `x`-weight (`x_m ↦ 1`, `q_i ↦ 0`) of every monomial of the seam polynomial exceeds
its `q`-weight (`x_m ↦ 0`, `q_i ↦ 1`) by one. -/
theorem seam_degree_balance (L : ℕ) :
    ∀ m ∈ (seamPoly L).support,
      Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) m =
        Finsupp.weight (Sum.elim (fun _ => 0) (fun _ => 1)) m + 1 := by
  intro m hm
  unfold seamPoly at hm
  have hsub := MvPolynomial.support_sum hm
  obtain ⟨T, hT, hmT⟩ := Finset.mem_biUnion.mp hsub
  have hm' : m = cutMonomial L T := by
    have h0 : ((-1 : ℤ) ^ T.card) ≠ 0 := by simp
    rw [support_monomial] at hmT
    simpa [h0] using hmT
  subst hm'
  have hl : ∀ (f : ℕ ⊕ ℕ → ℕ) (l : List ℕ),
      Finsupp.weight f ((l.map fun m => (Finsupp.single (Sum.inl m) 1 : (ℕ ⊕ ℕ) →₀ ℕ)).sum) =
        (l.map fun m => f (Sum.inl m)).sum := by
    intro f l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, weight_single_one]
  have hq : ∀ (f : ℕ ⊕ ℕ → ℕ),
      Finsupp.weight f (∑ i ∈ T, (Finsupp.single (Sum.inr i) 1 : (ℕ ⊕ ℕ) →₀ ℕ)) =
        ∑ i ∈ T, f (Sum.inr i) := by
    intro f
    rw [map_sum]
    simp [weight_single_one]
  unfold cutMonomial
  rw [map_add, map_add, hl, hl, hq, hq]
  simp [runLens_length]

theorem monomial_cut (L : ℕ) (T : Finset ℕ) (c : ℤ) :
    monomial (cutMonomial L T) c =
      C c * (∏ i ∈ T, X (Sum.inr i)) *
        ((runLens L T).map fun m => (X (Sum.inl m) : MvPolynomial (ℕ ⊕ ℕ) ℤ)).prod := by
  have hl : ∀ l : List ℕ,
      monomial ((l.map fun m => (Finsupp.single (Sum.inl m) 1 : (ℕ ⊕ ℕ) →₀ ℕ)).sum) (1 : ℤ) =
        (l.map fun m => (X (Sum.inl m) : MvPolynomial (ℕ ⊕ ℕ) ℤ)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      rw [← ih, X, monomial_mul_monomial, mul_one]
  have hq : monomial (∑ i ∈ T, (Finsupp.single (Sum.inr i) 1 : (ℕ ⊕ ℕ) →₀ ℕ)) (1 : ℤ) =
      ∏ i ∈ T, (X (Sum.inr i) : MvPolynomial (ℕ ⊕ ℕ) ℤ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, X, monomial_mul_monomial, mul_one]
  unfold cutMonomial
  rw [← hl, ← hq, C_apply, monomial_mul_monomial, monomial_mul_monomial, zero_add]
  simp

/-- Specializing `q_i` to the indicator of `S` keeps exactly the cut sets contained in `S`. -/
theorem seam_specialize (L : ℕ) (S : Finset ℕ) :
    aeval (Sum.elim (fun m => (X m : MvPolynomial ℕ ℤ)) (fun i => if i ∈ S then 1 else 0))
        (seamPoly L) =
      ∑ T ∈ (Finset.Icc 1 (L - 1)).powerset,
        if T ⊆ S then
          (-1 : MvPolynomial ℕ ℤ) ^ T.card * ((runLens L T).map fun m => X m).prod
        else 0 := by
  unfold seamPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [monomial_cut, map_mul, map_mul, aeval_C, map_prod, map_list_prod, List.map_map]
  simp only [Sum.elim_inr, Sum.elim_inl, aeval_X, Function.comp_def]
  have hq : ∏ i ∈ T, (if i ∈ S then (1 : MvPolynomial ℕ ℤ) else 0) = if T ⊆ S then 1 else 0 := by
    rw [Finset.prod_ite_zero]
    simp [Finset.subset_iff]
  rw [hq]
  by_cases h : T ⊆ S <;> simp [h]

end SkewRibbonPeriod
