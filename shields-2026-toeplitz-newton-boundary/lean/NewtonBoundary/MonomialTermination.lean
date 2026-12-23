/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MonomialRestriction
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The cancellation recursion terminates

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
termination clause of `eq:appNF-adapted-orders`: "what terminates the process is dimension rather
than the size of that set, since every enlargement follows such a deliberate restriction, on whose
components the complex dimension drops, so a chain has at most `\dim\Sigma \le d` strict
restrictions".

`MonomialRestriction` proves the recursion's *step*.  This file proves that it stops, and by a
route the paper does not take.  Along a monomial scaling the leading functions are **polynomials**
(`MonomialOrder.levelSum_eq_sum` makes each a finite sum of monomials, and `levelPoly` is that
polynomial as an element of `MvPolynomial (Fin d) ℂ`), so the strata cut out by their vanishing are
*algebraic*, not merely analytic.  A strictly descending chain of algebraic sets is a strictly
ascending chain of vanishing ideals in `MvPolynomial (Fin d) ℂ`, which is Noetherian by the Hilbert
basis theorem, so no such chain is infinite.

Noetherianity replaces the whole dimension theory here, and the chain condition is what the
recursion actually consumes.  The paper's *bound* `\dim\Sigma \le d` is `length_le_of_isPrime_chain`
and needs one thing more: the strata must be **irreducible**, which is the paper's own restriction
to components and enters here as primality of the vanishing ideal.  For a reducible set a strict
inclusion can preserve dimension, so without that hypothesis the chain is finite but unbounded.
Mathlib carries no dimension of an algebraic set, but it does carry the Krull dimension of
`MvPolynomial (Fin d) ℂ`, which is `d`, and a chain of irreducible strata is a chain of primes.

The scope is the monomial scaling and nothing wider.  Along the general regular path
`eq:appNF-regular-path` the leading functions are analytic rather than polynomial — the `ε_{ℓ,n}`
contribute analytic coefficients — so their zero sets are analytic and this argument does not
reach them.

Sorry-free.
-/

open Complex Filter Topology MvPolynomial

namespace NewtonBoundary

variable {d : ℕ}

/-! ### The leading function as a polynomial -/

open scoped Classical in
/-- The leading function `A_w` as an element of `MvPolynomial (Fin d) ℂ`.  `levelSum` is its value;
what this adds is that the zero set of a leading function is an *algebraic* set. -/
noncomputable def levelPoly {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (a : (Fin d → ℕ) → ℂ) (w : ℝ) :
    MvPolynomial (Fin d) ℂ :=
  ∑ κ ∈ (paramWeight_eq_finite hμ w).toFinset, C (a κ) * ∏ ℓ, X ℓ ^ κ ℓ

theorem aeval_levelPoly {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ) (a : (Fin d → ℕ) → ℂ) (w : ℝ)
    (lam : Fin d → ℂ) : aeval lam (levelPoly hμ a w) = levelSum a μ w lam := by
  classical
  rw [levelPoly, levelSum_eq_sum hμ a w lam, map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [map_mul, aeval_C, map_prod, paramMono]
  simp

/-! ### Algebraic subsets of the parameter space -/

/-- A set cut out by polynomial equations.  Every stratum the recursion produces is one, because
it starts at `ℂ^d` and each step intersects with the zero set of a leading function. -/
def IsAlgebraicSet (S : Set (Fin d → ℂ)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin d) ℂ), S = zeroLocus ℂ I

theorem isAlgebraicSet_univ : IsAlgebraicSet (Set.univ : Set (Fin d → ℂ)) :=
  ⟨⊥, by rw [zeroLocus_bot]; rfl⟩

/-- The zero locus of a sup is the intersection of the zero loci. -/
theorem zeroLocus_sup (I J : Ideal (MvPolynomial (Fin d) ℂ)) :
    zeroLocus ℂ (I ⊔ J) = zeroLocus ℂ I ∩ zeroLocus ℂ J := by
  refine Set.Subset.antisymm
    (Set.subset_inter (zeroLocus_anti_mono le_sup_left) (zeroLocus_anti_mono le_sup_right))
    fun x hx => ?_
  have hI : I ≤ vanishingIdeal ℂ ({x} : Set (Fin d → ℂ)) :=
    le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr hx.1)
  have hJ : J ≤ vanishingIdeal ℂ ({x} : Set (Fin d → ℂ)) :=
    le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr hx.2)
  exact Set.singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr (sup_le hI hJ))

/-- Cutting an algebraic set by the vanishing of a leading function leaves an algebraic set. -/
theorem IsAlgebraicSet.inter_levelSum {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ)
    {S : Set (Fin d → ℂ)} (hS : IsAlgebraicSet S) (a : (Fin d → ℕ) → ℂ) (w : ℝ) :
    IsAlgebraicSet (S ∩ {lam : Fin d → ℂ | levelSum a μ w lam = 0}) := by
  obtain ⟨I, rfl⟩ := hS
  refine ⟨I ⊔ Ideal.span {levelPoly hμ a w}, ?_⟩
  rw [zeroLocus_sup]
  congr 1
  rw [Ideal.span, zeroLocus_span]
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  rw [aeval_levelPoly]

/-- A set cut out by polynomials is the zero locus of its own vanishing ideal. -/
theorem IsAlgebraicSet.zeroLocus_vanishingIdeal {S : Set (Fin d → ℂ)} (hS : IsAlgebraicSet S) :
    zeroLocus ℂ (vanishingIdeal ℂ S) = S := by
  obtain ⟨I, rfl⟩ := hS
  exact Set.Subset.antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I))
    (zeroLocus_vanishingIdeal_le _)

/-! ### The chain condition -/

/-- **No infinite strictly descending chain of algebraic sets.**  Hilbert's basis theorem makes
`MvPolynomial (Fin d) ℂ` Noetherian, so the vanishing ideals stabilize, and an algebraic set is
recovered from its vanishing ideal. -/
theorem not_strictAnti_isAlgebraicSet (S : ℕ → Set (Fin d → ℂ))
    (hclosed : ∀ i, IsAlgebraicSet (S i)) (hstrict : ∀ i, S (i + 1) ⊂ S i) : False := by
  have hanti : ∀ i j : ℕ, i ≤ j → S j ⊆ S i := by
    intro i j hij
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ k ih =>
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact (hstrict k).1.trans (ih (Nat.lt_succ_iff.mp h))
      · rw [Nat.le_antisymm hij h]
  let f : ℕ →o Ideal (MvPolynomial (Fin d) ℂ) :=
    ⟨fun i => vanishingIdeal ℂ (S i), fun i j hij => vanishingIdeal_anti_mono (hanti i j hij)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  have heq : S n = S (n + 1) := by
    rw [← (hclosed n).zeroLocus_vanishingIdeal, ← (hclosed (n + 1)).zeroLocus_vanishingIdeal]
    exact congrArg _ (hn (n + 1) (Nat.le_succ n))
  exact absurd heq.symm (hstrict n).ne

/-! ### The recursion of `eq:appNF-adapted-orders` -/

/-- **The cancellation recursion terminates.**  A chain of strata, each cut from the last by a
leading function that does *not* vanish identically on it, cannot be infinite.  The hypothesis
`hne` is what `MonomialRestriction.exists_levelSum_paramOrderOn_ne_zero` supplies at each stage,
and the coefficient family and the weight are arbitrary — a restriction may raise `ν♯` and bring
new indices into the stratification, which is why nothing here is uniform in them. -/
theorem not_infinite_cancellation_chain {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ)
    (S : ℕ → Set (Fin d → ℂ)) (hS0 : IsAlgebraicSet (S 0))
    (a : ℕ → (Fin d → ℕ) → ℂ) (w : ℕ → ℝ)
    (hstep : ∀ i, S (i + 1) = S i ∩ {lam : Fin d → ℂ | levelSum (a i) μ (w i) lam = 0})
    (hne : ∀ i, ∃ lam ∈ S i, levelSum (a i) μ (w i) lam ≠ 0) : False := by
  have hclosed : ∀ i, IsAlgebraicSet (S i) := by
    intro i
    induction i with
    | zero => exact hS0
    | succ k ih => rw [hstep k]; exact ih.inter_levelSum hμ _ _
  refine not_strictAnti_isAlgebraicSet S hclosed fun i => ?_
  obtain ⟨lam, hlamS, hlamne⟩ := hne i
  rw [hstep i]
  exact ⟨Set.inter_subset_left, fun hsub => hlamne (hsub hlamS).2⟩

/-- The recursion as `MonomialRestriction` builds it: at each stage the stratum is cut by the
leading function at the *recomputed* order.  Only the non-degeneracy of the starting family is
assumed, the rest being `exists_levelSum_paramOrderOn_ne_zero`. -/
theorem not_infinite_paramOrderOn_chain {μ : Fin d → ℝ} (hμ : ∀ ℓ, 0 < μ ℓ)
    (S : ℕ → Set (Fin d → ℂ)) (hS0 : IsAlgebraicSet (S 0)) (a : ℕ → (Fin d → ℕ) → ℂ)
    (hstep : ∀ i, S (i + 1)
      = S i ∩ {lam : Fin d → ℂ | levelSum (a i) μ (paramOrderOn μ (a i) (S i)) lam = 0})
    (hlive : ∀ i, ∃ w : ℝ, ∃ lam ∈ S i, levelSum (a i) μ w lam ≠ 0) : False := by
  refine not_infinite_cancellation_chain hμ S hS0 a
    (fun i => paramOrderOn μ (a i) (S i)) hstep fun i => ?_
  obtain ⟨w, hw⟩ := hlive i
  exact exists_levelSum_paramOrderOn_ne_zero hμ hw

/-! ### The paper's bound on the chain

The paper does not merely say the recursion stops: it bounds a chain of strict restrictions by
`\dim\Sigma \le d`, "since every enlargement follows such a deliberate restriction, on whose
components the complex dimension drops".  The components are what make the bound true — for a
reducible set a strict inclusion need not drop dimension — and the algebraic form of "irreducible
closed set" is that the vanishing ideal is prime.  With that hypothesis the chain is a chain of
primes in `MvPolynomial (Fin d) ℂ`, whose Krull dimension is `d`, and the paper's bound is
`Order.LTSeries.length_le_krullDim`. -/

/-- A polynomial vanishing at every point of `ℂ^d` is zero, so all of `ℂ^d` is an irreducible
algebraic set and a chain can start there. -/
theorem vanishingIdeal_univ : vanishingIdeal ℂ (Set.univ : Set (Fin d → ℂ)) = ⊥ := by
  refine le_antisymm (fun p hp => ?_) bot_le
  refine Ideal.mem_bot.mpr (MvPolynomial.funext fun x => ?_)
  have hx := hp x (Set.mem_univ x)
  rw [MvPolynomial.aeval_eq_eval] at hx
  rw [hx, map_zero]

theorem isPrime_vanishingIdeal_univ :
    (vanishingIdeal ℂ (Set.univ : Set (Fin d → ℂ))).IsPrime := by
  rw [vanishingIdeal_univ]
  exact Ideal.isPrime_bot

/-- The Krull dimension of the parameter space's coordinate ring is `d`. -/
theorem ringKrullDim_mvPolynomial :
    ringKrullDim (MvPolynomial (Fin d) ℂ) = (d : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add]
  rfl

/-- **The paper's bound.**  A chain of irreducible algebraic strata, each properly inside the last,
has at most `d` steps.  This is `\dim\Sigma \le d` with the analytic dimension replaced by the
Krull dimension of `MvPolynomial (Fin d) ℂ`, and the paper's "components" by the primality of the
vanishing ideal — without it the bound is false, a strict inclusion of reducible sets being able to
preserve dimension. -/
theorem length_le_of_isPrime_chain (L : ℕ) (S : Fin (L + 1) → Set (Fin d → ℂ))
    (hclosed : ∀ i, IsAlgebraicSet (S i))
    (hprime : ∀ i, (vanishingIdeal ℂ (S i)).IsPrime)
    (hstrict : ∀ i : Fin L, S i.succ ⊂ S i.castSucc) : L ≤ d := by
  have hlt : ∀ i : Fin L, vanishingIdeal ℂ (S i.castSucc) < vanishingIdeal ℂ (S i.succ) := by
    intro i
    refine lt_of_le_of_ne (vanishingIdeal_anti_mono (hstrict i).1) fun heq => ?_
    refine absurd ?_ (hstrict i).ne
    rw [← (hclosed i.succ).zeroLocus_vanishingIdeal,
      ← (hclosed i.castSucc).zeroLocus_vanishingIdeal, heq]
  let p : LTSeries (PrimeSpectrum (MvPolynomial (Fin d) ℂ)) :=
    { length := L
      toFun := fun i => ⟨vanishingIdeal ℂ (S i), hprime i⟩
      step := fun i => hlt i }
  have hle : (L : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin d) ℂ) := by
    simpa [ringKrullDim, p] using Order.LTSeries.length_le_krullDim p
  rw [ringKrullDim_mvPolynomial] at hle
  exact_mod_cast hle

/-! ### The one-parameter analytic case

Everything above is algebraic, and that is what confines it to a monomial scaling: along the
general regular path `eq:appNF-regular-path` the `ε_{ℓ,n}` contribute analytic coefficients, so
the leading functions are analytic and their zero sets are not cut out by polynomials.

In **one** parameter the algebra is not needed.  A leading function analytic on a preconnected
open set and not identically zero there is nonzero off a *discrete* subset — the identity theorem
— and that discrete subset is exactly what the paper means by a "proper analytic subset".  The
paper's own applications run along one-parameter objects (the weighted scaling is a one-parameter
group, `eq:appNF-regular-path` is a path), so this is the case they use rather than a toy.

The chain bound follows in the same case and for the same reason the paper gives.  A restriction
is to an *irreducible* component, and the irreducible components of a discrete subset of `ℂ` are
its points; a leading function not identically zero on a point is nonzero at it, so the stratum
after it is empty.  A chain therefore has at most one strict restriction, which is `\dim\Sigma \le
d` at `d = 1`.

What this does **not** reach is `d ≥ 2` analytically: there a proper analytic subset is not
discrete, its components are positive-dimensional, and bounding the chain needs the dimension
theory of analytic sets — Rückert's basis theorem or an equivalent — which Mathlib does not have.
-/

/-- **The generic stratum of an analytic leading function.**  Not identically zero on a
preconnected open `U` means nonzero off a discrete subset of it: the analytic counterpart of
`isOpen_levelSum_ne_zero`, and the precise sense in which a cancellation stratum is *proper*. -/
theorem codiscrete_generic_of_analytic {U : Set ℂ} (hU : IsPreconnected U)
    {γ : ℂ → ℂ} (hγ : AnalyticOnNhd ℂ γ U) (hne : ∃ z ∈ U, γ z ≠ 0) :
    ∀ᶠ z in Filter.codiscreteWithin U, γ z ≠ 0 := by
  rcases hγ.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with h | h
  · obtain ⟨z, hzU, hz⟩ := hne
    exact absurd (h hzU) hz
  · exact h

/-- **The chain stops at a point.**  A leading function not identically zero on a one-point
stratum is nonzero there, so the stratum it cuts out is empty.  With the previous theorem this is
the paper's bound at `d = 1`: one strict restriction reaches a point, and no second one follows. -/
theorem inter_zeroSet_singleton_eq_empty {γ : ℂ → ℂ} {p : ℂ} (h : γ p ≠ 0) :
    ({p} : Set ℂ) ∩ {z : ℂ | γ z = 0} = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  exact h

/-- The two together, as the recursion consumes them: from a one-point stratum on which the
leading function does not vanish identically, there is no next stratum at all. -/
theorem no_next_stratum_of_singleton {γ : ℂ → ℂ} {p : ℂ} {S : Set ℂ} (hS : S = {p})
    (hne : ∃ z ∈ S, γ z ≠ 0) : S ∩ {z : ℂ | γ z = 0} = ∅ := by
  obtain ⟨z, hzS, hz⟩ := hne
  rw [hS] at hzS ⊢
  rw [Set.mem_singleton_iff] at hzS
  subst hzS
  exact inter_zeroSet_singleton_eq_empty hz

end NewtonBoundary
