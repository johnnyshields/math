/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ExchangeW
import SkewRibbonCuts.Prefix
import SkewRibbonCoarsenings.Coordinates
import SkewRibbonCoarsenings.Seam

/-!
# The exchange of prefixes

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:exchange` (`lem:exchange`).

For any two words `L, H` the pairs of prefixes `[L, H]` and `[H, L]` with first weight in a
component of the graph are equinumerous, for each multiset of parts.  Here the statement is the
polynomial identity, under the hereditary component property of the edge distances `A` (which the
births satisfy, `hcp_births`); no property of the births beyond that is used.

The proof is a counting induction, not a bijection, in `SkewRibbonCuts.ExchangeW`, for parts
weighted by their length and offset.  Here the weight of a part of length `g` is the monomial
`part g`, and `prefPoly` agrees with the generating function of `ExchangeW` (`prefPoly_eq_gf`).
-/

namespace SkewRibbonCuts
namespace Exchange

open SkewRibbonCoarsenings Finset

/-- Removing the last stop of a prefix. -/
lemma sum_powerset_gaps (a : ℕ) :
    ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x ∧ x < a) →
      ∑ U ∈ S.powerset, (AddMonoidAlgebra.single (gaps a U) 1 : Poly) =
        part a + ∑ x ∈ S, part (a - x) *
          ∑ U ∈ (S.filter (· < x)).powerset, (AddMonoidAlgebra.single (gaps x U) 1 : Poly) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp [part, gaps_empty]
  | insert m s hm ih =>
    intro hS
    have hms : m ∉ s := fun h => lt_irrefl _ (hm m h)
    have hma : m < a := (hS m (mem_insert_self m s)).2
    have hs : ∀ x ∈ s, 0 < x ∧ x < a := fun x hx => hS x (mem_insert_of_mem hx)
    rw [Finset.sum_powerset_insert hms, ih hs, Finset.sum_insert hms]
    have h1 : (insert m s).filter (· < m) = s := by
      ext z; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · omega
        · exact h
      · intro h; exact ⟨Or.inr h, hm z h⟩
    have h2 : ∀ x ∈ s, (insert m s).filter (· < x) = s.filter (· < x) := by
      intro x hx; ext z; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · have := hm x hx; omega
        · exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
    have h3 : ∑ U ∈ s.powerset, (AddMonoidAlgebra.single (gaps a (insert m U)) 1 : Poly) =
        part (a - m) * ∑ U ∈ s.powerset, (AddMonoidAlgebra.single (gaps m U) 1 : Poly) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [part_mul_single, gaps_insert_max hma (fun z hz => hm z (mem_powerset.1 hU hz))]
    have h4 : ∑ x ∈ s, part (a - x) *
        ∑ U ∈ ((insert m s).filter (· < x)).powerset,
          (AddMonoidAlgebra.single (gaps x U) 1 : Poly) =
        ∑ x ∈ s, part (a - x) *
          ∑ U ∈ (s.filter (· < x)).powerset, (AddMonoidAlgebra.single (gaps x U) 1 : Poly) :=
      Finset.sum_congr rfl fun x hx => by rw [h2 x hx]
    rw [h3, h1, h4]
    ring

open Classical in
/-- The last-stop recursion of `prefPoly`. -/
lemma prefPoly_succ (P : Finset ℕ) (n : ℕ) :
    prefPoly P (n + 1) =
      if n + 1 ∈ P then ∑ x ∈ range (n + 1), prefPoly P x * part (n + 1 - x) else 0 := by
  by_cases hn : n + 1 ∈ P
  · simp only [hn, ↓reduceIte]
    have hS : ∀ x ∈ P.filter (fun x => 0 < x ∧ x < n + 1), 0 < x ∧ x < n + 1 := fun x hx =>
      (mem_filter.1 hx).2
    have hL : prefPoly P (n + 1) =
        ∑ U ∈ (P.filter (fun x => 0 < x ∧ x < n + 1)).powerset,
          (AddMonoidAlgebra.single (gaps (n + 1) U) 1 : Poly) := by
      simp only [prefPoly, Nat.succ_ne_zero, hn, ↓reduceIte]
    have key : ∀ F : ℕ → Poly, ∑ x ∈ P.filter (fun x => 0 < x ∧ x < n + 1), F x =
        ∑ x ∈ range (n + 1), if 0 < x ∧ x ∈ P then F x else 0 := by
      intro F
      have hf : P.filter (fun x => 0 < x ∧ x < n + 1) =
          (range (n + 1)).filter (fun x => 0 < x ∧ x ∈ P) := by
        ext x; simp only [mem_filter, mem_range]; tauto
      rw [hf, Finset.sum_filter]
    rw [hL, sum_powerset_gaps _ _ hS,
      key (fun x => part (n + 1 - x) * ∑ U ∈ ((P.filter (fun x => 0 < x ∧ x < n + 1)).filter
        (· < x)).powerset, (AddMonoidAlgebra.single (gaps x U) 1 : Poly)),
      Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
    simp only [prefPoly, ↓reduceIte, lt_irrefl, false_and, add_zero, one_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := mem_range.1 hi
    by_cases hx : i + 1 ∈ P
    · simp only [hx, Nat.succ_ne_zero, Nat.succ_pos, true_and, ↓reduceIte]
      have : (P.filter (fun x => 0 < x ∧ x < n + 1)).filter (· < i + 1) =
          P.filter (fun y => 0 < y ∧ y < i + 1) := by
        ext z; simp only [mem_filter]; constructor
        · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
      rw [this, mul_comm]
    · simp [hx]
  · simp only [prefPoly, Nat.succ_ne_zero, hn, ↓reduceIte]

lemma prefPoly_eq_gf (P : Finset ℕ) (a : ℕ) :
    prefPoly P a = gfw (fun g _ => part g) (· ∈ P) 0 a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero => simp [prefPoly, gfw_zero]
    | succ n =>
      rw [prefPoly_succ, gfw_succ]
      by_cases hn : n + 1 ∈ P
      · simp only [hn, ↓reduceIte]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ih x (by simpa using hx)]
      · simp only [hn, ↓reduceIte]

end Exchange

/-- `lem:exchange`, abstract form: if the words `L, H` have the hereditary component property for
the edge distances `A` up to `t`, then for every union `K` of components of the graph on
`{0, …, t}`, the pairs `[L, H]` and `[H, L]` with first weight in `K` have the same generating
polynomial.  No positivity of the distances is assumed: a distance `0` adds no edge between
distinct points. -/
theorem exchange_abstract {A L H : Finset ℕ} {t : ℕ}
    (h : HCP A L H t) {K : Finset ℕ} (hK : IsClosed A t K) :
    joinPoly L H t K = joinPoly H L t K := by
  have := Exchange.joinW_exchange h hK (fun g _ => part g) (fun _ _ _ _ _ _ => rfl)
  simpa only [Exchange.joinW, joinPoly, Exchange.pfxW, Exchange.prefPoly_eq_gf] using this

/-- `lem:exchange`: for any `P, Q` and every union `K` of components of `H_t`, the generating
polynomials of `J_P(K)` and `J_Q(K)` agree.

  **Differs from the paper's route.** The paper builds a recursive bijection of prefixes `\mathcal
  E`; here the identity of generating polynomials is proved by a counting induction on the
  remaining weight, over pairs of masks that are conjunctions of original bits at offsets joined
  to `0`. The corresponding list bijection is `Exchange.exchange` in `RecursiveExchange`. -/
theorem exchange_births (P Q : Finset ℕ) (t : ℕ) {K : Finset ℕ}
    (hK : IsClosed (births P Q t) t K) : joinPoly P Q t K = joinPoly Q P t K :=
  exchange_abstract (hcp_births P Q t) hK

/-! ### Non-vacuity -/

lemma Exchange.reach_empty {t a b : ℕ} (h : Reach (∅ : Finset ℕ) t a b) : a = b := by
  induction h with
  | refl => rfl
  | tail _ hb ih =>
    obtain ⟨_, _, d, hd, _⟩ := hb
    simp at hd

/-- The hypotheses of `exchange_abstract` are satisfiable with `0` and `t` in different components
and the first-weight set not stable under the reflection `a ↦ t - a`. -/
example : (∀ d ∈ (∅ : Finset ℕ), 1 ≤ d) ∧ HCP ∅ {1} {1} 1 ∧ IsClosed ∅ 1 {0} ∧
    ¬ Reach (∅ : Finset ℕ) 1 0 1 ∧ ({0} : Finset ℕ) ≠ (({0} : Finset ℕ).image (1 - ·)) := by
  refine ⟨by simp, ?_, ?_, fun h => by simpa using Exchange.reach_empty h, by decide⟩
  · intro tt _ a b _ _ _ _ hab
    have := Exchange.reach_empty hab
    subst this
    simp
  · refine ⟨by simp, ?_⟩
    intro a ha b _ hab
    have := Exchange.reach_empty hab
    subst this
    exact ha

end SkewRibbonCuts
