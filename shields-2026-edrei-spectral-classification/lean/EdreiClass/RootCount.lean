/-
# Exact degrees, exact root counts, and circular rigidity

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix C
«A finite cross-rank counterexample» (`app:operators`, `prop:app-cross-rank`) and
§7 «Meromorphic exterior asymptotics» (`sec:exterior-asymptotics`,
`lem:circular-rigidity`, `eq:angular-monotone`, `lem:radial-rank`).

`CrossRank` proves `prop:app-cross-rank` with two counts weakened: the degree of
`P_{10,3}` is bounded rather than computed, and the window is shown to hold *at
least* two zeros of `P_{10,1}`.  Both weakenings are removed here, and neither
needs Sturm's theorem.

`natDegree_pRank3` upgrades `natDegree_pRank3_le` to the equality
`deg P_{10,3} = 7`: seven distinct zeros are exhibited, which forces the degree
up to meet the bound coming down.  `natDegree_pRank1` gives `deg P_{10,1} = 9`
from the leading coefficient of the pencil, `coeff_n B_n = d_1^n`, with no
arithmetic on the polynomial at all.

`cross_rank_counterexample_exact` then closes the count.  Nine zeros of
`P_{10,1}` are located, seven of them in brackets that clear the whole region
`(4/5, 24/25)` where the window's endpoints lie; since the degree is exactly
nine, those nine are all of them, and only two sit in the window.  The same
argument run on `P_{10,3}` supplies adjacency, so the window is a genuine gap
between consecutive zeros.

The evaluation chains are re-derived rather than imported: `CrossRank` marks its
coefficient values and sign lemmas `private`.  Both chains are shorter than the
one there, a bracket being allowed to skip a point whose sign repeats and the
zero at the self-dual point `p = 1/2` being absorbed into a bracket rather than
evaluated on the nose.

`circular_rigidity` then proves `lem:circular-rigidity` for the finite-parameter
symbol of `eq:fAC`, which `Rigidity` carries as the hypothesis `hcirc` of its
`eq_of_levelFn_eq_zero_of_norm_eq`; `RootCount`'s theorem of that name is the same
statement with the hypothesis discharged.  The route replaces the derivative of
`eq:angular-monotone` by an algebraic identity: `sq_norm_numerA` and
`sq_norm_denomC` show the squared modulus of each side of `eq:fAC` to depend on
`z` only through `‖z‖` and `Re z`, strictly decreasing in `Re z` for a numerator
factor and strictly increasing for a denominator one, so no trigonometry and no
differentiation enter.

This closes the second of the three steps `lem:radial-rank` draws from §7.  Its
rank arithmetic proper is not formalized *here*, and no result below claims it —
it is in `RadialRank`, which proves the count stability along the level parameter
by Rouché and the coalescence bookkeeping outright.  The argument-principle
read-out for a non-factored `g_{c'}` is `ArgPrinciple`, and the critical level is
`CriticalLevel`, so `lem:radial-rank` is unconditional there.

Sorry-free.
-/
import EdreiClass.CrossRank
import EdreiClass.Rigidity
import Shields.Analysis.Complex.PickRigidity

open scoped BigOperators

namespace EdreiClass

namespace RootCount

open CrossRank

/-! ### The symbol coefficients at `q = 1/2`

`CrossRank`'s values are `private`, so the ones the recurrence consumes are
re-derived from the public `dCoef`. -/

private theorem dVal_zero : dCoef 0 = 1 := by
  norm_num [dCoef, qPoch]

private theorem dVal_one : dCoef 1 = 4 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_two : dCoef 2 = 8 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_three : dCoef 3 = 80 / 7 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_four : dCoef 4 = 96 / 7 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_five : dCoef 5 = 3264 / 217 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_six : dCoef 6 = 23936 / 1519 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_seven : dCoef 7 = 3111680 / 192913 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_eight : dCoef 8 = 3148288 / 192913 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_nine : dCoef 9 = 1618220032 / 98578543 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_ten : dCoef 10 = 50311931904 / 3055934833 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_eleven : dCoef 11 = 103139460403200 / 6255498603151 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dVal_twelve : dCoef 12 = 722505143132160 / 43788490222057 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

/-! ### `deg P_{10,1} = 9`

The leading coefficient of the pencil is `d_1^n`, so `B_10` has degree exactly
`10` and the quotient of `eq:Pnk` has degree exactly `9`.  No coefficient of
`P_{10,1}` is formed. -/

theorem natDegree_bPoly_ten : (bPoly 10).natDegree = 10 := by
  have hd : (dCoef 1) ^ 10 ≠ 0 := by rw [dVal_one]; norm_num
  exact pencilPoly_natDegree dCoef 10 (by norm_num) hd

theorem pRank1_ne_zero : pRank1 ≠ 0 := by
  intro h
  have hd := natDegree_bPoly_ten
  rw [bPoly_ten_eq_X_mul, h, mul_zero, Polynomial.natDegree_zero] at hd
  exact absurd hd (by norm_num)

/-- `deg P_{10,1} = 9`, exactly. -/
theorem natDegree_pRank1 : pRank1.natDegree = 9 := by
  have hd := natDegree_bPoly_ten
  rw [bPoly_ten_eq_X_mul, Polynomial.natDegree_X_mul pRank1_ne_zero] at hd
  omega

/-! ### The evaluation chain

The recurrence is read at a rational point as a linear chain, exactly as in
`CrossRank`; no coefficient of either polynomial is ever formed. -/

private theorem sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ]

private theorem bVal_rec (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (bPoly n).eval x
      = x * ∑ i ∈ Finset.range n,
          (-1 : ℝ) ^ (i + 2) * dCoef (i + 1) * (bPoly (n - (i + 1))).eval x := by
  rw [bPoly_eq_X_mul_cPoly n hn, Polynomial.eval_mul, Polynomial.eval_X, cPoly,
    Polynomial.eval_finsetSum, sum_Icc_one_eq_range]
  simp

private theorem bVal_zero (x : ℝ) : (bPoly 0).eval x = 1 := by
  rw [bPoly_zero, Polynomial.eval_one]

private theorem bVal_one (x : ℝ) :
    (bPoly 1).eval x = x * (4 * (bPoly 0).eval x) := by
  rw [bVal_rec 1 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one]
  ring

private theorem bVal_two (x : ℝ) :
    (bPoly 2).eval x = x * (4 * (bPoly 1).eval x - 8 * (bPoly 0).eval x) := by
  rw [bVal_rec 2 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two]
  ring

private theorem bVal_three (x : ℝ) :
    (bPoly 3).eval x
      = x * (4 * (bPoly 2).eval x - 8 * (bPoly 1).eval x
          + (80 / 7) * (bPoly 0).eval x) := by
  rw [bVal_rec 3 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three]
  ring

private theorem bVal_four (x : ℝ) :
    (bPoly 4).eval x
      = x * (4 * (bPoly 3).eval x - 8 * (bPoly 2).eval x
          + (80 / 7) * (bPoly 1).eval x - (96 / 7) * (bPoly 0).eval x) := by
  rw [bVal_rec 4 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four]
  ring

private theorem bVal_five (x : ℝ) :
    (bPoly 5).eval x
      = x * (4 * (bPoly 4).eval x - 8 * (bPoly 3).eval x
          + (80 / 7) * (bPoly 2).eval x - (96 / 7) * (bPoly 1).eval x
          + (3264 / 217) * (bPoly 0).eval x) := by
  rw [bVal_rec 5 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five]
  ring

private theorem bVal_six (x : ℝ) :
    (bPoly 6).eval x
      = x * (4 * (bPoly 5).eval x - 8 * (bPoly 4).eval x
          + (80 / 7) * (bPoly 3).eval x - (96 / 7) * (bPoly 2).eval x
          + (3264 / 217) * (bPoly 1).eval x - (23936 / 1519) * (bPoly 0).eval x) := by
  rw [bVal_rec 6 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six]
  ring

private theorem bVal_seven (x : ℝ) :
    (bPoly 7).eval x
      = x * (4 * (bPoly 6).eval x - 8 * (bPoly 5).eval x
          + (80 / 7) * (bPoly 4).eval x - (96 / 7) * (bPoly 3).eval x
          + (3264 / 217) * (bPoly 2).eval x - (23936 / 1519) * (bPoly 1).eval x
          + (3111680 / 192913) * (bPoly 0).eval x) := by
  rw [bVal_rec 7 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six, dVal_seven]
  ring

private theorem bVal_eight (x : ℝ) :
    (bPoly 8).eval x
      = x * (4 * (bPoly 7).eval x - 8 * (bPoly 6).eval x
          + (80 / 7) * (bPoly 5).eval x - (96 / 7) * (bPoly 4).eval x
          + (3264 / 217) * (bPoly 3).eval x - (23936 / 1519) * (bPoly 2).eval x
          + (3111680 / 192913) * (bPoly 1).eval x
          - (3148288 / 192913) * (bPoly 0).eval x) := by
  rw [bVal_rec 8 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six, dVal_seven, dVal_eight]
  ring

private theorem bVal_nine (x : ℝ) :
    (bPoly 9).eval x
      = x * (4 * (bPoly 8).eval x - 8 * (bPoly 7).eval x
          + (80 / 7) * (bPoly 6).eval x - (96 / 7) * (bPoly 5).eval x
          + (3264 / 217) * (bPoly 4).eval x - (23936 / 1519) * (bPoly 3).eval x
          + (3111680 / 192913) * (bPoly 2).eval x
          - (3148288 / 192913) * (bPoly 1).eval x
          + (1618220032 / 98578543) * (bPoly 0).eval x) := by
  rw [bVal_rec 9 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six, dVal_seven, dVal_eight, dVal_nine]
  ring

private theorem bVal_ten (x : ℝ) :
    (bPoly 10).eval x
      = x * (4 * (bPoly 9).eval x - 8 * (bPoly 8).eval x
          + (80 / 7) * (bPoly 7).eval x - (96 / 7) * (bPoly 6).eval x
          + (3264 / 217) * (bPoly 5).eval x - (23936 / 1519) * (bPoly 4).eval x
          + (3111680 / 192913) * (bPoly 3).eval x
          - (3148288 / 192913) * (bPoly 2).eval x
          + (1618220032 / 98578543) * (bPoly 1).eval x
          - (50311931904 / 3055934833) * (bPoly 0).eval x) := by
  rw [bVal_rec 10 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six, dVal_seven, dVal_eight, dVal_nine,
    dVal_ten]
  ring

private theorem bVal_eleven (x : ℝ) :
    (bPoly 11).eval x
      = x * (4 * (bPoly 10).eval x - 8 * (bPoly 9).eval x
          + (80 / 7) * (bPoly 8).eval x - (96 / 7) * (bPoly 7).eval x
          + (3264 / 217) * (bPoly 6).eval x - (23936 / 1519) * (bPoly 5).eval x
          + (3111680 / 192913) * (bPoly 4).eval x
          - (3148288 / 192913) * (bPoly 3).eval x
          + (1618220032 / 98578543) * (bPoly 2).eval x
          - (50311931904 / 3055934833) * (bPoly 1).eval x
          + (103139460403200 / 6255498603151) * (bPoly 0).eval x) := by
  rw [bVal_rec 11 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six, dVal_seven, dVal_eight, dVal_nine,
    dVal_ten, dVal_eleven]
  ring

private theorem bVal_twelve (x : ℝ) :
    (bPoly 12).eval x
      = x * (4 * (bPoly 11).eval x - 8 * (bPoly 10).eval x
          + (80 / 7) * (bPoly 9).eval x - (96 / 7) * (bPoly 8).eval x
          + (3264 / 217) * (bPoly 7).eval x - (23936 / 1519) * (bPoly 6).eval x
          + (3111680 / 192913) * (bPoly 5).eval x
          - (3148288 / 192913) * (bPoly 4).eval x
          + (1618220032 / 98578543) * (bPoly 3).eval x
          - (50311931904 / 3055934833) * (bPoly 2).eval x
          + (103139460403200 / 6255498603151) * (bPoly 1).eval x
          - (722505143132160 / 43788490222057) * (bPoly 0).eval x) := by
  rw [bVal_rec 12 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dVal_one,
    dVal_two, dVal_three, dVal_four, dVal_five, dVal_six, dVal_seven, dVal_eight, dVal_nine,
    dVal_ten, dVal_eleven, dVal_twelve]
  ring

/-! ### Sign transfer across the factor `p^k` of `eq:Pnk` -/

private theorem pRank3_neg {x : ℝ} (hx : 0 < x) (h : dMinor.eval x < 0) :
    pRank3.eval x < 0 := by
  rw [dMinor_eval_eq] at h
  by_contra hc
  rw [not_lt] at hc
  exact absurd h (not_lt.2 (mul_nonneg (pow_pos hx 3).le hc))

private theorem pRank3_pos {x : ℝ} (hx : 0 < x) (h : 0 < dMinor.eval x) :
    0 < pRank3.eval x := by
  rw [dMinor_eval_eq] at h
  by_contra hc
  rw [not_lt] at hc
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (pow_pos hx 3).le hc))

private theorem pRank1_neg {x : ℝ} (hx : 0 < x) (h : (bPoly 10).eval x < 0) :
    pRank1.eval x < 0 := by
  rw [bPoly_ten_eval_eq] at h
  by_contra hc
  rw [not_lt] at hc
  exact absurd h (not_lt.2 (mul_nonneg hx.le hc))

private theorem pRank1_pos {x : ℝ} (hx : 0 < x) (h : 0 < (bPoly 10).eval x) :
    0 < pRank1.eval x := by
  rw [bPoly_ten_eval_eq] at h
  by_contra hc
  rw [not_lt] at hc
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hx.le hc))

/-! ### Roots from the intermediate value theorem -/

private theorem exists_root_Ioo {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) : ∃ c ∈ Set.Ioo a b, p.IsRoot c := by
  obtain ⟨c, hc, hc0⟩ :=
    intermediate_value_Ioo hab.le p.continuous.continuousOn (Set.mem_Ioo.2 ⟨ha, hb⟩)
  exact ⟨c, hc, hc0⟩

private theorem exists_root_Ioo' {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.IsRoot c := by
  obtain ⟨c, hc, hc0⟩ :=
    intermediate_value_Ioo' hab.le p.continuous.continuousOn (Set.mem_Ioo.2 ⟨hb, ha⟩)
  exact ⟨c, hc, hc0⟩

/-! ### Counting distinct roots

A strictly increasing list of roots pins the degree from below, and once it
meets the bound from above the list is the whole root set. -/

private theorem card_insert_of_lt_all {a : ℝ} {S : Finset ℝ} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun hm => absurd (h a hm) (lt_irrefl a)

private theorem card_chain_seven {a b c d e f g : ℝ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) (h5 : e < f) (h6 : f < g) :
    ({a, b, c, d, e, f, g} : Finset ℝ).card = 7 := by
  rw [card_insert_of_lt_all (a := a) (S := ({b, c, d, e, f, g} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith),
    card_insert_of_lt_all (a := b) (S := ({c, d, e, f, g} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith),
    card_insert_of_lt_all (a := c) (S := ({d, e, f, g} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> linarith),
    card_insert_of_lt_all (a := d) (S := ({e, f, g} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> linarith),
    card_insert_of_lt_all (a := e) (S := ({f, g} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> linarith),
    card_insert_of_lt_all (a := f) (S := ({g} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        rcases hx with rfl
        linarith),
    Finset.card_singleton]

private theorem card_chain_nine {a b c d e f g h i : ℝ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) (h5 : e < f) (h6 : f < g) (h7 : g < h) (h8 : h < i) :
    ({a, b, c, d, e, f, g, h, i} : Finset ℝ).card = 9 := by
  rw [card_insert_of_lt_all (a := a) (S := ({b, c, d, e, f, g, h, i} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith),
    card_insert_of_lt_all (a := b) (S := ({c, d, e, f, g, h, i} : Finset ℝ)) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith),
    card_chain_seven h3 h4 h5 h6 h7 h8]

/-- A strictly increasing list of roots whose length meets the degree is the
whole root set. -/
private theorem roots_toFinset_eq {p : Polynomial ℝ} (hp : p ≠ 0) {S : Finset ℝ}
    (hroot : ∀ x ∈ S, p.IsRoot x) (hcard : p.natDegree ≤ S.card) :
    S = p.roots.toFinset := by
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨hp, hroot x hx⟩)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hcard)

private theorem card_le_natDegree {p : Polynomial ℝ} (hp : p ≠ 0) {S : Finset ℝ}
    (hroot : ∀ x ∈ S, p.IsRoot x) : S.card ≤ p.natDegree := by
  refine Polynomial.card_le_degree_of_subset_roots ?_
  intro z hz
  rw [Finset.mem_val] at hz
  exact Polynomial.mem_roots'.2 ⟨hp, hroot z hz⟩

/-! ### The sign chain for `P_{10,3}`

Nine rational points, seven disjoint brackets.  One bracket, `(1/4, 4/5)`,
spans the zero at the self-dual point `p = 1/2`, so that zero costs no
evaluation of its own. -/

private theorem pRank3_at_1_128 : pRank3.eval (1 / 128 : ℝ) < 0 := by
  refine pRank3_neg (by norm_num) ?_
  have e0 := bVal_zero (1 / 128 : ℝ)
  have e1 := bVal_one (1 / 128 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 128 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 128 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 128 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 128 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 128 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 128 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (1 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (1 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_1_32 : 0 < pRank3.eval (1 / 32 : ℝ) := by
  refine pRank3_pos (by norm_num) ?_
  have e0 := bVal_zero (1 / 32 : ℝ)
  have e1 := bVal_one (1 / 32 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 32 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 32 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 32 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 32 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 32 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 32 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_1_8 : pRank3.eval (1 / 8 : ℝ) < 0 := by
  refine pRank3_neg (by norm_num) ?_
  have e0 := bVal_zero (1 / 8 : ℝ)
  have e1 := bVal_one (1 / 8 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 8 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 8 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 8 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 8 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_1_4 : 0 < pRank3.eval (1 / 4 : ℝ) := by
  refine pRank3_pos (by norm_num) ?_
  have e0 := bVal_zero (1 / 4 : ℝ)
  have e1 := bVal_one (1 / 4 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 4 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 4 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 4 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 4 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 4 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 4 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_4_5 : pRank3.eval (4 / 5 : ℝ) < 0 := by
  refine pRank3_neg (by norm_num) ?_
  have e0 := bVal_zero (4 / 5 : ℝ)
  have e1 := bVal_one (4 / 5 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (4 / 5 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (4 / 5 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (4 / 5 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (4 / 5 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (4 / 5 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (4 / 5 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (4 / 5 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (4 / 5 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (4 / 5 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (4 / 5 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (4 / 5 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_41_50 : 0 < pRank3.eval (41 / 50 : ℝ) := by
  refine pRank3_pos (by norm_num) ?_
  have e0 := bVal_zero (41 / 50 : ℝ)
  have e1 := bVal_one (41 / 50 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (41 / 50 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (41 / 50 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (41 / 50 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (41 / 50 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (41 / 50 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (41 / 50 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (41 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (41 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (41 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (41 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (41 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_47_50 : 0 < pRank3.eval (47 / 50 : ℝ) := by
  refine pRank3_pos (by norm_num) ?_
  have e0 := bVal_zero (47 / 50 : ℝ)
  have e1 := bVal_one (47 / 50 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (47 / 50 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (47 / 50 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (47 / 50 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (47 / 50 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (47 / 50 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (47 / 50 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (47 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (47 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (47 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (47 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (47 / 50 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_24_25 : pRank3.eval (24 / 25 : ℝ) < 0 := by
  refine pRank3_neg (by norm_num) ?_
  have e0 := bVal_zero (24 / 25 : ℝ)
  have e1 := bVal_one (24 / 25 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (24 / 25 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (24 / 25 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (24 / 25 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (24 / 25 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (24 / 25 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (24 / 25 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (24 / 25 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (24 / 25 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (24 / 25 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (24 / 25 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (24 / 25 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

private theorem pRank3_at_127_128 : 0 < pRank3.eval (127 / 128 : ℝ) := by
  refine pRank3_pos (by norm_num) ?_
  have e0 := bVal_zero (127 / 128 : ℝ)
  have e1 := bVal_one (127 / 128 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (127 / 128 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (127 / 128 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (127 / 128 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (127 / 128 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (127 / 128 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (127 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (127 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (127 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (127 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (127 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (127 / 128 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at e12; norm_num at e12
  rw [dMinor_eval, e8, e9, e10, e11, e12]
  norm_num

/-! ### The sign chain for `P_{10,1}`

Twelve rational points, nine disjoint brackets: seven clear of `(4/5, 24/25)`,
which is the whole region the window's endpoints can occupy, and two inside the
window.  Only the recurrence up to `B_10` is needed. -/

private theorem pRank1_at_1_64 : pRank1.eval (1 / 64 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (1 / 64 : ℝ)
  have e1 := bVal_one (1 / 64 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 64 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 64 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 64 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 64 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 64 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 64 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 64 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 64 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 64 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_1_32 : 0 < pRank1.eval (1 / 32 : ℝ) := by
  refine pRank1_pos (by norm_num) ?_
  have e0 := bVal_zero (1 / 32 : ℝ)
  have e1 := bVal_one (1 / 32 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 32 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 32 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 32 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 32 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 32 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 32 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_1_8 : pRank1.eval (1 / 8 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (1 / 8 : ℝ)
  have e1 := bVal_one (1 / 8 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 8 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 8 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 8 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 8 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_1_4 : 0 < pRank1.eval (1 / 4 : ℝ) := by
  refine pRank1_pos (by norm_num) ?_
  have e0 := bVal_zero (1 / 4 : ℝ)
  have e1 := bVal_one (1 / 4 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 4 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 4 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 4 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 4 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 4 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 4 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_3_8 : pRank1.eval (3 / 8 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (3 / 8 : ℝ)
  have e1 := bVal_one (3 / 8 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (3 / 8 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (3 / 8 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (3 / 8 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (3 / 8 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (3 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (3 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (3 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (3 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (3 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_5_8 : 0 < pRank1.eval (5 / 8 : ℝ) := by
  refine pRank1_pos (by norm_num) ?_
  have e0 := bVal_zero (5 / 8 : ℝ)
  have e1 := bVal_one (5 / 8 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (5 / 8 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (5 / 8 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (5 / 8 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (5 / 8 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (5 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (5 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (5 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (5 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (5 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_3_4 : pRank1.eval (3 / 4 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (3 / 4 : ℝ)
  have e1 := bVal_one (3 / 4 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (3 / 4 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (3 / 4 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (3 / 4 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (3 / 4 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (3 / 4 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (3 / 4 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (3 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (3 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (3 / 4 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_53_64 : pRank1.eval (53 / 64 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (53 / 64 : ℝ)
  have e1 := bVal_one (53 / 64 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (53 / 64 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (53 / 64 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (53 / 64 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (53 / 64 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (53 / 64 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (53 / 64 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (53 / 64 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (53 / 64 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (53 / 64 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_7_8 : 0 < pRank1.eval (7 / 8 : ℝ) := by
  refine pRank1_pos (by norm_num) ?_
  have e0 := bVal_zero (7 / 8 : ℝ)
  have e1 := bVal_one (7 / 8 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (7 / 8 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (7 / 8 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (7 / 8 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (7 / 8 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (7 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (7 / 8 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (7 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (7 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (7 / 8 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_15_16 : pRank1.eval (15 / 16 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (15 / 16 : ℝ)
  have e1 := bVal_one (15 / 16 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (15 / 16 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (15 / 16 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (15 / 16 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (15 / 16 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (15 / 16 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (15 / 16 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (15 / 16 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (15 / 16 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (15 / 16 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_31_32 : pRank1.eval (31 / 32 : ℝ) < 0 := by
  refine pRank1_neg (by norm_num) ?_
  have e0 := bVal_zero (31 / 32 : ℝ)
  have e1 := bVal_one (31 / 32 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (31 / 32 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (31 / 32 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (31 / 32 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (31 / 32 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (31 / 32 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (31 / 32 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (31 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (31 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (31 / 32 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

private theorem pRank1_at_one : 0 < pRank1.eval (1 : ℝ) := by
  refine pRank1_pos (by norm_num) ?_
  have e0 := bVal_zero (1 : ℝ)
  have e1 := bVal_one (1 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  rw [e10]
  norm_num

/-! ### The located zeros -/

/-- The seven zeros of `P_{10,3}`, each in a bracket, the brackets disjoint.
The fourth spans the self-dual point `p = 1/2`. -/
private theorem pRank3_root_chain :
    ∃ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : ℝ,
      r₁ ∈ Set.Ioo (1 / 128 : ℝ) (1 / 32) ∧ r₂ ∈ Set.Ioo (1 / 32 : ℝ) (1 / 8) ∧
      r₃ ∈ Set.Ioo (1 / 8 : ℝ) (1 / 4) ∧ r₄ ∈ Set.Ioo (1 / 4 : ℝ) (4 / 5) ∧
      r₅ ∈ Set.Ioo (4 / 5 : ℝ) (41 / 50) ∧ r₆ ∈ Set.Ioo (47 / 50 : ℝ) (24 / 25) ∧
      r₇ ∈ Set.Ioo (24 / 25 : ℝ) (127 / 128) ∧
      pRank3.IsRoot r₁ ∧ pRank3.IsRoot r₂ ∧ pRank3.IsRoot r₃ ∧ pRank3.IsRoot r₄ ∧
      pRank3.IsRoot r₅ ∧ pRank3.IsRoot r₆ ∧ pRank3.IsRoot r₇ := by
  obtain ⟨r₁, hr₁, hz₁⟩ :=
    exists_root_Ioo (by norm_num : (1 / 128 : ℝ) < 1 / 32) pRank3_at_1_128 pRank3_at_1_32
  obtain ⟨r₂, hr₂, hz₂⟩ :=
    exists_root_Ioo' (by norm_num : (1 / 32 : ℝ) < 1 / 8) pRank3_at_1_32 pRank3_at_1_8
  obtain ⟨r₃, hr₃, hz₃⟩ :=
    exists_root_Ioo (by norm_num : (1 / 8 : ℝ) < 1 / 4) pRank3_at_1_8 pRank3_at_1_4
  obtain ⟨r₄, hr₄, hz₄⟩ :=
    exists_root_Ioo' (by norm_num : (1 / 4 : ℝ) < 4 / 5) pRank3_at_1_4 pRank3_at_4_5
  obtain ⟨r₅, hr₅, hz₅⟩ :=
    exists_root_Ioo (by norm_num : (4 / 5 : ℝ) < 41 / 50) pRank3_at_4_5 pRank3_at_41_50
  obtain ⟨r₆, hr₆, hz₆⟩ :=
    exists_root_Ioo' (by norm_num : (47 / 50 : ℝ) < 24 / 25) pRank3_at_47_50 pRank3_at_24_25
  obtain ⟨r₇, hr₇, hz₇⟩ :=
    exists_root_Ioo (by norm_num : (24 / 25 : ℝ) < 127 / 128) pRank3_at_24_25 pRank3_at_127_128
  exact ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, hr₇,
    hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇⟩

/-- The nine zeros of `P_{10,1}`, in increasing order.  Seven of the brackets
clear `(4/5, 24/25)`, the region the window's endpoints occupy; the two named
`u` and `v` are the ones inside the window. -/
private theorem pRank1_root_chain :
    ∃ s₁ s₂ s₃ s₄ s₅ s₆ u v s₇ : ℝ,
      s₁ ∈ Set.Ioo (1 / 64 : ℝ) (1 / 32) ∧ s₂ ∈ Set.Ioo (1 / 32 : ℝ) (1 / 8) ∧
      s₃ ∈ Set.Ioo (1 / 8 : ℝ) (1 / 4) ∧ s₄ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 8) ∧
      s₅ ∈ Set.Ioo (3 / 8 : ℝ) (5 / 8) ∧ s₆ ∈ Set.Ioo (5 / 8 : ℝ) (3 / 4) ∧
      u ∈ Set.Ioo (53 / 64 : ℝ) (7 / 8) ∧ v ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16) ∧
      s₇ ∈ Set.Ioo (31 / 32 : ℝ) 1 ∧
      pRank1.IsRoot s₁ ∧ pRank1.IsRoot s₂ ∧ pRank1.IsRoot s₃ ∧ pRank1.IsRoot s₄ ∧
      pRank1.IsRoot s₅ ∧ pRank1.IsRoot s₆ ∧ pRank1.IsRoot u ∧ pRank1.IsRoot v ∧
      pRank1.IsRoot s₇ := by
  obtain ⟨s₁, hs₁, hy₁⟩ :=
    exists_root_Ioo (by norm_num : (1 / 64 : ℝ) < 1 / 32) pRank1_at_1_64 pRank1_at_1_32
  obtain ⟨s₂, hs₂, hy₂⟩ :=
    exists_root_Ioo' (by norm_num : (1 / 32 : ℝ) < 1 / 8) pRank1_at_1_32 pRank1_at_1_8
  obtain ⟨s₃, hs₃, hy₃⟩ :=
    exists_root_Ioo (by norm_num : (1 / 8 : ℝ) < 1 / 4) pRank1_at_1_8 pRank1_at_1_4
  obtain ⟨s₄, hs₄, hy₄⟩ :=
    exists_root_Ioo' (by norm_num : (1 / 4 : ℝ) < 3 / 8) pRank1_at_1_4 pRank1_at_3_8
  obtain ⟨s₅, hs₅, hy₅⟩ :=
    exists_root_Ioo (by norm_num : (3 / 8 : ℝ) < 5 / 8) pRank1_at_3_8 pRank1_at_5_8
  obtain ⟨s₆, hs₆, hy₆⟩ :=
    exists_root_Ioo' (by norm_num : (5 / 8 : ℝ) < 3 / 4) pRank1_at_5_8 pRank1_at_3_4
  obtain ⟨u, hu, hyu⟩ :=
    exists_root_Ioo (by norm_num : (53 / 64 : ℝ) < 7 / 8) pRank1_at_53_64 pRank1_at_7_8
  obtain ⟨v, hv, hyv⟩ :=
    exists_root_Ioo' (by norm_num : (7 / 8 : ℝ) < 15 / 16) pRank1_at_7_8 pRank1_at_15_16
  obtain ⟨s₇, hs₇, hy₇⟩ :=
    exists_root_Ioo (by norm_num : (31 / 32 : ℝ) < 1) pRank1_at_31_32 pRank1_at_one
  exact ⟨s₁, s₂, s₃, s₄, s₅, s₆, u, v, s₇, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hu, hv, hs₇,
    hy₁, hy₂, hy₃, hy₄, hy₅, hy₆, hyu, hyv, hy₇⟩

/-! ### `deg P_{10,3} = 7` -/

/-- `deg P_{10,3} = 7`, exactly: the seven bracketed zeros force the degree up to
meet `natDegree_pRank3_le` coming down. -/
theorem natDegree_pRank3 : pRank3.natDegree = 7 := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, hr₇,
    hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇⟩ := pRank3_root_chain
  obtain ⟨h₁a, h₁b⟩ := hr₁; obtain ⟨h₂a, h₂b⟩ := hr₂; obtain ⟨h₃a, h₃b⟩ := hr₃
  obtain ⟨h₄a, h₄b⟩ := hr₄; obtain ⟨h₅a, h₅b⟩ := hr₅; obtain ⟨h₆a, h₆b⟩ := hr₆
  obtain ⟨h₇a, h₇b⟩ := hr₇
  have hcard : ({r₁, r₂, r₃, r₄, r₅, r₆, r₇} : Finset ℝ).card = 7 :=
    card_chain_seven (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hroot : ∀ x ∈ ({r₁, r₂, r₃, r₄, r₅, r₆, r₇} : Finset ℝ), pRank3.IsRoot x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇]
  have hle := card_le_natDegree pRank3_ne_zero hroot
  rw [hcard] at hle
  have := natDegree_pRank3_le
  omega

/-! ### `prop:app-cross-rank` with both counts exact -/

/-- **Paper Appendix C `prop:app-cross-rank`, with the counts exact.**  At
`n = 10` in the self-dual `q = 1/2` model of `thm:q-rank-order` there is a pair
of *consecutive* zeros of `P_{10,3}` between which `P_{10,1}` has *exactly* two
zeros.  Rank one does not interlace rank three, and the failure is by a definite
count rather than by a lower bound. -/
theorem cross_rank_counterexample_exact :
    ∃ a b : ℝ,
      a ∈ Set.Ioo (4 / 5 : ℝ) (41 / 50) ∧ b ∈ Set.Ioo (47 / 50 : ℝ) (24 / 25) ∧
      pRank3.IsRoot a ∧ pRank3.IsRoot b ∧
      (∀ y ∈ Set.Ioo a b, ¬ pRank3.IsRoot y) ∧
      ∃ u v : ℝ, u < v ∧ u ∈ Set.Ioo a b ∧ v ∈ Set.Ioo a b ∧
        pRank1.IsRoot u ∧ pRank1.IsRoot v ∧
        ∀ w ∈ Set.Ioo a b, pRank1.IsRoot w → w = u ∨ w = v := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, hr₇,
    hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇⟩ := pRank3_root_chain
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, u, v, s₇, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hu, hv, hs₇,
    hy₁, hy₂, hy₃, hy₄, hy₅, hy₆, hyu, hyv, hy₇⟩ := pRank1_root_chain
  obtain ⟨h₁a, h₁b⟩ := hr₁; obtain ⟨h₂a, h₂b⟩ := hr₂; obtain ⟨h₃a, h₃b⟩ := hr₃
  obtain ⟨h₄a, h₄b⟩ := hr₄; obtain ⟨h₅a, h₅b⟩ := hr₅; obtain ⟨h₆a, h₆b⟩ := hr₆
  obtain ⟨h₇a, h₇b⟩ := hr₇
  obtain ⟨g₁a, g₁b⟩ := hs₁; obtain ⟨g₂a, g₂b⟩ := hs₂; obtain ⟨g₃a, g₃b⟩ := hs₃
  obtain ⟨g₄a, g₄b⟩ := hs₄; obtain ⟨g₅a, g₅b⟩ := hs₅; obtain ⟨g₆a, g₆b⟩ := hs₆
  obtain ⟨gua, gub⟩ := hu; obtain ⟨gva, gvb⟩ := hv; obtain ⟨g₇a, g₇b⟩ := hs₇
  -- the zeros of `P_{10,3}` are exactly the seven bracketed ones
  have h3card : ({r₁, r₂, r₃, r₄, r₅, r₆, r₇} : Finset ℝ).card = 7 :=
    card_chain_seven (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have h3root : ∀ x ∈ ({r₁, r₂, r₃, r₄, r₅, r₆, r₇} : Finset ℝ), pRank3.IsRoot x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇]
  have h3eq : ({r₁, r₂, r₃, r₄, r₅, r₆, r₇} : Finset ℝ) = pRank3.roots.toFinset :=
    roots_toFinset_eq pRank3_ne_zero h3root (by rw [h3card, natDegree_pRank3])
  -- the zeros of `P_{10,1}` are exactly the nine bracketed ones
  have h1card : ({s₁, s₂, s₃, s₄, s₅, s₆, u, v, s₇} : Finset ℝ).card = 9 :=
    card_chain_nine (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have h1root : ∀ x ∈ ({s₁, s₂, s₃, s₄, s₅, s₆, u, v, s₇} : Finset ℝ), pRank1.IsRoot x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hy₁, hy₂, hy₃, hy₄, hy₅, hy₆, hyu, hyv, hy₇]
  have h1eq : ({s₁, s₂, s₃, s₄, s₅, s₆, u, v, s₇} : Finset ℝ) = pRank1.roots.toFinset :=
    roots_toFinset_eq pRank1_ne_zero h1root (by rw [h1card, natDegree_pRank1])
  refine ⟨r₅, r₆, ⟨h₅a, h₅b⟩, ⟨h₆a, h₆b⟩, hz₅, hz₆, ?_, u, v, by linarith,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hyu, hyv, ?_⟩
  · -- adjacency: a zero of `P_{10,3}` strictly between `r₅` and `r₆` is one of
    -- the seven, and none of the seven lies there
    rintro y ⟨hy1, hy2⟩ hzy
    have hmem : y ∈ pRank3.roots.toFinset :=
      Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨pRank3_ne_zero, hzy⟩)
    rw [← h3eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · -- exactness: a zero of `P_{10,1}` in the window is one of the nine, and the
    -- seven outside brackets all clear the region `(4/5, 24/25)`
    rintro w ⟨hw1, hw2⟩ hzw
    have hmem : w ∈ pRank1.roots.toFinset :=
      Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨pRank1_ne_zero, hzw⟩)
    rw [← h1eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hw1 (not_lt.2 (by linarith))
    · exact absurd hw1 (not_lt.2 (by linarith))
    · exact absurd hw1 (not_lt.2 (by linarith))
    · exact absurd hw1 (not_lt.2 (by linarith))
    · exact absurd hw1 (not_lt.2 (by linarith))
    · exact absurd hw1 (not_lt.2 (by linarith))
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hw2 (not_lt.2 (by linarith))

/-! ### `lem:circular-rigidity` for the finite-parameter symbol

`Rigidity` carries `lem:circular-rigidity` as the hypothesis `hcirc` of
`eq_of_levelFn_eq_zero_of_norm_eq`, which is the second of the three steps
`lem:radial-rank` draws from §7.  For the symbol of `eq:fAC` it is a theorem, and
the route needs neither the derivative of `eq:angular-monotone` nor any
trigonometry: the squared modulus of every factor depends on `z` only through
`‖z‖` and `Re z`, strictly decreasing in `Re z` for a numerator factor and
strictly increasing for a denominator one.  Equality of `|f|` at two points of one
circle therefore forces equal real parts, and equal real parts with equal moduli
leave only `w = t` and `w = conj t`. -/

section CircularRigidity

open Rigidity

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

/-! The comparison and the rigidity itself are `Shields.PickRigidity`, shared across the
papers in this repository: `numerSq` and `denomSq` present the squared modulus of each side of
`eq:fAC` as a function of `‖z‖` and `Re z`, `numerSq_mul_denomSq_lt` is `eq:angular-monotone`
cross-multiplied, and `circular_rigidity` is `lem:circular-rigidity` for the finite-parameter
symbol.  The names are re-exported here, so every reference in this development resolves
exactly as before. -/

export Shields (numerSq denomSq sq_norm_numerA sq_norm_denomC numerSq_mul_denomSq_lt
  circular_rigidity)

/-- **Paper `lem:radial-rank`, step 2, unconditionally.**  `Rigidity`'s statement with its
`lem:circular-rigidity` hypothesis discharged: at a real critical point `t`, no other point of
`|z| = |t|` carries the level `f(t)`. -/
theorem eq_of_levelFn_eq_zero_of_norm_eq (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0)
    {t : ℝ} (hC : denomC β (t : ℂ) ≠ 0) (hA : numerA γ α (t : ℂ) ≠ 0)
    {w : ℂ} (hw : ‖w‖ = ‖(t : ℂ)‖) (hCw : denomC β w ≠ 0)
    (hlev : levelFn γ α β (symbolF γ α β (t : ℂ)) w = 0) :
    w = (t : ℂ) :=
  Rigidity.eq_of_levelFn_eq_zero_of_norm_eq (circular_rigidity hγ hα hβ hnd) hC hA hw hCw hlev

end CircularRigidity

end RootCount

end EdreiClass
