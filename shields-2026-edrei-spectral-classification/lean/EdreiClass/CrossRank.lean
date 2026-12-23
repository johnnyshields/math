/-
# A finite cross-rank counterexample

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix C
«A finite cross-rank counterexample» (`app:operators`, `prop:app-cross-rank`).

At `n = 10` in the self-dual geometric `q`-Edrei model of `thm:q-rank-order` at
`q = 1/2`, `cross_rank_counterexample` exhibits two zeros of `P_{10,1}` strictly
between a pair of adjacent zeros of `P_{10,3}`: the rank-one and rank-three
spectral families do not interlace.

Everything is derived, not tabulated.  The symbol coefficients `d_N` are the
Euler sum `∑_{j+ℓ=N} q^{j(j-1)/2}/((q;q)_j (q;q)_ℓ)`; `B_n` comes from the
pencil recurrence; `P_{10,1}` and `P_{10,3}` are the staircase minors of
`eq:dualJT-main` divided by `p^k` as in `eq:Pnk`, with the division exact by
construction rather than by cancellation.  No coefficient of either polynomial
is ever formed: the degree bound reads `eq:pencil-general`, whose `10 × 10`
entries are affine in `p`, and every sign is obtained by running the recurrence
at a rational point.

The root count is the substitute for Sturm's theorem, which Mathlib does not
carry: seven distinct zeros of `P_{10,3}` are exhibited outside the window
`(41/50, 47/50)`, six by the intermediate value theorem and one exactly at the
self-dual point `p = 1/2`, so an eighth would contradict the degree bound.  That
also supplies adjacency, which a positivity certificate on the window alone does
not.

Sorry-free.
-/
import EdreiClass.Base.DualJT

open scoped BigOperators
open PowerSeries

namespace EdreiClass

namespace CrossRank

/-! ### The symbol coefficients at `q = 1/2` -/

/-- `(q;q)_r = ∏_{s=1}^r (1 - q^s)` at `q = 1/2`. -/
noncomputable def qPoch (r : ℕ) : ℝ :=
  ∏ s ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ (s + 1))

/-- The Taylor coefficients of the self-dual geometric symbol at `q = 1/2`,
read off Euler's two identities:
`d_N = ∑_{j+ℓ=N} q^{j(j-1)/2} / ((q;q)_j (q;q)_ℓ)`. -/
noncomputable def dCoef (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    (1 / 2 : ℝ) ^ (j * (j - 1) / 2) / (qPoch j * qPoch (N - j))

private theorem dCoef_zero : dCoef 0 = 1 := by
  norm_num [dCoef, qPoch]

private theorem dCoef_one : dCoef 1 = 4 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_two : dCoef 2 = 8 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_three : dCoef 3 = 80 / 7 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_four : dCoef 4 = 96 / 7 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_five : dCoef 5 = 3264 / 217 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_six : dCoef 6 = 23936 / 1519 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_seven : dCoef 7 = 3111680 / 192913 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_eight : dCoef 8 = 3148288 / 192913 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_nine : dCoef 9 = 1618220032 / 98578543 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_ten : dCoef 10 = 50311931904 / 3055934833 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_eleven : dCoef 11 = 103139460403200 / 6255498603151 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

private theorem dCoef_twelve : dCoef 12 = 722505143132160 / 43788490222057 := by
  norm_num [dCoef, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]

/-! ### The pencil coefficients and the two staircase minors -/

/-- `B_n(p)` for this symbol, as a polynomial in the spectral parameter. -/
noncomputable def bPoly (n : ℕ) : Polynomial ℝ := pencilPoly dCoef n

/-- `B_n(p)/p`, the quotient of `eq:Pnk` taken one coefficient at a time. -/
noncomputable def cPoly (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    (-1 : Polynomial ℝ) ^ (j + 1) * Polynomial.C (dCoef j) * bPoly (n - j)

theorem bPoly_zero : bPoly 0 = 1 :=
  pencil_coeff_zero (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (dCoef j)) _
    (pencilDenom_mul_pencilInv _ _)

/-- The coefficient recurrence exhibits the factor `p` of `eq:Pnk`. -/
theorem bPoly_eq_X_mul_cPoly (n : ℕ) (hn : 1 ≤ n) :
    bPoly n = Polynomial.X * cPoly n :=
  pencil_recurrence (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (dCoef j)) _
    (pencilDenom_mul_pencilInv _ _) n hn

/-- `𝒟_{10,3}(p)` of `eq:dualJT-main` in the `q = 1/2` model. -/
noncomputable def dMinor : Polynomial ℝ :=
  staircaseMinor (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (dCoef j)) 3 10

/-- `P_{10,3}` of `eq:Pnk`, built from the `B_m/p` so that the division by `p^3`
is exact by construction. -/
noncomputable def pRank3 : Polynomial ℝ :=
  (Matrix.of fun i j : Fin 3 => cPoly (10 + (j : ℕ) - (i : ℕ))).det

/-- `P_{10,1}` of `eq:Pnk`. -/
noncomputable def pRank1 : Polynomial ℝ := cPoly 10

theorem dMinor_eq_det :
    dMinor = (Matrix.of fun i j : Fin 3 => bPoly (10 + (j : ℕ) - (i : ℕ))).det := by
  rw [dMinor, staircaseMinor]
  congr 1
  ext i j
  have hi := i.isLt
  rw [Matrix.of_apply, Matrix.of_apply, staircaseEntry, ite_eq_right (by omega)]
  rfl

/-- `eq:Pnk` at `k = 3`: the staircase minor carries the factor `p^3`. -/
theorem dMinor_eq_X_pow_mul : dMinor = Polynomial.X ^ 3 * pRank3 := by
  have hmat : (Matrix.of fun i j : Fin 3 => bPoly (10 + (j : ℕ) - (i : ℕ)))
      = (Polynomial.X : Polynomial ℝ) •
        Matrix.of fun i j : Fin 3 => cPoly (10 + (j : ℕ) - (i : ℕ)) := by
    refine Matrix.ext fun i j => ?_
    have hi : (i : ℕ) < 3 := i.isLt
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine bPoly_eq_X_mul_cPoly (10 + (j : ℕ) - (i : ℕ)) ?_
    omega
  rw [dMinor_eq_det, hmat, Matrix.det_smul, pRank3]
  simp

/-- `eq:Pnk` at `k = 1`. -/
theorem bPoly_ten_eq_X_mul : bPoly 10 = Polynomial.X * pRank1 :=
  bPoly_eq_X_mul_cPoly 10 (by norm_num)

/-! ### The degree bound

`P_{10,3}` has degree at most `7`.  The route is `eq:pencil-general`: the
staircase minor is the determinant of a `10 × 10` matrix whose entries are affine
in `p`, so the Leibniz expansion bounds its degree by `10` without any
determinant ever being expanded. -/

private theorem natDegree_pencilWindow_entry (i j : Fin 10) :
    ((pencilWindow (Polynomial.X : Polynomial ℝ)
      (fun m => Polynomial.C (dCoef m)) 3 10) i j).natDegree ≤ 1 := by
  simp only [pencilWindow, symbolWindow, shiftPow, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> compute_degree

theorem natDegree_dMinor_le : dMinor.natDegree ≤ 10 := by
  rw [dMinor, staircaseMinor_eq_det_pencilWindow _ _ (by simp [dCoef_zero]),
    Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin 10,
        ((pencilWindow (Polynomial.X : Polynomial ℝ)
          (fun m => Polynomial.C (dCoef m)) 3 10) (σ i) i).natDegree
      ≤ ∑ _i : Fin 10, 1 :=
        Finset.sum_le_sum fun i _ => natDegree_pencilWindow_entry _ _
    _ = 10 := by simp

/-! ### Exact values

The recurrence is evaluated at rational points as a linear chain, so no
coefficient of `P_{10,1}` or `P_{10,3}` is ever formed. -/

private theorem sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ]

/-- The coefficient recurrence read at a point. -/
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
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one]
  ring

private theorem bVal_two (x : ℝ) :
    (bPoly 2).eval x = x * (4 * (bPoly 1).eval x - 8 * (bPoly 0).eval x) := by
  rw [bVal_rec 2 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two]
  ring

private theorem bVal_three (x : ℝ) :
    (bPoly 3).eval x
      = x * (4 * (bPoly 2).eval x - 8 * (bPoly 1).eval x
          + (80 / 7) * (bPoly 0).eval x) := by
  rw [bVal_rec 3 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three]
  ring

private theorem bVal_four (x : ℝ) :
    (bPoly 4).eval x
      = x * (4 * (bPoly 3).eval x - 8 * (bPoly 2).eval x
          + (80 / 7) * (bPoly 1).eval x - (96 / 7) * (bPoly 0).eval x) := by
  rw [bVal_rec 4 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four]
  ring

private theorem bVal_five (x : ℝ) :
    (bPoly 5).eval x
      = x * (4 * (bPoly 4).eval x - 8 * (bPoly 3).eval x
          + (80 / 7) * (bPoly 2).eval x - (96 / 7) * (bPoly 1).eval x
          + (3264 / 217) * (bPoly 0).eval x) := by
  rw [bVal_rec 5 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five]
  ring

private theorem bVal_six (x : ℝ) :
    (bPoly 6).eval x
      = x * (4 * (bPoly 5).eval x - 8 * (bPoly 4).eval x
          + (80 / 7) * (bPoly 3).eval x - (96 / 7) * (bPoly 2).eval x
          + (3264 / 217) * (bPoly 1).eval x - (23936 / 1519) * (bPoly 0).eval x) := by
  rw [bVal_rec 6 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six]
  ring

private theorem bVal_seven (x : ℝ) :
    (bPoly 7).eval x
      = x * (4 * (bPoly 6).eval x - 8 * (bPoly 5).eval x
          + (80 / 7) * (bPoly 4).eval x - (96 / 7) * (bPoly 3).eval x
          + (3264 / 217) * (bPoly 2).eval x - (23936 / 1519) * (bPoly 1).eval x
          + (3111680 / 192913) * (bPoly 0).eval x) := by
  rw [bVal_rec 7 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six, dCoef_seven]
  ring

private theorem bVal_eight (x : ℝ) :
    (bPoly 8).eval x
      = x * (4 * (bPoly 7).eval x - 8 * (bPoly 6).eval x
          + (80 / 7) * (bPoly 5).eval x - (96 / 7) * (bPoly 4).eval x
          + (3264 / 217) * (bPoly 3).eval x - (23936 / 1519) * (bPoly 2).eval x
          + (3111680 / 192913) * (bPoly 1).eval x
          - (3148288 / 192913) * (bPoly 0).eval x) := by
  rw [bVal_rec 8 (by norm_num) x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six, dCoef_seven, dCoef_eight]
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
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six, dCoef_seven, dCoef_eight, dCoef_nine]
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
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six, dCoef_seven, dCoef_eight, dCoef_nine,
    dCoef_ten]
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
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six, dCoef_seven, dCoef_eight, dCoef_nine,
    dCoef_ten, dCoef_eleven]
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
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, dCoef_one,
    dCoef_two, dCoef_three, dCoef_four, dCoef_five, dCoef_six, dCoef_seven, dCoef_eight, dCoef_nine,
    dCoef_ten, dCoef_eleven, dCoef_twelve]
  ring

/-- The `3 × 3` determinant of `eq:dualJT-main` at a point. -/
theorem dMinor_eval (x : ℝ) :
    dMinor.eval x
      = (bPoly 10).eval x * (bPoly 10).eval x * (bPoly 10).eval x
        - (bPoly 10).eval x * (bPoly 11).eval x * (bPoly 9).eval x
        - (bPoly 11).eval x * (bPoly 9).eval x * (bPoly 10).eval x
        + (bPoly 11).eval x * (bPoly 11).eval x * (bPoly 8).eval x
        + (bPoly 12).eval x * (bPoly 9).eval x * (bPoly 9).eval x
        - (bPoly 12).eval x * (bPoly 10).eval x * (bPoly 8).eval x := by
  rw [dMinor_eq_det, Matrix.det_fin_three]
  norm_num [Matrix.of_apply]

theorem dMinor_eval_eq (x : ℝ) : dMinor.eval x = x ^ 3 * pRank3.eval x := by
  rw [dMinor_eq_X_pow_mul]
  simp

theorem bPoly_ten_eval_eq (x : ℝ) : (bPoly 10).eval x = x * pRank1.eval x := by
  rw [bPoly_ten_eq_X_mul]
  simp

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

private theorem pRank3_root {x : ℝ} (hx : 0 < x) (h : dMinor.eval x = 0) :
    pRank3.IsRoot x := by
  rw [dMinor_eval_eq] at h
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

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

/-! ### The sign chain -/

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

private theorem card_chain_eight {a b c d e f g h : ℝ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) (h5 : e < f) (h6 : f < g) (h7 : g < h) :
    ({a, b, c, d, e, f, g, h} : Finset ℝ).card = 8 := by
  have m1 : a ∉ ({b, c, d, e, f, g, h} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hx; linarith)
  have m2 : b ∉ ({c, d, e, f, g, h} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hx; linarith)
  have m3 : c ∉ ({d, e, f, g, h} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro hx; linarith)
  have m4 : d ∉ ({e, f, g, h} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro hx; linarith)
  have m5 : e ∉ ({f, g, h} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> (intro hx; linarith)
  have m6 : f ∉ ({g, h} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> (intro hx; linarith)
  have m7 : g ∉ ({h} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    intro hx; linarith
  rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
    Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4,
    Finset.card_insert_of_notMem m5, Finset.card_insert_of_notMem m6,
    Finset.card_insert_of_notMem m7, Finset.card_singleton]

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

/-- The self-dual point `p = 1/2` is an exact zero. -/
private theorem pRank3_at_1_2 : pRank3.IsRoot (1 / 2 : ℝ) := by
  refine pRank3_root (by norm_num) ?_
  have e0 := bVal_zero (1 / 2 : ℝ)
  have e1 := bVal_one (1 / 2 : ℝ); rw [e0] at e1; norm_num at e1
  have e2 := bVal_two (1 / 2 : ℝ); rw [e0, e1] at e2; norm_num at e2
  have e3 := bVal_three (1 / 2 : ℝ); rw [e0, e1, e2] at e3; norm_num at e3
  have e4 := bVal_four (1 / 2 : ℝ); rw [e0, e1, e2, e3] at e4; norm_num at e4
  have e5 := bVal_five (1 / 2 : ℝ); rw [e0, e1, e2, e3, e4] at e5; norm_num at e5
  have e6 := bVal_six (1 / 2 : ℝ); rw [e0, e1, e2, e3, e4, e5] at e6; norm_num at e6
  have e7 := bVal_seven (1 / 2 : ℝ); rw [e0, e1, e2, e3, e4, e5, e6] at e7; norm_num at e7
  have e8 := bVal_eight (1 / 2 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at e8; norm_num at e8
  have e9 := bVal_nine (1 / 2 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8] at e9; norm_num at e9
  have e10 := bVal_ten (1 / 2 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at e10; norm_num at e10
  have e11 := bVal_eleven (1 / 2 : ℝ)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at e11; norm_num at e11
  have e12 := bVal_twelve (1 / 2 : ℝ)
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

/-! ### The degree of `P_{10,3}` -/

theorem pRank3_ne_zero : pRank3 ≠ 0 := by
  intro h
  have hv := pRank3_at_1_128
  rw [h, Polynomial.eval_zero] at hv
  exact lt_irrefl _ hv

/-- `deg P_{10,3} = 7` is not needed; the bound is what the root count consumes. -/
theorem natDegree_pRank3_le : pRank3.natDegree ≤ 7 := by
  have h := natDegree_dMinor_le
  rw [dMinor_eq_X_pow_mul, Polynomial.natDegree_X_pow_mul (hp := pRank3_ne_zero)] at h
  omega

/-! ### `prop:app-cross-rank` -/

/-- At `n = 10` in the self-dual `q = 1/2` model of `thm:q-rank-order`, two zeros of
`P_{10,1}` lie strictly between a pair of adjacent zeros of `P_{10,3}`: rank one
does not interlace rank three. -/
theorem cross_rank_counterexample :
    ∃ a b : ℝ, a < b ∧ pRank3.IsRoot a ∧ pRank3.IsRoot b ∧
      (∀ y ∈ Set.Ioo a b, ¬ pRank3.IsRoot y) ∧
      ∃ u v : ℝ, u ∈ Set.Ioo a b ∧ v ∈ Set.Ioo a b ∧ u ≠ v ∧
        pRank1.IsRoot u ∧ pRank1.IsRoot v := by
  obtain ⟨r1, hr1, hz1⟩ :=
    exists_root_Ioo (by norm_num : (1 / 128 : ℝ) < 1 / 32) pRank3_at_1_128 pRank3_at_1_32
  obtain ⟨r2, hr2, hz2⟩ :=
    exists_root_Ioo' (by norm_num : (1 / 32 : ℝ) < 1 / 8) pRank3_at_1_32 pRank3_at_1_8
  obtain ⟨r3, hr3, hz3⟩ :=
    exists_root_Ioo (by norm_num : (1 / 8 : ℝ) < 1 / 4) pRank3_at_1_8 pRank3_at_1_4
  obtain ⟨r5, hr5, hz5⟩ :=
    exists_root_Ioo (by norm_num : (4 / 5 : ℝ) < 41 / 50) pRank3_at_4_5 pRank3_at_41_50
  obtain ⟨r6, hr6, hz6⟩ :=
    exists_root_Ioo' (by norm_num : (47 / 50 : ℝ) < 24 / 25) pRank3_at_47_50 pRank3_at_24_25
  obtain ⟨r7, hr7, hz7⟩ :=
    exists_root_Ioo (by norm_num : (24 / 25 : ℝ) < 127 / 128) pRank3_at_24_25 pRank3_at_127_128
  obtain ⟨u, hu, hzu⟩ :=
    exists_root_Ioo (by norm_num : (53 / 64 : ℝ) < 7 / 8) pRank1_at_53_64 pRank1_at_7_8
  obtain ⟨v, hv, hzv⟩ :=
    exists_root_Ioo' (by norm_num : (7 / 8 : ℝ) < 15 / 16) pRank1_at_7_8 pRank1_at_15_16
  obtain ⟨h1a, h1b⟩ := hr1
  obtain ⟨h2a, h2b⟩ := hr2
  obtain ⟨h3a, h3b⟩ := hr3
  obtain ⟨h5a, h5b⟩ := hr5
  obtain ⟨h6a, h6b⟩ := hr6
  obtain ⟨h7a, h7b⟩ := hr7
  obtain ⟨hua, hub⟩ := hu
  obtain ⟨hva, hvb⟩ := hv
  refine ⟨r5, r6, by linarith, hz5, hz6, ?_, u, v, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by intro h; rw [h] at hub; linarith, hzu, hzv⟩
  rintro y ⟨hy1, hy2⟩ hzy
  have hsub : ({r1, r2, r3, (1 / 2 : ℝ), r5, y, r6, r7} : Finset ℝ).val ⊆ pRank3.roots := by
    intro z hz
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
    refine Polynomial.mem_roots'.2 ⟨pRank3_ne_zero, ?_⟩
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hz1, hz2, hz3, pRank3_at_1_2, hz5, hzy, hz6, hz7]
  have hcard : ({r1, r2, r3, (1 / 2 : ℝ), r5, y, r6, r7} : Finset ℝ).card = 8 :=
    card_chain_eight (by linarith) (by linarith) (by linarith) (by linarith) hy1 hy2
      (by linarith)
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hcard] at hle
  have := natDegree_pRank3_le
  omega

end CrossRank

end EdreiClass
