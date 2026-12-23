import EdreiRecon.Core
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The two-point Hausdorff family and its Schur tests

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A (`app:spectral-tests`,
`lem:app-Bernoulli`).

The measure `μ_t = (1-t)δ₀ + tδ₁` on `[0,1]` has every Hausdorff moment equal to `t`,
and the generating function reconstructed from it has the coefficients
`eq:app-Bernoulli-coefficients`

    d_n(t) = binom(nt, n-1) / n,      n ≥ 1,

with `binom` the generalized binomial coefficient `Ring.choose`.  `bernoulliCoeff` is
that sequence and `bernoulliSeq` extends it by zero to negative indices, the convention
`Core` uses for Jacobi--Trudi determinants.

What is proved here:

* `bernoulliCoeff_two` … `bernoulliCoeff_six`, the closed forms through `d₆`;
* `bernoulliCoeff_rec`, the coefficient form of the functional equation
  `eq:app-Bernoulli-functional` `D_t = 1 + zD_t^t` through order `6`;
  `bernoulliRecSeq_isBernoulliRec` and `bernoulliRec_unique`, which together are the
  paper's phrase *unique formal solution* — the recursion has a solution, and only one;
  and `bernoulliRec_values`, which runs that uniqueness the useful way: the functional
  equation *forces* `d₂, …, d₆`;
* `bernoulliCoeff_reflection`, the coefficient form of `D_t(z)·D_{1-t}(-z) = 1` through
  order `6` — the identity behind reflection acting as `t ↦ 1-t`;
* `schur_three` … `schur_three_three`, the five entries of `eq:app-Bernoulli-table`, each
  computed from its Jacobi--Trudi determinant rather than transcribed, together with the
  five sign intervals of `cor:app-automatic-hook4` as iff statements;
* `conj_one` … `conj_ones_four`, the conjugation identity `eq:app-Bernoulli-conjugation`
  `𝒮_{λ'}(μ_t) = 𝒮_λ(μ_{1-t})` for all 15 nonempty partitions with `h₁₁(λ) ≤ 4`, the
  range `cor:app-automatic-hook4` quantifies over.

The functional equation is stated in the coefficient form obtained by clearing the
fractional power.  Differentiating `D = 1 + zD^t` and eliminating `D^t` gives the
polynomial relation `zD'·((1-t)D + t) = D(D-1)`, whose `n`-th coefficient is

    (n-1)·d_n = ∑_{k=1}^{n-1} (1 - (1-t)k)·d_k·d_{n-k},

which is `IsBernoulliRec`.  For a series with `D(0) = 1` that relation is equivalent to
`eq:app-Bernoulli-functional`, and it needs no fractional power of a power series to
state.

Existence and uniqueness of the formal solution hold for every `n`.  What is established
only at the orders the `h₁₁ ≤ 4` analysis consumes is that the *closed form* solves the
recursion (`bernoulliCoeff_rec`, `n ≤ 6`) and satisfies the reflection identity
(`bernoulliCoeff_reflection`, `n ≤ 6`).  At general `n` both are instances of the
Hagen--Rothe convolution for the generalized binomial series, and that convolution is the
gap.  The table, the sign intervals and the 15 conjugations are proved for every `t`, and
do not depend on the gap.

Sorry-free.
-/

namespace EdreiRecon

open Finset

/-! ### The generalized binomial coefficient -/

section Choose

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- `descPochhammer` under `smeval` is the falling product. -/
theorem descPochhammer_smeval_prod (x : K) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = ∏ i ∈ range n, (x - (i : K)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, prod_range_succ]
      simp

/-- `Ring.choose x n = x(x-1)⋯(x-n+1)/n!` over a field of characteristic zero: the form
in which `eq:app-Bernoulli-coefficients` is read. -/
theorem ringChoose_eq_prod_div (x : K) (n : ℕ) :
    Ring.choose x n = (∏ i ∈ range n, (x - (i : K))) / (n.factorial : K) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x n
  rw [descPochhammer_smeval_prod, nsmul_eq_mul] at h
  rw [h, mul_comm, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_one]

theorem ringChoose_two (x : K) : Ring.choose x 2 = x * (x - 1) / 2 := by
  rw [ringChoose_eq_prod_div]; norm_num [prod_range_succ]

theorem ringChoose_three (x : K) : Ring.choose x 3 = x * (x - 1) * (x - 2) / 6 := by
  rw [ringChoose_eq_prod_div]; norm_num [prod_range_succ, Nat.factorial]

theorem ringChoose_four (x : K) :
    Ring.choose x 4 = x * (x - 1) * (x - 2) * (x - 3) / 24 := by
  rw [ringChoose_eq_prod_div]; norm_num [prod_range_succ, Nat.factorial]

theorem ringChoose_five (x : K) :
    Ring.choose x 5 = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) / 120 := by
  rw [ringChoose_eq_prod_div]; norm_num [prod_range_succ, Nat.factorial]

end Choose

/-! ### The reconstructed coefficient sequence -/

section Coeff

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients `eq:app-Bernoulli-coefficients` of the generating function
reconstructed from `μ_t = (1-t)δ₀ + tδ₁`: `d₀ = 1` and `d_n = binom(nt, n-1)/n`. -/
noncomputable def bernoulliCoeff (t : K) : ℕ → K
  | 0 => 1
  | (n + 1) => Ring.choose (((n : K) + 1) * t) n / ((n : K) + 1)

/-- `d̂(μ_t)` as a coefficient sequence in the sense of `Core`: extended by zero to the
negative indices, as `eq:Schur-mu` requires. -/
noncomputable def bernoulliSeq (t : K) (j : ℤ) : K :=
  if 0 ≤ j then bernoulliCoeff t j.toNat else 0

theorem bernoulliSeq_isCoeffSeq (t : K) : IsCoeffSeq (bernoulliSeq t) where
  neg j hj := by simp [bernoulliSeq, not_le.mpr hj]
  zero := by norm_num [bernoulliSeq, bernoulliCoeff]

theorem bernoulliSeq_of_neg (t : K) {j : ℤ} (hj : j < 0) : bernoulliSeq t j = 0 := by
  simp [bernoulliSeq, not_le.mpr hj]

@[simp] theorem bernoulliSeq_natCast (t : K) (n : ℕ) :
    bernoulliSeq t (n : ℤ) = bernoulliCoeff t n := by
  simp [bernoulliSeq]

/-! #### The closed forms through `d₆` -/

@[simp] theorem bernoulliCoeff_zero (t : K) : bernoulliCoeff t 0 = 1 := rfl

@[simp] theorem bernoulliCoeff_one (t : K) : bernoulliCoeff t 1 = 1 := by
  simp [bernoulliCoeff]

theorem bernoulliCoeff_two (t : K) : bernoulliCoeff t 2 = t := by
  rw [bernoulliCoeff, Ring.choose_one_right]
  push_cast
  field_simp

theorem bernoulliCoeff_three (t : K) : bernoulliCoeff t 3 = t * (3 * t - 1) / 2 := by
  rw [bernoulliCoeff, ringChoose_two]
  push_cast
  field_simp
  ring

theorem bernoulliCoeff_four (t : K) :
    bernoulliCoeff t 4 = t * (2 * t - 1) * (4 * t - 1) / 3 := by
  rw [bernoulliCoeff, ringChoose_three]
  push_cast
  field_simp
  ring

theorem bernoulliCoeff_five (t : K) :
    bernoulliCoeff t 5 = t * (5 * t - 1) * (5 * t - 2) * (5 * t - 3) / 24 := by
  rw [bernoulliCoeff, ringChoose_four]
  push_cast
  field_simp
  ring

theorem bernoulliCoeff_six (t : K) :
    bernoulliCoeff t 6 = t * (2 * t - 1) * (3 * t - 1) * (3 * t - 2) * (6 * t - 1) / 10 := by
  rw [bernoulliCoeff, ringChoose_five]
  push_cast
  field_simp
  ring

/-! #### The same values at the integer indices `Core` uses -/

@[simp] theorem bernoulliSeq_zero' (t : K) : bernoulliSeq t 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num, bernoulliSeq_natCast, bernoulliCoeff_zero]

@[simp] theorem bernoulliSeq_one' (t : K) : bernoulliSeq t 1 = 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, bernoulliSeq_natCast, bernoulliCoeff_one]

@[simp] theorem bernoulliSeq_two' (t : K) : bernoulliSeq t 2 = t := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, bernoulliSeq_natCast, bernoulliCoeff_two]

@[simp] theorem bernoulliSeq_three' (t : K) : bernoulliSeq t 3 = t * (3 * t - 1) / 2 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, bernoulliSeq_natCast, bernoulliCoeff_three]

@[simp] theorem bernoulliSeq_four' (t : K) :
    bernoulliSeq t 4 = t * (2 * t - 1) * (4 * t - 1) / 3 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, bernoulliSeq_natCast, bernoulliCoeff_four]

@[simp] theorem bernoulliSeq_neg_one (t : K) : bernoulliSeq t (-1) = 0 :=
  bernoulliSeq_of_neg t (by norm_num)

@[simp] theorem bernoulliSeq_neg_two (t : K) : bernoulliSeq t (-2) = 0 :=
  bernoulliSeq_of_neg t (by norm_num)

@[simp] theorem bernoulliSeq_neg_three (t : K) : bernoulliSeq t (-3) = 0 :=
  bernoulliSeq_of_neg t (by norm_num)

end Coeff

/-! ### The functional equation, in coefficient form -/

section Functional

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient form of `eq:app-Bernoulli-functional`.

`D = 1 + zD^t` with `D(0) = 1` is equivalent, after differentiating and eliminating the
fractional power, to `zD'·((1-t)D + t) = D(D-1)`, whose `(n+2)`-nd coefficient is the
displayed recursion.  Stating it this way keeps everything polynomial. -/
def IsBernoulliRec (t : K) (e : ℕ → K) : Prop :=
  e 0 = 1 ∧ e 1 = 1 ∧ ∀ n : ℕ,
    ((n : K) + 1) * e (n + 2)
      = ∑ k ∈ Ico 1 (n + 2), (1 - (1 - t) * (k : K)) * e k * e (n + 2 - k)

/-- The solution of the recursion, built by strong recursion.  Its role is existence: it
witnesses that `IsBernoulliRec t` is satisfiable, so `bernoulliRec_unique` and
`bernoulliRec_values` are statements about something rather than vacuities. -/
noncomputable def bernoulliRecSeq (t : K) : ℕ → K
  | 0 => 1
  | 1 => 1
  | (n + 2) =>
      (∑ k ∈ (Ico 1 (n + 2)).attach,
          (1 - (1 - t) * ((k : ℕ) : K)) * bernoulliRecSeq t (k : ℕ)
            * bernoulliRecSeq t (n + 2 - (k : ℕ))) / ((n : K) + 1)
  decreasing_by
    · exact (mem_Ico.mp k.2).2
    · have := (mem_Ico.mp k.2).1; omega

omit [CharZero K] in
@[simp] theorem bernoulliRecSeq_zero (t : K) : bernoulliRecSeq t 0 = 1 := by
  rw [bernoulliRecSeq]

omit [CharZero K] in
@[simp] theorem bernoulliRecSeq_one (t : K) : bernoulliRecSeq t 1 = 1 := by
  rw [bernoulliRecSeq]

/-- **Existence of the formal solution.**  Together with `bernoulliRec_unique` this is the
full content of "the functional equation has a unique formal solution with `D(0) = 1`". -/
theorem bernoulliRecSeq_isBernoulliRec (t : K) : IsBernoulliRec t (bernoulliRecSeq t) := by
  refine ⟨bernoulliRecSeq_zero t, bernoulliRecSeq_one t, fun n => ?_⟩
  rw [bernoulliRecSeq]
  rw [Finset.sum_attach (Ico 1 (n + 2))
    (fun k => (1 - (1 - t) * (k : K)) * bernoulliRecSeq t k * bernoulliRecSeq t (n + 2 - k))]
  have hne : ((n : K) + 1) ≠ 0 := by
    have h : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simpa using h
  field_simp

/-- **Uniqueness of the formal solution**, the paper's word *unique* in
`lem:app-Bernoulli`.  The recursion determines every coefficient from the lower ones, so
two sequences satisfying it agree.  Proved for every `n`. -/
theorem bernoulliRec_unique {t : K} {e f : ℕ → K}
    (he : IsBernoulliRec t e) (hf : IsBernoulliRec t f) : e = f := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [he.1, hf.1]
    | 1 => rw [he.2.1, hf.2.1]
    | (m + 2) =>
      have hne : ((m : K) + 1) ≠ 0 := by
        have h : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        simpa using h
      refine mul_left_cancel₀ hne ?_
      rw [he.2.2 m, hf.2.2 m]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      rw [ih k (by omega), ih (m + 2 - k) (by omega)]

/-- The functional equation **forces** the closed forms through order `6`: any sequence
satisfying `IsBernoulliRec` has exactly the coefficients `eq:app-Bernoulli-coefficients`
predicts.  This is the direction the paper's derivation runs in. -/
theorem bernoulliRec_values {t : K} {e : ℕ → K} (he : IsBernoulliRec t e) :
    e 2 = t ∧
    e 3 = t * (3 * t - 1) / 2 ∧
    e 4 = t * (2 * t - 1) * (4 * t - 1) / 3 ∧
    e 5 = t * (5 * t - 1) * (5 * t - 2) * (5 * t - 3) / 24 ∧
    e 6 = t * (2 * t - 1) * (3 * t - 1) * (3 * t - 2) * (6 * t - 1) / 10 := by
  obtain ⟨h0, h1, hrec⟩ := he
  have e2 : e 2 = t := by
    have h := hrec 0
    rw [show Ico 1 2 = {1} from rfl] at h
    norm_num [h1] at h
    exact h
  have e3 : e 3 = t * (3 * t - 1) / 2 := by
    have h := hrec 1
    rw [show Ico 1 3 = {1, 2} from rfl] at h
    norm_num [h1, e2] at h
    linear_combination h / 2
  have e4 : e 4 = t * (2 * t - 1) * (4 * t - 1) / 3 := by
    have h := hrec 2
    rw [show Ico 1 4 = {1, 2, 3} from rfl] at h
    norm_num [h1, e2, e3] at h
    linear_combination h / 3
  have e5 : e 5 = t * (5 * t - 1) * (5 * t - 2) * (5 * t - 3) / 24 := by
    have h := hrec 3
    rw [show Ico 1 5 = {1, 2, 3, 4} from rfl] at h
    norm_num [h1, e2, e3, e4] at h
    linear_combination h / 4
  have e6 : e 6 = t * (2 * t - 1) * (3 * t - 1) * (3 * t - 2) * (6 * t - 1) / 10 := by
    have h := hrec 4
    rw [show Ico 1 6 = {1, 2, 3, 4, 5} from rfl] at h
    norm_num [h1, e2, e3, e4, e5] at h
    linear_combination h / 5
  exact ⟨e2, e3, e4, e5, e6⟩

/-- The solution of the functional equation agrees with the closed form
`eq:app-Bernoulli-coefficients` through order `6`. -/
theorem bernoulliRecSeq_eq_bernoulliCoeff (t : K) {n : ℕ} (hn : n ≤ 6) :
    bernoulliRecSeq t n = bernoulliCoeff t n := by
  obtain ⟨v2, v3, v4, v5, v6⟩ := bernoulliRec_values (bernoulliRecSeq_isBernoulliRec t)
  interval_cases n
  · rw [bernoulliRecSeq_zero, bernoulliCoeff_zero]
  · rw [bernoulliRecSeq_one, bernoulliCoeff_one]
  · rw [v2, bernoulliCoeff_two]
  · rw [v3, bernoulliCoeff_three]
  · rw [v4, bernoulliCoeff_four]
  · rw [v5, bernoulliCoeff_five]
  · rw [v6, bernoulliCoeff_six]

/-- The closed form satisfies the functional equation at the orders that produce
`d₂, …, d₆`.  For `n ≤ 4` this is `[z^{n+2}]` of `zD'·((1-t)D + t) = D(D-1)`. -/
theorem bernoulliCoeff_rec (t : K) {n : ℕ} (hn : n ≤ 4) :
    ((n : K) + 1) * bernoulliCoeff t (n + 2)
      = ∑ k ∈ Ico 1 (n + 2),
          (1 - (1 - t) * (k : K)) * bernoulliCoeff t k * bernoulliCoeff t (n + 2 - k) := by
  interval_cases n <;>
    simp only [show Ico 1 2 = {1} from rfl, show Ico 1 3 = {1, 2} from rfl,
      show Ico 1 4 = {1, 2, 3} from rfl, show Ico 1 5 = {1, 2, 3, 4} from rfl,
      show Ico 1 6 = {1, 2, 3, 4, 5} from rfl] <;>
    norm_num [bernoulliCoeff_two, bernoulliCoeff_three, bernoulliCoeff_four,
      bernoulliCoeff_five, bernoulliCoeff_six] <;>
    ring

/-- The coefficient form of `D_t(z)·D_{1-t}(-z) = 1`, at the orders the paper uses.  The
identity is what makes Edrei reflection act on this family by `t ↦ 1-t`, and is the
`e`-versus-`h` duality behind `eq:app-Bernoulli-conjugation`. -/
theorem bernoulliCoeff_reflection (t : K) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 6) :
    ∑ k ∈ range (n + 1),
      (-1 : K) ^ k * bernoulliCoeff (1 - t) k * bernoulliCoeff t (n - k) = 0 := by
  interval_cases n <;>
    norm_num [sum_range_succ, bernoulliCoeff_two, bernoulliCoeff_three, bernoulliCoeff_four,
      bernoulliCoeff_five, bernoulliCoeff_six] <;>
    ring

end Functional

/-! ### The Schur tests of `eq:app-Bernoulli-table` -/

section Table

variable {K : Type*} [Field K] [CharZero K]

theorem schur_one (t : K) : jacobiTrudi (bernoulliSeq t) ![1] = 1 := by
  simp [jacobiTrudi]

theorem schur_two (t : K) : jacobiTrudi (bernoulliSeq t) ![2] = t := by
  simp [jacobiTrudi]

theorem schur_three (t : K) : jacobiTrudi (bernoulliSeq t) ![3] = t * (3 * t - 1) / 2 := by
  simp [jacobiTrudi]

theorem schur_four (t : K) :
    jacobiTrudi (bernoulliSeq t) ![4] = t * (2 * t - 1) * (4 * t - 1) / 3 := by
  simp [jacobiTrudi]

theorem schur_one_one (t : K) : jacobiTrudi (bernoulliSeq t) ![1, 1] = 1 - t := by
  simp [jacobiTrudi, Matrix.det_fin_two]

theorem schur_two_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 1] = 3 * t * (1 - t) / 2 := by
  simp [jacobiTrudi, Matrix.det_fin_two]
  ring

theorem schur_two_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 2] = t * (1 - t) / 2 := by
  simp [jacobiTrudi, Matrix.det_fin_two]
  ring

theorem schur_three_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3, 1] = t * (1 - t) * (16 * t - 5) / 6 := by
  simp [jacobiTrudi, Matrix.det_fin_two]
  ring

theorem schur_three_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3, 2] = t * (1 - t) * (7 * t - 2) / 6 := by
  simp [jacobiTrudi, Matrix.det_fin_two]
  ring

theorem schur_three_three (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3, 3] = t ^ 2 * (1 - t) * (5 * t - 1) / 12 := by
  simp [jacobiTrudi, Matrix.det_fin_two]
  ring

theorem schur_ones_three (t : K) :
    jacobiTrudi (bernoulliSeq t) ![1, 1, 1] = (1 - t) * (2 - 3 * t) / 2 := by
  simp [jacobiTrudi, Matrix.det_fin_three]
  ring

theorem schur_two_one_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 1, 1] = t * (1 - t) * (11 - 16 * t) / 6 := by
  simp [jacobiTrudi, Matrix.det_fin_three]
  ring

theorem schur_two_two_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 2, 1] = t * (1 - t) * (5 - 7 * t) / 6 := by
  simp [jacobiTrudi, Matrix.det_fin_three]
  ring

theorem schur_two_two_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 2, 2] = t * (1 - t) ^ 2 * (4 - 5 * t) / 12 := by
  simp [jacobiTrudi, Matrix.det_fin_three]
  ring

theorem schur_ones_four (t : K) :
    jacobiTrudi (bernoulliSeq t) ![1, 1, 1, 1] = (1 - t) * (1 - 2 * t) * (3 - 4 * t) / 3 := by
  simp [jacobiTrudi, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    bernoulliCoeff_two, bernoulliCoeff_three]
  ring

end Table

/-! ### `eq:app-Bernoulli-conjugation` for every shape with `h₁₁ ≤ 4`

The 15 nonempty partitions with `h₁₁(λ) = λ₁ + ℓ(λ) - 1 ≤ 4` are

    (1), (2), (3), (4), (1,1), (2,1), (2,2), (3,1), (3,2), (3,3),
    (1³), (2,1,1), (2,2,1), (2,2,2), (1⁴),

and each theorem below is `𝒮_{λ'}(μ_t) = 𝒮_λ(μ_{1-t})` for one of them.  The paper
derives these from `ω(s_λ) = s_{λ'}`; here each is the determinant identity itself. -/

section Conjugation

variable {K : Type*} [Field K] [CharZero K]

/-- `λ = (1)`, self-conjugate. -/
theorem conj_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![1] = jacobiTrudi (bernoulliSeq (1 - t)) ![1] := by
  rw [schur_one, schur_one]

/-- `λ = (2)`, `λ' = (1,1)`. -/
theorem conj_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![1, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![2] := by
  rw [schur_one_one, schur_two]

/-- `λ = (1,1)`, `λ' = (2)`. -/
theorem conj_one_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2] = jacobiTrudi (bernoulliSeq (1 - t)) ![1, 1] := by
  rw [schur_two, schur_one_one]; ring

/-- `λ = (3)`, `λ' = (1³)`. -/
theorem conj_three (t : K) :
    jacobiTrudi (bernoulliSeq t) ![1, 1, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![3] := by
  rw [schur_ones_three, schur_three]; ring

/-- `λ = (1³)`, `λ' = (3)`. -/
theorem conj_ones_three (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3] = jacobiTrudi (bernoulliSeq (1 - t)) ![1, 1, 1] := by
  rw [schur_three, schur_ones_three]; ring

/-- `λ = (4)`, `λ' = (1⁴)`. -/
theorem conj_four (t : K) :
    jacobiTrudi (bernoulliSeq t) ![1, 1, 1, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![4] := by
  rw [schur_ones_four, schur_four]; ring

/-- `λ = (1⁴)`, `λ' = (4)`. -/
theorem conj_ones_four (t : K) :
    jacobiTrudi (bernoulliSeq t) ![4] = jacobiTrudi (bernoulliSeq (1 - t)) ![1, 1, 1, 1] := by
  rw [schur_four, schur_ones_four]; ring

/-- `λ = (2,1)`, self-conjugate. -/
theorem conj_two_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![2, 1] := by
  rw [schur_two_one, schur_two_one]; ring

/-- `λ = (2,2)`, self-conjugate. -/
theorem conj_two_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 2] = jacobiTrudi (bernoulliSeq (1 - t)) ![2, 2] := by
  rw [schur_two_two, schur_two_two]; ring

/-- `λ = (3,1)`, `λ' = (2,1,1)`. -/
theorem conj_three_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 1, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![3, 1] := by
  rw [schur_two_one_one, schur_three_one]; ring

/-- `λ = (2,1,1)`, `λ' = (3,1)`. -/
theorem conj_two_one_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![2, 1, 1] := by
  rw [schur_three_one, schur_two_one_one]; ring

/-- `λ = (3,2)`, `λ' = (2,2,1)`. -/
theorem conj_three_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 2, 1] = jacobiTrudi (bernoulliSeq (1 - t)) ![3, 2] := by
  rw [schur_two_two_one, schur_three_two]; ring

/-- `λ = (2,2,1)`, `λ' = (3,2)`. -/
theorem conj_two_two_one (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3, 2] = jacobiTrudi (bernoulliSeq (1 - t)) ![2, 2, 1] := by
  rw [schur_three_two, schur_two_two_one]; ring

/-- `λ = (3,3)`, `λ' = (2,2,2)`. -/
theorem conj_three_three (t : K) :
    jacobiTrudi (bernoulliSeq t) ![2, 2, 2] = jacobiTrudi (bernoulliSeq (1 - t)) ![3, 3] := by
  rw [schur_two_two_two, schur_three_three]; ring

/-- `λ = (2,2,2)`, `λ' = (3,3)`. -/
theorem conj_two_two_two (t : K) :
    jacobiTrudi (bernoulliSeq t) ![3, 3] = jacobiTrudi (bernoulliSeq (1 - t)) ![2, 2, 2] := by
  rw [schur_three_three, schur_two_two_two]; ring

end Conjugation

/-! ### The sign intervals of `cor:app-automatic-hook4`

Each of the five nonconjugate shapes outside the `2 × 2` square with `h₁₁ ≤ 4` takes a
negative value somewhere on `0 < t < 1`, so none of them is automatic.  The intervals are
given as iff statements, which is stronger than the paper's assertion and pins the
endpoints.  The one-row shapes `(3)` and `(4)` need only `0 < t`; the two-row shapes need
`t < 1` as well, since the factor `1 - t` carries a sign. -/

section Signs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem schur_three_neg_iff {t : K} (h0 : 0 < t) :
    jacobiTrudi (bernoulliSeq t) ![3] < 0 ↔ t < 1 / 3 := by
  rw [schur_three]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg h0.le (by linarith : (0 : K) ≤ 3 * t - 1)]
  · intro h
    nlinarith [mul_pos h0 (by linarith : (0 : K) < 1 - 3 * t)]

theorem schur_four_neg_iff {t : K} (h0 : 0 < t) :
    jacobiTrudi (bernoulliSeq t) ![4] < 0 ↔ 1 / 4 < t ∧ t < 1 / 2 := by
  rw [schur_four]
  constructor
  · intro h
    constructor
    · by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : (0 : K) ≤ 1 - 2 * t))
        (by linarith : (0 : K) ≤ 1 - 4 * t)]
    · by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : (0 : K) ≤ 2 * t - 1))
        (by linarith : (0 : K) ≤ 4 * t - 1)]
  · rintro ⟨ha, hb⟩
    nlinarith [mul_pos (mul_pos h0 (by linarith : (0 : K) < 1 - 2 * t))
      (by linarith : (0 : K) < 4 * t - 1)]

theorem schur_three_one_neg_iff {t : K} (h0 : 0 < t) (h1 : t < 1) :
    jacobiTrudi (bernoulliSeq t) ![3, 1] < 0 ↔ t < 5 / 16 := by
  rw [schur_three_one]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : (0 : K) ≤ 1 - t))
      (by linarith : (0 : K) ≤ 16 * t - 5)]
  · intro h
    nlinarith [mul_pos (mul_pos h0 (by linarith : (0 : K) < 1 - t))
      (by linarith : (0 : K) < 5 - 16 * t)]

theorem schur_three_two_neg_iff {t : K} (h0 : 0 < t) (h1 : t < 1) :
    jacobiTrudi (bernoulliSeq t) ![3, 2] < 0 ↔ t < 2 / 7 := by
  rw [schur_three_two]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : (0 : K) ≤ 1 - t))
      (by linarith : (0 : K) ≤ 7 * t - 2)]
  · intro h
    nlinarith [mul_pos (mul_pos h0 (by linarith : (0 : K) < 1 - t))
      (by linarith : (0 : K) < 2 - 7 * t)]

theorem schur_three_three_neg_iff {t : K} (h0 : 0 < t) (h1 : t < 1) :
    jacobiTrudi (bernoulliSeq t) ![3, 3] < 0 ↔ t < 1 / 5 := by
  rw [schur_three_three]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_nonneg (pow_pos h0 2).le (by linarith : (0 : K) ≤ 1 - t))
      (by linarith : (0 : K) ≤ 5 * t - 1)]
  · intro h
    nlinarith [mul_pos (mul_pos (pow_pos h0 2) (by linarith : (0 : K) < 1 - t))
      (by linarith : (0 : K) < 1 - 5 * t)]

/-- A concrete witness for each of the five shapes: a value of `t` at which the test is
strictly negative.  This is the content `cor:app-automatic-hook4` consumes — none of the
five is automatic — read off over `ℚ` so no ordered-field argument is needed. -/
theorem schur_hook4_witnesses :
    jacobiTrudi (bernoulliSeq (1 / 6 : ℚ)) ![3] < 0 ∧
    jacobiTrudi (bernoulliSeq (3 / 8 : ℚ)) ![4] < 0 ∧
    jacobiTrudi (bernoulliSeq (5 / 32 : ℚ)) ![3, 1] < 0 ∧
    jacobiTrudi (bernoulliSeq (1 / 7 : ℚ)) ![3, 2] < 0 ∧
    jacobiTrudi (bernoulliSeq (1 / 10 : ℚ)) ![3, 3] < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [schur_three]; norm_num
  · rw [schur_four]; norm_num
  · rw [schur_three_one]; norm_num
  · rw [schur_three_two]; norm_num
  · rw [schur_three_three]; norm_num

end Signs

/-! ### Numerical checks at rational `t`

Every symbolic identity above is pinned to concrete rational values, so a wrong constant
fails here rather than surviving as a plausible-looking polynomial. -/

section Numerics

/-- `eq:app-Bernoulli-coefficients` reads `binom(nt, n-1)/n`, not `binom(nt+n-2, n-1)/n`.
The two disagree first at `n = 3`, and `t = 1/2` separates them: the reconstructed
coefficient is `1/8`, while the shifted argument gives `5/8`. -/
theorem bernoulliCoeff_three_half : bernoulliCoeff (1 / 2 : ℚ) 3 = 1 / 8 := by
  rw [bernoulliCoeff_three]; norm_num

theorem ringChoose_shifted_three_half :
    Ring.choose (3 * (1 / 2 : ℚ) + 1) 2 / 3 = 5 / 8 := by
  rw [ringChoose_two]; norm_num

theorem bernoulliCoeff_four_third : bernoulliCoeff (1 / 3 : ℚ) 4 = -1 / 81 := by
  rw [bernoulliCoeff_four]; norm_num

theorem schur_three_num :
    jacobiTrudi (bernoulliSeq (1 / 3 : ℚ)) ![3] = 0 ∧
    jacobiTrudi (bernoulliSeq (2 / 5 : ℚ)) ![3] = 1 / 25 := by
  constructor <;> · rw [schur_three]; norm_num

theorem schur_four_num :
    jacobiTrudi (bernoulliSeq (1 / 3 : ℚ)) ![4] = -1 / 81 ∧
    jacobiTrudi (bernoulliSeq (2 / 5 : ℚ)) ![4] = -2 / 125 := by
  constructor <;> · rw [schur_four]; norm_num

theorem schur_three_one_num :
    jacobiTrudi (bernoulliSeq (1 / 3 : ℚ)) ![3, 1] = 1 / 81 ∧
    jacobiTrudi (bernoulliSeq (2 / 5 : ℚ)) ![3, 1] = 7 / 125 := by
  constructor <;> · rw [schur_three_one]; norm_num

theorem schur_three_two_num :
    jacobiTrudi (bernoulliSeq (1 / 3 : ℚ)) ![3, 2] = 1 / 81 ∧
    jacobiTrudi (bernoulliSeq (2 / 5 : ℚ)) ![3, 2] = 4 / 125 := by
  constructor <;> · rw [schur_three_two]; norm_num

theorem schur_three_three_num :
    jacobiTrudi (bernoulliSeq (1 / 3 : ℚ)) ![3, 3] = 1 / 243 ∧
    jacobiTrudi (bernoulliSeq (2 / 5 : ℚ)) ![3, 3] = 1 / 125 := by
  constructor <;> · rw [schur_three_three]; norm_num

end Numerics

end EdreiRecon
