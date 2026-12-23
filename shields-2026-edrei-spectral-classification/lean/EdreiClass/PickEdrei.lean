/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.Rigidity
import Shields.Analysis.Complex.PickFunction

/-!
# Pick–Edrei maximality

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`sec:exterior-asymptotics`, `subsec:maximality-Pick`, `thm:Pick-Edrei`,
`eq:Pick-factorization`).

Everything is proved for the **finite-parameter** factorization `eq:Pick-factorization`,
`f(z) = e^{-γz} ∏_{i<a} (1 - z/x_i)^{m_i} / ∏_{j<b} (1 + z/y_j)^{n_j}` with `γ ≥ 0`,
`x_i > 0`, `y_j > 0` and `m_i, n_j : ℕ`.  The paper states `thm:Pick-Edrei` for real
meromorphic `f` on all of `ℂ`, where the products may be infinite and the summability of
`∑ m_i/x_i + ∑ n_j/y_j` is a conclusion; that generality is *not* proved here, and no
theorem below claims it.

Proved, with no analytic hypothesis:

* `im_edreiR`, `edreiWeight_pos`, `im_edreiR_pos`, `im_edreiR_nonneg` — `eq:PickR` and
  `eq:Rprime` in the coordinates of `eq:Pick-factorization`:
  `Im R(z) = Im z · (γ + ∑ m_i x_i/|x_i - z|² + ∑ n_j y_j/|z + y_j|²)`.
* `logDeriv_edreiProduct`, `pickTransform_edreiProduct` — `R = -z f'/f` for
  `eq:Pick-factorization` is the atomic Nevanlinna function `edreiR`.
* `mapsUpper_edreiProduct`, `edreiProduct_zero`, `edreiProduct_conj` — **the converse
  half of `thm:Pick-Edrei`**, the one the paper calls immediate: the factorization is real
  meromorphic, normalized, and its `R` maps the open upper half-plane into itself.
* `hasDerivAt_edreiR_zero`, `deriv_edreiProduct_zero`, `sum_reciprocal_eq_neg_deriv_sub` —
  `R'(0) = γ + ∑ m_i/x_i + ∑ n_j/y_j` and `R'(0) = -f'(0)`, so the reciprocal sum equals
  `-f'(0) - γ`, which is the paper's `d_1 - γ`.
* `tendsto_sub_mul_pickTransform`, `tendsto_residue_of_zero`, `tendsto_residue_of_pole` —
  the residue of `R` at a zero of multiplicity `m` is `-m x`, and at a pole of order `n`
  at `-y` it is `-n y`.  Stated for an arbitrary `f` with a local factorization, not only
  for `eq:Pick-factorization`.
* `residue_im_eq_zero_and_re_nonpos` — a Pick function has a **real and nonpositive**
  residue at a real point.  The paper takes this from `Donoghue1974`, Ch.~II, p.~26; here
  it is proved from the half-plane condition alone, by approaching the point along the
  rays of direction `θ` and closing the interval `(0, π)`.
* `pos_of_zero_of_pick`, `neg_of_pole_of_pick` — the sign consequence: a zero of a Pick
  symbol at a nonzero real point is positive and a pole is negative.

Conditional on `AtomicPickData`:

* `eqOn_edreiProduct_of_atomicPickData` — **the forward half of `thm:Pick-Edrei`**.  Given
  the atomic canonical representation of `R`, integrating `-R(z)/z` and using `f(0) = 1`
  gives `eq:Pick-factorization` off the zeros and poles.

`AtomicPickData` carries the one analytic input that is not proved: the Nevanlinna–Pick
canonical representation of `Donoghue1974`, Ch.~II, Thm.~I, specialized by the reflection
lemma (Ch.~II, Lem.~2) to an atomic measure on the pole set.  Mathlib has neither — no
Pick or Nevanlinna class, no Herglotz representation, no Stieltjes inversion — so the
representation sits in the type of the theorem that consumes it rather than as a `sorry`.
`atomicPickData_edreiProduct` shows the bundle is inhabited, so nothing downstream is
vacuous.

Not formalized at all: the infinite-parameter class, where the reciprocal summability is a
conclusion drawn from finiteness of `R'(0)` rather than an artifact of finitely many
parameters; and the genus-zero product convergence that summability buys.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace PickEdrei

variable {a b : ℕ} {γ : ℝ} {x : Fin a → ℝ} {m : Fin a → ℕ} {y : Fin b → ℝ} {n : Fin b → ℕ}
variable {z : ℂ}

/-! ## The transform `R = -z f'/f` -/

/-- Paper `eq:PickR` for an arbitrary `f`: the transform `R(z) = -z f'(z)/f(z)` whose
Pick property is the hypothesis of `thm:Pick-Edrei`. -/
noncomputable def pickTransform (f : ℂ → ℂ) (z : ℂ) : ℂ := -z * logDeriv f z

/-- The hypothesis of `thm:Pick-Edrei`: `-z f'/f` maps the open upper half-plane into
itself. -/
def MapsUpper (f : ℂ → ℂ) : Prop := ∀ z : ℂ, 0 < z.im → 0 < (pickTransform f z).im

/-- The Pick (Nevanlinna) class condition in its classical closed form, `Im R ≥ 0` on the
open upper half-plane.  It is what the canonical representation of `Donoghue1974`,
Ch.~II, Thm.~I is stated for, and unlike `MapsUpper` it admits the constant symbol. -/
def IsPick (f : ℂ → ℂ) : Prop := ∀ z : ℂ, 0 < z.im → 0 ≤ (pickTransform f z).im

theorem MapsUpper.isPick {f : ℂ → ℂ} (h : MapsUpper f) : IsPick f := fun z hz => (h z hz).le

/-! ## The factorization `eq:Pick-factorization`

Multiplicities are explicit: `m i` is the multiplicity of the zero `x i` and `n j` the order
of the pole at `-y j`.  Repetitions in `x` or `y` are permitted and simply add. -/

/-- The numerator of `eq:Pick-factorization`, `e^{-γz} ∏_i (1 - z/x_i)^{m_i}`. -/
noncomputable def edreiNumer (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * z) * ∏ i, (1 - z / (x i : ℂ)) ^ m i

/-- The denominator of `eq:Pick-factorization`, `∏_j (1 + z/y_j)^{n_j}`. -/
noncomputable def edreiDenom (y : Fin b → ℝ) (n : Fin b → ℕ) (z : ℂ) : ℂ :=
  ∏ j, (1 + z / (y j : ℂ)) ^ n j

/-- Paper `eq:Pick-factorization` — the normalized Schoenberg–Edrei factorization
`f(z) = e^{-γz} ∏_i (1 - z/x_i)^{m_i} / ∏_j (1 + z/y_j)^{n_j}`, with finitely many
parameters. -/
noncomputable def edreiProduct (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ)
    (n : Fin b → ℕ) (z : ℂ) : ℂ :=
  edreiNumer γ x m z / edreiDenom y n z

/-- Paper `eq:PickR` in the coordinates of `eq:Pick-factorization`:
`R(z) = γz + ∑_i m_i z/(x_i - z) + ∑_j n_j z/(z + y_j)`. -/
noncomputable def edreiR (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ)
    (n : Fin b → ℕ) (z : ℂ) : ℂ :=
  (γ : ℂ) * z + (∑ i, (m i : ℂ) * z / ((x i : ℂ) - z))
    + ∑ j, (n j : ℂ) * z / (z + (y j : ℂ))

/-- Paper `eq:Rprime` in the coordinates of `eq:Pick-factorization`: the positive weight
`γ + ∑_i m_i x_i/|x_i - z|² + ∑_j n_j y_j/|z + y_j|²`. -/
noncomputable def edreiWeight (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ)
    (n : Fin b → ℕ) (z : ℂ) : ℝ :=
  γ + (∑ i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z))
    + ∑ j, (n j : ℝ) * y j / Complex.normSq (z + (y j : ℂ))

/-! ### The imaginary part of `R` -/

theorem im_mul_div_sub (M X : ℝ) (z : ℂ) :
    ((M : ℂ) * z / ((X : ℂ) - z)).im = M * X * z.im / Complex.normSq ((X : ℂ) - z) := by
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, zero_mul, add_zero, sub_zero, zero_sub]
  ring

theorem im_mul_div_add (N Y : ℝ) (z : ℂ) :
    ((N : ℂ) * z / (z + (Y : ℂ))).im = N * Y * z.im / Complex.normSq (z + (Y : ℂ)) := by
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, zero_mul, add_zero, sub_zero]
  ring

/-- **Paper `eq:PickR` and `eq:Rprime`.**  `Im R(z) = (Im z) · W(z)` with `W` the weight of
`edreiWeight`.  This is `Rigidity.im_pickR` carried over to the coordinates of
`eq:Pick-factorization`, with the multiplicities explicit. -/
theorem im_edreiR (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ) (n : Fin b → ℕ)
    (z : ℂ) : (edreiR γ x m y n z).im = z.im * edreiWeight γ x m y n z := by
  have hm : ∀ i : Fin a, ((m i : ℂ) * z / ((x i : ℂ) - z)).im
      = (m i : ℝ) * x i * z.im / Complex.normSq ((x i : ℂ) - z) := by
    intro i
    have hc : ((m i : ℕ) : ℂ) = (((m i : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, im_mul_div_sub]
  have hn : ∀ j : Fin b, ((n j : ℂ) * z / (z + (y j : ℂ))).im
      = (n j : ℝ) * y j * z.im / Complex.normSq (z + (y j : ℂ)) := by
    intro j
    have hc : ((n j : ℕ) : ℂ) = (((n j : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, im_mul_div_add]
  rw [edreiR, edreiWeight, Complex.add_im, Complex.add_im, Complex.im_sum, Complex.im_sum]
  simp only [hm, hn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Positivity of the weight -/

theorem edreiWeight_nonneg (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (z : ℂ) :
    0 ≤ edreiWeight γ x m y n z := by
  have h1 : (0 : ℝ) ≤ ∑ i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) :=
    Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i).le) (Complex.normSq_nonneg _)
  have h2 : (0 : ℝ) ≤ ∑ j, (n j : ℝ) * y j / Complex.normSq (z + (y j : ℂ)) :=
    Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy j).le) (Complex.normSq_nonneg _)
  rw [edreiWeight]
  linarith

/-- **Paper `eq:Rprime`.**  The weight is strictly positive off the zeros and poles, as
soon as the symbol is nonconstant. -/
theorem edreiWeight_pos (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hnd : 0 < γ ∨ (∃ i, m i ≠ 0) ∨ ∃ j, n j ≠ 0) {z : ℂ}
    (hzx : ∀ i, (x i : ℂ) - z ≠ 0) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    0 < edreiWeight γ x m y n z := by
  have h1 : (0 : ℝ) ≤ ∑ i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) :=
    Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i).le) (Complex.normSq_nonneg _)
  have h2 : (0 : ℝ) ≤ ∑ j, (n j : ℝ) * y j / Complex.normSq (z + (y j : ℂ)) :=
    Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy j).le) (Complex.normSq_nonneg _)
  rw [edreiWeight]
  rcases hnd with hg | ⟨i, hi⟩ | ⟨j, hj⟩
  · linarith
  · have hpos : (0 : ℝ) < ∑ i, (m i : ℝ) * x i / Complex.normSq ((x i : ℂ) - z) := by
      refine Finset.sum_pos' (fun i _ =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i).le) (Complex.normSq_nonneg _))
        ⟨i, Finset.mem_univ i, ?_⟩
      exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (hx i))
        (Complex.normSq_pos.mpr (hzx i))
    linarith
  · have hpos : (0 : ℝ) < ∑ j, (n j : ℝ) * y j / Complex.normSq (z + (y j : ℂ)) := by
      refine Finset.sum_pos' (fun j _ =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy j).le) (Complex.normSq_nonneg _))
        ⟨j, Finset.mem_univ j, ?_⟩
      exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) (hy j))
        (Complex.normSq_pos.mpr (hzy j))
    linarith

theorem ofReal_sub_ne_zero_of_im_ne_zero (X : ℝ) (hz : z.im ≠ 0) : (X : ℂ) - z ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im,
    neg_eq_zero] at this
  exact this

theorem add_ofReal_ne_zero_of_im_ne_zero (Y : ℝ) (hz : z.im ≠ 0) : z + (Y : ℂ) ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
  exact this

/-- **Paper `thm:Pick-Edrei`, the Pick property of the factorization.**  `Im R > 0` on the
open upper half-plane. -/
theorem im_edreiR_pos (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hnd : 0 < γ ∨ (∃ i, m i ≠ 0) ∨ ∃ j, n j ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    0 < (edreiR γ x m y n z).im := by
  rw [im_edreiR]
  exact mul_pos hz (edreiWeight_pos hγ hx hy hnd
    (fun i => ofReal_sub_ne_zero_of_im_ne_zero _ hz.ne')
    (fun j => add_ofReal_ne_zero_of_im_ne_zero _ hz.ne'))

/-- The closed Pick inequality, which unlike `im_edreiR_pos` needs no nondegeneracy: the
constant symbol has `R ≡ 0`. -/
theorem im_edreiR_nonneg (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) {z : ℂ}
    (hz : 0 ≤ z.im) : 0 ≤ (edreiR γ x m y n z).im := by
  rw [im_edreiR]
  exact mul_nonneg hz (edreiWeight_nonneg hγ hx hy z)

/-! ## `R` is the transform of the factorization -/

theorem one_sub_div_ne_zero {X w : ℂ} (hX : X ≠ 0) (h : X - w ≠ 0) : 1 - w / X ≠ 0 := by
  intro hc
  exact h (sub_eq_zero_of_eq ((div_eq_one_iff_eq hX).mp (sub_eq_zero.mp hc).symm).symm)

theorem one_add_div_ne_zero {Y w : ℂ} (hY : Y ≠ 0) (h : w + Y ≠ 0) : 1 + w / Y ≠ 0 := by
  intro hc
  refine h ?_
  have h1 : w / Y = -1 := by linear_combination hc
  have h2 : w = -Y := by
    field_simp at h1
    linear_combination h1
  rw [h2]
  ring

theorem hasDerivAt_one_sub_div (X w : ℂ) : HasDerivAt (fun v : ℂ => 1 - v / X) (-(1 / X)) w := by
  have h : HasDerivAt (fun v : ℂ => v / X) (1 / X) w := by
    simpa using (hasDerivAt_id w).div_const X
  simpa using h.const_sub 1

theorem hasDerivAt_one_add_div (Y w : ℂ) : HasDerivAt (fun v : ℂ => 1 + v / Y) (1 / Y) w := by
  have h : HasDerivAt (fun v : ℂ => v / Y) (1 / Y) w := by
    simpa using (hasDerivAt_id w).div_const Y
  simpa using h.const_add 1

theorem logDeriv_one_sub_div {X w : ℂ} (hX : X ≠ 0) (h : X - w ≠ 0) :
    logDeriv (fun v : ℂ => 1 - v / X) w = -1 / (X - w) := by
  have hne : (1 : ℂ) - w / X ≠ 0 := one_sub_div_ne_zero hX h
  rw [logDeriv_apply, (hasDerivAt_one_sub_div X w).deriv]
  field_simp

theorem logDeriv_one_add_div {Y w : ℂ} (hY : Y ≠ 0) (h : w + Y ≠ 0) :
    logDeriv (fun v : ℂ => 1 + v / Y) w = 1 / (w + Y) := by
  have hne : (1 : ℂ) + w / Y ≠ 0 := one_add_div_ne_zero hY h
  rw [logDeriv_apply, (hasDerivAt_one_add_div Y w).deriv]
  field_simp
  rw [add_comm Y w, div_self h]

theorem differentiable_edreiNumer : Differentiable ℂ (edreiNumer γ x m) :=
  ((differentiable_id.const_mul _).cexp).mul
    (Differentiable.fun_finsetProd fun i _ =>
      (((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const _)).pow (m i)))

theorem differentiable_edreiDenom : Differentiable ℂ (edreiDenom y n) :=
  Differentiable.fun_finsetProd fun j _ =>
    (((differentiable_const (1 : ℂ)).add (differentiable_id.div_const _)).pow (n j))

theorem edreiNumer_ne_zero (hx : ∀ i, 0 < x i) (hzx : ∀ i, (x i : ℂ) - z ≠ 0) :
    edreiNumer γ x m z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (one_sub_div_ne_zero (Complex.ofReal_ne_zero.mpr (hx i).ne') (hzx i)))

theorem edreiDenom_ne_zero (hy : ∀ j, 0 < y j) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    edreiDenom y n z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (one_add_div_ne_zero (Complex.ofReal_ne_zero.mpr (hy j).ne') (hzy j))

theorem edreiProduct_ne_zero (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hzx : ∀ i, (x i : ℂ) - z ≠ 0) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    edreiProduct γ x m y n z ≠ 0 :=
  div_ne_zero (edreiNumer_ne_zero hx hzx) (edreiDenom_ne_zero hy hzy)

theorem logDeriv_edreiNumer (hx : ∀ i, 0 < x i) (hzx : ∀ i, (x i : ℂ) - z ≠ 0) :
    logDeriv (edreiNumer γ x m) z = -(γ : ℂ) - ∑ i, (m i : ℂ) / ((x i : ℂ) - z) := by
  have hxne : ∀ i, ((x i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hx i).ne'
  have hfac : ∀ i : Fin a, (1 : ℂ) - z / (x i : ℂ) ≠ 0 := fun i =>
    one_sub_div_ne_zero (hxne i) (hzx i)
  have hprod : (∏ i, ((1 : ℂ) - z / (x i : ℂ)) ^ m i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hfac i)
  have hmul : logDeriv (edreiNumer γ x m) z
      = logDeriv (fun w : ℂ => Complex.exp (-(γ : ℂ) * w)) z
        + logDeriv (fun w : ℂ => ∏ i, (1 - w / (x i : ℂ)) ^ m i) z :=
    logDeriv_mul z (Complex.exp_ne_zero _) hprod
      ((differentiable_id.const_mul _).cexp z)
      (DifferentiableAt.fun_finsetProd fun i _ =>
        (((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const _)).pow (m i)))
  have hsum : logDeriv (fun w : ℂ => ∏ i, (1 - w / (x i : ℂ)) ^ m i) z
      = ∑ i, logDeriv (fun w : ℂ => (1 - w / (x i : ℂ)) ^ m i) z :=
    logDeriv_fun_prod (fun i _ => pow_ne_zero _ (hfac i))
      (fun i _ =>
        (((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const _)).pow (m i)))
  have hterm : ∀ i : Fin a, logDeriv (fun w : ℂ => (1 - w / (x i : ℂ)) ^ m i) z
      = -(m i : ℂ) / ((x i : ℂ) - z) := by
    intro i
    rw [logDeriv_fun_pow ((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.div_const _)) (m i), logDeriv_one_sub_div (hxne i) (hzx i)]
    ring
  rw [hmul, Rigidity.logDeriv_exp_linear, hsum]
  simp only [hterm, neg_div]
  rw [Finset.sum_neg_distrib]
  ring

theorem logDeriv_edreiDenom (hy : ∀ j, 0 < y j) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    logDeriv (edreiDenom y n) z = ∑ j, (n j : ℂ) / (z + (y j : ℂ)) := by
  have hyne : ∀ j, ((y j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hfac : ∀ j : Fin b, (1 : ℂ) + z / (y j : ℂ) ≠ 0 := fun j =>
    one_add_div_ne_zero (hyne j) (hzy j)
  have hdiff : ∀ j : Fin b, DifferentiableAt ℂ (fun w : ℂ => 1 + w / (y j : ℂ)) z :=
    fun j => (differentiableAt_const (1 : ℂ)).add (differentiableAt_id.div_const _)
  have hsum : logDeriv (fun w : ℂ => ∏ j, (1 + w / (y j : ℂ)) ^ n j) z
      = ∑ j, logDeriv (fun w : ℂ => (1 + w / (y j : ℂ)) ^ n j) z :=
    logDeriv_fun_prod (fun j _ => pow_ne_zero _ (hfac j))
      (fun j _ => (hdiff j).pow (n j))
  have hterm : ∀ j : Fin b, logDeriv (fun w : ℂ => (1 + w / (y j : ℂ)) ^ n j) z
      = (n j : ℂ) / (z + (y j : ℂ)) := by
    intro j
    rw [logDeriv_fun_pow (hdiff j) (n j), logDeriv_one_add_div (hyne j) (hzy j)]
    ring
  rw [show (edreiDenom y n) = (fun w : ℂ => ∏ j, (1 + w / (y j : ℂ)) ^ n j) from rfl, hsum]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- **Paper `eq:PickR`.**  The logarithmic derivative of `eq:Pick-factorization` is
`f'/f = -γ - ∑_i m_i/(x_i - z) - ∑_j n_j/(z + y_j)`. -/
theorem logDeriv_edreiProduct (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hzx : ∀ i, (x i : ℂ) - z ≠ 0) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    logDeriv (edreiProduct γ x m y n) z
      = -(γ : ℂ) - (∑ i, (m i : ℂ) / ((x i : ℂ) - z))
        - ∑ j, (n j : ℂ) / (z + (y j : ℂ)) := by
  rw [show (edreiProduct γ x m y n) = (fun w : ℂ => edreiNumer γ x m w / edreiDenom y n w)
      from rfl,
    logDeriv_fun_div z (edreiNumer_ne_zero hx hzx) (edreiDenom_ne_zero hy hzy)
      (differentiable_edreiNumer z) (differentiable_edreiDenom z),
    logDeriv_edreiNumer hx hzx, logDeriv_edreiDenom hy hzy]

/-- **Paper `eq:PickR`.**  `R = -z f'/f` for the factorization `eq:Pick-factorization` is
the atomic Nevanlinna function `edreiR`. -/
theorem pickTransform_edreiProduct (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hzx : ∀ i, (x i : ℂ) - z ≠ 0) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    pickTransform (edreiProduct γ x m y n) z = edreiR γ x m y n z := by
  have h1 : ∀ i : Fin a, (m i : ℂ) * z / ((x i : ℂ) - z)
      = z * ((m i : ℂ) / ((x i : ℂ) - z)) := fun i => by ring
  have h2 : ∀ j : Fin b, (n j : ℂ) * z / (z + (y j : ℂ))
      = z * ((n j : ℂ) / (z + (y j : ℂ))) := fun j => by ring
  rw [pickTransform, logDeriv_edreiProduct hx hy hzx hzy]
  simp only [edreiR, h1, h2, ← Finset.mul_sum]
  ring

/-! ## `thm:Pick-Edrei`, the converse -/

/-- The normalization `f(0) = 1` of `thm:Pick-Edrei`. -/
@[simp] theorem edreiProduct_zero (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ)
    (n : Fin b → ℕ) : edreiProduct γ x m y n 0 = 1 := by
  simp [edreiProduct, edreiNumer, edreiDenom]

/-- `eq:Pick-factorization` is real meromorphic: it commutes with conjugation. -/
theorem edreiProduct_conj (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ)
    (n : Fin b → ℕ) (z : ℂ) :
    edreiProduct γ x m y n ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (edreiProduct γ x m y n z) := by
  simp only [edreiProduct, edreiNumer, edreiDenom, map_div₀, map_mul, map_prod, map_pow,
    map_sub, map_add, map_one, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]

/-- **Paper `thm:Pick-Edrei`, the converse** ("the converse is immediate"), for finitely
many parameters.  If `f` is the normalized Schoenberg–Edrei factorization
`eq:Pick-factorization` with `γ ≥ 0`, `x_i > 0`, `y_j > 0` and the symbol nonconstant, then
`R = -z f'/f` maps the open upper half-plane into itself.

The reciprocal-sum condition of `thm:Pick-Edrei` is vacuous here: with finitely many
parameters `∑_i m_i/x_i + ∑_j n_j/y_j` is a finite sum.  Its exact value is
`sum_reciprocal_eq_neg_deriv_sub`. -/
theorem mapsUpper_edreiProduct (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hnd : 0 < γ ∨ (∃ i, m i ≠ 0) ∨ ∃ j, n j ≠ 0) :
    MapsUpper (edreiProduct γ x m y n) := by
  intro z hz
  rw [pickTransform_edreiProduct hx hy
    (fun i => ofReal_sub_ne_zero_of_im_ne_zero _ hz.ne')
    (fun j => add_ofReal_ne_zero_of_im_ne_zero _ hz.ne')]
  exact im_edreiR_pos hγ hx hy hnd hz

/-! ## `R'(0)` and the reciprocal sum -/

/-- Paper `eq:Rprime` in the coordinates of `eq:Pick-factorization`:
`R'(z) = γ + ∑_i m_i x_i/(x_i - z)² + ∑_j n_j y_j/(z + y_j)²`. -/
noncomputable def edreiDeriv (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ)
    (n : Fin b → ℕ) (z : ℂ) : ℂ :=
  (γ : ℂ) + (∑ i, (m i : ℂ) * (x i : ℂ) / ((x i : ℂ) - z) ^ 2)
    + ∑ j, (n j : ℂ) * (y j : ℂ) / (z + (y j : ℂ)) ^ 2

theorem hasDerivAt_edreiR (hzx : ∀ i, (x i : ℂ) - z ≠ 0) (hzy : ∀ j, z + (y j : ℂ) ≠ 0) :
    HasDerivAt (edreiR γ x m y n) (edreiDeriv γ x m y n z) z := by
  have h0 : HasDerivAt (fun w : ℂ => (γ : ℂ) * w) (γ : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (γ : ℂ)
  have h1 : ∀ i : Fin a, HasDerivAt (fun w : ℂ => (m i : ℂ) * w / ((x i : ℂ) - w))
      ((m i : ℂ) * (x i : ℂ) / ((x i : ℂ) - z) ^ 2) z := by
    intro i
    have hn : HasDerivAt (fun w : ℂ => (m i : ℂ) * w) (m i : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((m i : ℂ))
    have hd : HasDerivAt (fun w : ℂ => (x i : ℂ) - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub ((x i : ℂ))
    refine (hn.div hd (hzx i)).congr_deriv ?_
    field_simp
    ring
  have h2 : ∀ j : Fin b, HasDerivAt (fun w : ℂ => (n j : ℂ) * w / (w + (y j : ℂ)))
      ((n j : ℂ) * (y j : ℂ) / (z + (y j : ℂ)) ^ 2) z := by
    intro j
    have hn : HasDerivAt (fun w : ℂ => (n j : ℂ) * w) (n j : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((n j : ℂ))
    have hd : HasDerivAt (fun w : ℂ => w + (y j : ℂ)) 1 z := by
      simpa using (hasDerivAt_id z).add_const ((y j : ℂ))
    refine (hn.div hd (hzy j)).congr_deriv ?_
    field_simp
    ring
  exact (h0.add (HasDerivAt.fun_sum fun i _ => h1 i)).add (HasDerivAt.fun_sum fun j _ => h2 j)

/-- **Paper `subsec:maximality-Pick`.**  `R'(0) = γ + ∑_i m_i/x_i + ∑_j n_j/y_j`. -/
theorem hasDerivAt_edreiR_zero (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    HasDerivAt (edreiR γ x m y n)
      ((γ : ℂ) + (∑ i, (m i : ℂ) / (x i : ℂ)) + ∑ j, (n j : ℂ) / (y j : ℂ)) 0 := by
  have hxne : ∀ i, ((x i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hx i).ne'
  have hyne : ∀ j, ((y j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hzx : ∀ i, (x i : ℂ) - 0 ≠ 0 := fun i => by simpa using hxne i
  have hzy : ∀ j, (0 : ℂ) + (y j : ℂ) ≠ 0 := fun j => by simpa using hyne j
  refine (hasDerivAt_edreiR (γ := γ) (m := m) (n := n) hzx hzy).congr_deriv ?_
  rw [edreiDeriv]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_zero]
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add]
    field_simp

/-- **Paper `subsec:maximality-Pick`.**  `R'(0) = -f'(0)`, evaluated on
`eq:Pick-factorization` itself. -/
theorem deriv_edreiProduct_zero (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    deriv (edreiProduct γ x m y n) 0
      = -((γ : ℂ) + (∑ i, (m i : ℂ) / (x i : ℂ)) + ∑ j, (n j : ℂ) / (y j : ℂ)) := by
  have hxne : ∀ i, ((x i : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hx i).ne'
  have hyne : ∀ j, ((y j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hzx : ∀ i, (x i : ℂ) - 0 ≠ 0 := fun i => by simpa using hxne i
  have hzy : ∀ j, (0 : ℂ) + (y j : ℂ) ≠ 0 := fun j => by simpa using hyne j
  have h := logDeriv_edreiProduct (γ := γ) (m := m) (n := n) (z := 0) hx hy hzx hzy
  rw [logDeriv_apply, edreiProduct_zero, div_one] at h
  rw [h]
  simp only [sub_zero, zero_add]
  ring

/-- **Paper `subsec:maximality-Pick`.**  The reciprocal sum is not merely finite but equal
to `-f'(0) - γ`, which is `d_1 - γ` in the normalization `eq:hchi`. -/
theorem sum_reciprocal_eq_neg_deriv_sub (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    (∑ i, (m i : ℂ) / (x i : ℂ)) + ∑ j, (n j : ℂ) / (y j : ℂ)
      = -deriv (edreiProduct γ x m y n) 0 - (γ : ℂ) := by
  rw [deriv_edreiProduct_zero hx hy]
  ring

/-! ## The residue of `R` at a zero or a pole

`subsec:maximality-Pick` computes the residue of `R = -z f'/f` at a zero and at a pole of
`f`, and reads the sign of the atom off the sign of the residue.  Both halves are proved
here without the canonical representation: the residue is a logarithmic-derivative
computation, and the sign of a residue at a real point follows from the half-plane
condition alone by an approach along the rays through that point. -/

theorem logDeriv_sub_const_zpow (x₀ w : ℂ) (k : ℤ) :
    logDeriv (fun v : ℂ => (v - x₀) ^ k) w = (k : ℂ) / (w - x₀) := by
  have hd : DifferentiableAt ℂ (fun v : ℂ => v - x₀) w := differentiableAt_id.sub_const x₀
  have hderiv : deriv (fun v : ℂ => v - x₀) w = 1 := ((hasDerivAt_id w).sub_const x₀).deriv
  rw [logDeriv_fun_zpow hd k, logDeriv_apply, hderiv]
  ring

/-- **Paper `subsec:maximality-Pick`, the residue of `R`.**  If `f = (w - x₀)^k g` on a
punctured neighborhood of `x₀` with `g` analytic and nonvanishing at `x₀`, then
`(w - x₀) R(w) → -k x₀`.  Taking `k = m ≥ 0` gives a zero of multiplicity `m` with residue
`-m x₀`; taking `k = -n` gives a pole of order `n` with residue `n x₀`. -/
theorem tendsto_sub_mul_pickTransform {f g : ℂ → ℂ} {x₀ : ℂ} {k : ℤ}
    (hg : AnalyticAt ℂ g x₀) (hgx : g x₀ ≠ 0)
    (hf : ∀ᶠ w in 𝓝[≠] x₀, f w = (w - x₀) ^ k * g w) :
    Tendsto (fun w => (w - x₀) * pickTransform f w) (𝓝[≠] x₀) (𝓝 (-(k : ℂ) * x₀)) := by
  have hgd : ∀ᶠ w in 𝓝 x₀, DifferentiableAt ℂ g w := by
    filter_upwards [hg.eventually_analyticAt] with w hw using hw.differentiableAt
  have hgne : ∀ᶠ w in 𝓝 x₀, g w ≠ 0 := hg.continuousAt.eventually_ne hgx
  have hcomb : ∀ᶠ w in 𝓝[≠] x₀,
      f w = (w - x₀) ^ k * g w ∧ DifferentiableAt ℂ g w ∧ g w ≠ 0 :=
    hf.and ((hgd.and hgne).filter_mono nhdsWithin_le_nhds)
  obtain ⟨U, hUo, hxU, hUsub⟩ := mem_nhdsWithin.mp hcomb
  have hVo : IsOpen (U ∩ {x₀}ᶜ) := hUo.inter isOpen_compl_singleton
  have hVmem : U ∩ {x₀}ᶜ ∈ 𝓝[≠] x₀ := by
    rw [Set.inter_comm]
    exact inter_mem_nhdsWithin _ (hUo.mem_nhds hxU)
  have hkey : ∀ w ∈ U ∩ {x₀}ᶜ, (w - x₀) * pickTransform f w
      = -w * ((k : ℂ) + (w - x₀) * logDeriv g w) := by
    intro w hw
    obtain ⟨hfw, hgdw, hgnew⟩ := hUsub hw
    have hwne : w - x₀ ≠ 0 := sub_ne_zero_of_ne hw.2
    have heq : f =ᶠ[𝓝 w] fun v : ℂ => (v - x₀) ^ k * g v := by
      filter_upwards [hVo.mem_nhds hw] with v hv using (hUsub hv).1
    have hzne : (w - x₀) ^ k ≠ 0 := zpow_ne_zero _ hwne
    have hdsub : DifferentiableAt ℂ (fun v : ℂ => v - x₀) w := differentiableAt_id.sub_const x₀
    have hdz : DifferentiableAt ℂ (fun v : ℂ => (v - x₀) ^ k) w := hdsub.zpow (Or.inl hwne)
    have hlog : logDeriv f w = (k : ℂ) / (w - x₀) + logDeriv g w := by
      have h1 : logDeriv f w = logDeriv (fun v : ℂ => (v - x₀) ^ k * g v) w := by
        rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.self_of_nhds]
      rw [h1, logDeriv_fun_mul w hzne hgnew hdz hgdw, logDeriv_sub_const_zpow]
    rw [pickTransform, hlog]
    field_simp
  have hcontlog : ContinuousAt (logDeriv g) x₀ :=
    (hg.deriv.continuousAt).div hg.continuousAt hgx
  have hCA : ContinuousAt (fun w : ℂ => -w * ((k : ℂ) + (w - x₀) * logDeriv g w)) x₀ := by
    refine ContinuousAt.mul continuousAt_id.neg ?_
    exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hcontlog)
  have hval : (-x₀ * ((k : ℂ) + (x₀ - x₀) * logDeriv g x₀)) = -(k : ℂ) * x₀ := by
    simp only [sub_self, zero_mul, add_zero]
    ring
  have hlim : Tendsto (fun w : ℂ => -w * ((k : ℂ) + (w - x₀) * logDeriv g w)) (𝓝[≠] x₀)
      (𝓝 (-(k : ℂ) * x₀)) := by
    rw [← hval]
    exact hCA.continuousWithinAt
  refine hlim.congr' ?_
  filter_upwards [hVmem] with w hw using (hkey w hw).symm

/-- **Paper `subsec:maximality-Pick`.**  At a zero of `f` of multiplicity `p`, the residue
of `R = -z f'/f` is `-p x₀`. -/
theorem tendsto_residue_of_zero {f g : ℂ → ℂ} {x₀ : ℂ} {p : ℕ}
    (hg : AnalyticAt ℂ g x₀) (hgx : g x₀ ≠ 0)
    (hf : ∀ᶠ w in 𝓝[≠] x₀, f w = (w - x₀) ^ p * g w) :
    Tendsto (fun w => (w - x₀) * pickTransform f w) (𝓝[≠] x₀) (𝓝 (-(p : ℂ) * x₀)) := by
  have h := tendsto_sub_mul_pickTransform (f := f) (k := (p : ℤ)) hg hgx
    (by filter_upwards [hf] with w hw; rw [hw, zpow_natCast])
  simpa using h

/-- **Paper `subsec:maximality-Pick`.**  At a pole of `f` of order `q`, the residue of
`R = -z f'/f` is `q x₀`; at `x₀ = -y` this is `-q y`. -/
theorem tendsto_residue_of_pole {f g : ℂ → ℂ} {x₀ : ℂ} {q : ℕ}
    (hg : AnalyticAt ℂ g x₀) (hgx : g x₀ ≠ 0)
    (hf : ∀ᶠ w in 𝓝[≠] x₀, f w = g w / (w - x₀) ^ q) :
    Tendsto (fun w => (w - x₀) * pickTransform f w) (𝓝[≠] x₀) (𝓝 ((q : ℂ) * x₀)) := by
  have h := tendsto_sub_mul_pickTransform (f := f) (k := -(q : ℤ)) hg hgx
    (by
      filter_upwards [hf] with w hw
      rw [hw, zpow_neg, zpow_natCast, inv_mul_eq_div])
  simpa using h

/-! ### The sign of a residue

`residue_im_eq_zero_and_re_nonpos` — a function with nonnegative imaginary part on the open
upper half-plane has a real and nonpositive residue at a real point — is paper-independent and
lives in `Shields.Analysis.Complex.PickFunction`, shared across the papers in this repository.
Nothing was dropped in the move and the statement did not change; the re-export is so that
every reference below resolves as before.

It is what replaces the appeal to `Donoghue1974`, Ch.~II, p.~26 for the negativity of the
residues: the proof there reads the sign off the canonical representation, and the shared one
is local — `z` approaches `x₀` along the ray of direction `θ`, the half-plane inequality gives
`Im c · cos θ - Re c · sin θ ≥ 0` for every `θ` in `(0, π)`, the two endpoints of the closure
give `Im c = 0`, and `θ = π/2` gives `Re c ≤ 0`. -/

export Shields (residue_im_eq_zero_and_re_nonpos)

/-- **Paper `thm:Pick-Edrei`.**  A zero of `f` at a nonzero real point is positive when
`R = -z f'/f` maps the upper half-plane into the closed upper half-plane.  The
normalization `f(0) = 1` is what supplies `x₀ ≠ 0`. -/
theorem pos_of_zero_of_pick {f g : ℂ → ℂ} {x₀ : ℝ} {p : ℕ} (hpick : IsPick f)
    (hx₀ : x₀ ≠ 0) (hp : p ≠ 0)
    (hg : AnalyticAt ℂ g ((x₀ : ℝ) : ℂ)) (hgx : g ((x₀ : ℝ) : ℂ) ≠ 0)
    (hf : ∀ᶠ w in 𝓝[≠] ((x₀ : ℝ) : ℂ), f w = (w - ((x₀ : ℝ) : ℂ)) ^ p * g w) :
    0 < x₀ := by
  obtain ⟨-, hre⟩ :=
    residue_im_eq_zero_and_re_nonpos hpick (tendsto_residue_of_zero hg hgx hf)
  have hval : (-(p : ℂ) * ((x₀ : ℝ) : ℂ)) = ((-(p : ℝ) * x₀ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_re] at hre
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  rcases lt_trichotomy x₀ 0 with h | h | h
  · nlinarith
  · exact absurd h hx₀
  · exact h

/-- **Paper `thm:Pick-Edrei`.**  A pole of `f` at a nonzero real point is negative when
`R = -z f'/f` maps the upper half-plane into the closed upper half-plane; writing the pole
as `-y` gives `y > 0`. -/
theorem neg_of_pole_of_pick {f g : ℂ → ℂ} {x₀ : ℝ} {q : ℕ} (hpick : IsPick f)
    (hx₀ : x₀ ≠ 0) (hq : q ≠ 0)
    (hg : AnalyticAt ℂ g ((x₀ : ℝ) : ℂ)) (hgx : g ((x₀ : ℝ) : ℂ) ≠ 0)
    (hf : ∀ᶠ w in 𝓝[≠] ((x₀ : ℝ) : ℂ), f w = g w / (w - ((x₀ : ℝ) : ℂ)) ^ q) :
    x₀ < 0 := by
  obtain ⟨-, hre⟩ :=
    residue_im_eq_zero_and_re_nonpos hpick (tendsto_residue_of_pole hg hgx hf)
  have hval : ((q : ℂ) * ((x₀ : ℝ) : ℂ)) = (((q : ℝ) * x₀ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_re] at hre
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  rcases lt_trichotomy x₀ 0 with h | h | h
  · exact h
  · exact absurd h hx₀
  · nlinarith

/-! ## `thm:Pick-Edrei`, the forward direction

The forward direction consumes the Nevanlinna–Pick canonical representation of
`Donoghue1974`, Ch.~II, Thm.~I together with the reflection lemma (Ch.~II, Lem.~2) that
kills the measure off the pole set.  Neither is in Mathlib and neither is proved here; both
are carried by `AtomicPickData`, whose `hrepr` field is exactly the representation the
paper's proof arrives at.  What is proved is the step after it: integrating `-R(z)/z` and
using `f(0) = 1` recovers `eq:Pick-factorization`. -/

/-- The zeros `x_i` and poles `-y_j` of `eq:Pick-factorization`. -/
def atomSet (x : Fin a → ℝ) (y : Fin b → ℝ) : Set ℂ :=
  (Set.range fun i => ((x i : ℝ) : ℂ)) ∪ Set.range fun j => -((y j : ℝ) : ℂ)

theorem finite_atomSet (x : Fin a → ℝ) (y : Fin b → ℝ) : (atomSet x y).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem mem_compl_atomSet_iff {z : ℂ} :
    z ∈ (atomSet x y)ᶜ ↔ (∀ i, (x i : ℂ) - z ≠ 0) ∧ ∀ j, z + (y j : ℂ) ≠ 0 := by
  simp only [atomSet, Set.mem_compl_iff, Set.mem_union, Set.mem_range, not_or, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => sub_ne_zero_of_ne (h1 i),
      fun j hj => h2 j (add_eq_zero_iff_eq_neg.mp hj).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => sub_ne_zero.mp (h1 i),
      fun j hj => h2 j (add_eq_zero_iff_eq_neg.mpr hj.symm)⟩

theorem isOpen_compl_atomSet : IsOpen (atomSet x y)ᶜ :=
  (finite_atomSet x y).isClosed.isOpen_compl

theorem isPreconnected_compl_atomSet : IsPreconnected (atomSet x y)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (finite_atomSet x y).countable).isPreconnected

theorem zero_mem_compl_atomSet (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    (0 : ℂ) ∈ (atomSet x y)ᶜ := by
  refine mem_compl_atomSet_iff.mpr ⟨fun i => ?_, fun j => ?_⟩
  · simpa using Complex.ofReal_ne_zero.mpr (hx i).ne'
  · simpa using Complex.ofReal_ne_zero.mpr (hy j).ne'

theorem differentiableOn_compl_atomSet_edreiProduct (hy : ∀ j, 0 < y j) :
    DifferentiableOn ℂ (edreiProduct γ x m y n) (atomSet x y)ᶜ := by
  intro z hz
  obtain ⟨-, hzy⟩ := mem_compl_atomSet_iff.mp hz
  exact ((differentiable_edreiNumer z).div (differentiable_edreiDenom z)
    (edreiDenom_ne_zero hy hzy)).differentiableWithinAt

/-- The analytic input of `thm:Pick-Edrei`, bundled: the Nevanlinna–Pick canonical
representation of `Donoghue1974`, Ch.~II, Thm.~I, specialized by the reflection lemma
(Ch.~II, Lem.~2) to an atomic measure on the pole set with simple poles and negative
residues, and normalized by `R(0) = 0`.  The field `hrepr` is that representation in the
form `subsec:maximality-Pick` writes it,
`R(z) = γz + ∑_i m_i z/(x_i - z) + ∑_j n_j z/(z + y_j)`.

Nothing here proves the representation; it sits in the type of every result that consumes
it.  `atomicPickData_edreiProduct` shows the bundle is inhabited. -/
structure AtomicPickData (f : ℂ → ℂ) (γ : ℝ) (x : Fin a → ℝ) (m : Fin a → ℕ)
    (y : Fin b → ℝ) (n : Fin b → ℕ) : Prop where
  /-- The exponential factor is nonnegative. -/
  hγ : 0 ≤ γ
  /-- The zeros are positive. -/
  hx : ∀ i, 0 < x i
  /-- The poles are negative, written `-y_j` with `y_j > 0`. -/
  hy : ∀ j, 0 < y j
  /-- The normalization of `thm:Pick-Edrei`. -/
  hf0 : f 0 = 1
  /-- `f` is holomorphic off its zeros and poles. -/
  hdiff : DifferentiableOn ℂ f (atomSet x y)ᶜ
  /-- `f` has no zero off the listed ones. -/
  hne : ∀ z ∈ (atomSet x y)ᶜ, f z ≠ 0
  /-- The canonical representation of `R = -z f'/f`. -/
  hrepr : ∀ z ∈ (atomSet x y)ᶜ, pickTransform f z = edreiR γ x m y n z

/-- The bundle is inhabited: `eq:Pick-factorization` itself satisfies it, with the
representation supplied by `pickTransform_edreiProduct`. -/
theorem atomicPickData_edreiProduct (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    AtomicPickData (edreiProduct γ x m y n) γ x m y n where
  hγ := hγ
  hx := hx
  hy := hy
  hf0 := edreiProduct_zero γ x m y n
  hdiff := differentiableOn_compl_atomSet_edreiProduct hy
  hne := fun z hz => by
    obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
    exact edreiProduct_ne_zero hx hy hzx hzy
  hrepr := fun z hz => by
    obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
    exact pickTransform_edreiProduct hx hy hzx hzy

/-- **Paper `thm:Pick-Edrei`, the forward direction**, conditional on the canonical
representation carried by `AtomicPickData`.  A real meromorphic `f` with `f(0) = 1` whose
`R = -z f'/f` admits the atomic representation is the normalized Schoenberg–Edrei
factorization `eq:Pick-factorization`, on the complement of its zeros and poles.

The reciprocal sum is finite here because the parameter families are finite; its exact
value `-f'(0) - γ` is `sum_reciprocal_eq_neg_deriv_sub`.  The infinite-parameter case,
where the summability is a genuine conclusion drawn from `R'(0) < ∞`, is not formalized. -/
theorem eqOn_edreiProduct_of_atomicPickData {f : ℂ → ℂ}
    (D : AtomicPickData f γ x m y n) :
    Set.EqOn f (edreiProduct γ x m y n) (atomSet x y)ᶜ := by
  have hSo : IsOpen (atomSet x y)ᶜ := isOpen_compl_atomSet
  have hSc : IsPreconnected (atomSet x y)ᶜ := isPreconnected_compl_atomSet
  have h0S : (0 : ℂ) ∈ (atomSet x y)ᶜ := zero_mem_compl_atomSet D.hx D.hy
  have hgd : DifferentiableOn ℂ (edreiProduct γ x m y n) (atomSet x y)ᶜ :=
    differentiableOn_compl_atomSet_edreiProduct D.hy
  have hgne : ∀ z ∈ (atomSet x y)ᶜ, edreiProduct γ x m y n z ≠ 0 := by
    intro z hz
    obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
    exact edreiProduct_ne_zero D.hx D.hy hzx hzy
  -- away from the origin the two logarithmic derivatives agree, by canceling `-z`
  have hoff : ∀ z ∈ (atomSet x y)ᶜ, z ≠ 0 →
      logDeriv f z = logDeriv (edreiProduct γ x m y n) z := by
    intro z hz hz0
    obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
    have h1 : -z * logDeriv f z = edreiR γ x m y n z := D.hrepr z hz
    have h2 : -z * logDeriv (edreiProduct γ x m y n) z = edreiR γ x m y n z :=
      pickTransform_edreiProduct D.hx D.hy hzx hzy
    exact mul_left_cancel₀ (neg_ne_zero.mpr hz0) (h1.trans h2.symm)
  -- at the origin, by continuity of both logarithmic derivatives
  have hanaf : AnalyticOnNhd ℂ f (atomSet x y)ᶜ := D.hdiff.analyticOnNhd hSo
  have hanag : AnalyticOnNhd ℂ (edreiProduct γ x m y n) (atomSet x y)ᶜ :=
    hgd.analyticOnNhd hSo
  have hcf : ContinuousAt (logDeriv f) 0 :=
    ((hanaf 0 h0S).deriv.continuousAt).div (hanaf 0 h0S).continuousAt (D.hne 0 h0S)
  have hcg : ContinuousAt (logDeriv (edreiProduct γ x m y n)) 0 :=
    ((hanag 0 h0S).deriv.continuousAt).div (hanag 0 h0S).continuousAt (hgne 0 h0S)
  have hmem : (atomSet x y)ᶜ \ {(0 : ℂ)} ∈ 𝓝[≠] (0 : ℂ) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hSo.mem_nhds h0S)) self_mem_nhdsWithin
  have hat0 : logDeriv f 0 = logDeriv (edreiProduct γ x m y n) 0 := by
    have t1 : Tendsto (logDeriv f) (𝓝[≠] (0 : ℂ)) (𝓝 (logDeriv f 0)) :=
      hcf.continuousWithinAt
    have t2 : Tendsto (logDeriv (edreiProduct γ x m y n)) (𝓝[≠] (0 : ℂ))
        (𝓝 (logDeriv (edreiProduct γ x m y n) 0)) := hcg.continuousWithinAt
    refine tendsto_nhds_unique t1 (Filter.Tendsto.congr' ?_ t2)
    filter_upwards [hmem] with w hw
    exact (hoff w hw.1 (by simpa using hw.2)).symm
  have heq : Set.EqOn (logDeriv f) (logDeriv (edreiProduct γ x m y n)) (atomSet x y)ᶜ := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact hat0
    · exact hoff w hw hw0
  obtain ⟨c, -, hc⟩ := (logDeriv_eqOn_iff D.hdiff hgd hSo hSc hgne D.hne).mp heq
  have hc1 : c = 1 := by
    have h := hc h0S
    rw [D.hf0] at h
    simpa using h.symm
  intro w hw
  rw [hc hw, hc1]
  simp

end PickEdrei

end EdreiClass
