/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PencilSpectrum
import ExtSinc.StaircaseSturm

/-!
# A witness for the §3 Sturm hypotheses

`thm:odd-staircase` of `../shields-2026-exterior-sinc-hierarchies.tex`, §3 (`sec:sturm`) runs on
two hypotheses about a symbol `d`: that every Toeplitz window `T_{n,k}` has nonnegative minors
(`lem:strict-pf`), and that every window determinant is strictly positive (`eq:strict-rect`).
Nothing in the tree used to inhabit them.  A finite Pólya-frequency symbol cannot: strictness at
*every* window shape needs infinitely many roots, and on `f(-t) = ∏_{y ∈ ys}(1 + yt)` the
determinant vanishes as soon as the window outruns the root count.

The symbol `d_m = 1/m!`, that is `f(-t) = e^t`, is a witness, and both halves are elementary.

**The determinant.**  Scaling row `i` of `T_{n,k}` by `(k+i)!` turns the entry `1/(k+i-l)!` into
the descending factorial `(k+i)^{\underline{l}}` — including the zeros above the diagonal, where
the descending factorial picks up a vanishing factor on its own.  Column `l` is then a *monic
polynomial of degree `l`* evaluated at `k+i`, so the determinant is the Vandermonde determinant
of `k, k+1, …, k+n-1`:
\[
  \det T_{n,k} \;=\; \frac{\prod_{i<i'}(i'-i)}{\prod_{i<n}(k+i)!} \;>\; 0 .
\]

**The minors.**  `e^t = \lim_N (1 + t/N)^N`, and each `(1 + t/N)^N` *is* a finite
Pólya-frequency symbol, so `minorsNonneg_symbolWindow_rootProd` applies to it.  Its coefficients
`\binom{N}{m}N^{-m}` converge to `1/m!`, a minor is a polynomial in the entries and therefore
continuous, and a limit of nonnegative numbers is nonnegative.

## Main results

* `expSymbol` — `d_m = 1/m!`, and `binomSymbol N` — the coefficients of `(1 + t/N)^N`.
* `det_symbolWindow_expSymbol`, `det_symbolWindow_expSymbol_pos` — **`eq:strict-rect`**.
* `minorsNonneg_symbolWindow_expSymbol` — **`lem:strict-pf`, the nonnegativity half**.
* `isStaircaseArray_expSymbol`, `expSymbol_splits` — the §3 conclusions, now unconditional.

Sorry-free.
-/

open Filter Topology Polynomial

namespace ExtSinc

/-! ### The symbol -/

/-- The coefficients of `e^t`. -/
noncomputable def expSymbol : ℕ → ℝ := fun m => ((Nat.factorial m : ℕ) : ℝ)⁻¹

theorem expSymbol_zero : expSymbol 0 = 1 := by simp [expSymbol]

theorem expSymbol_pos (m : ℕ) : 0 < expSymbol m := by
  rw [expSymbol]
  positivity

/-! ### The window determinant

Rows scaled by `(k+i)!` turn the window into descending factorials, and those are monic
polynomials of the right degrees. -/

/-- Scaling row `i` by `(k+i)!` turns the entry into a descending factorial — the zeros above
the diagonal included, since `descFactorial` vanishes exactly when the shift is negative. -/
theorem factorial_mul_expSymbol (k i l : ℕ) :
    (Nat.factorial (k + i) : ℝ) * (if k + i < l then 0 else expSymbol (k + i - l))
      = ((Nat.descFactorial (k + i) l : ℕ) : ℝ) := by
  by_cases h : k + i < l
  · rw [ite_eq_left h, mul_zero, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero]
  · rw [ite_eq_right h]
    have hle : l ≤ k + i := not_lt.mp h
    have hfac : Nat.descFactorial (k + i) l * Nat.factorial (k + i - l)
        = Nat.factorial (k + i) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial l) _, mul_assoc]
      calc (k + i).choose l * (Nat.factorial l * Nat.factorial (k + i - l))
          = (k + i).choose l * Nat.factorial l * Nat.factorial (k + i - l) := by ring
        _ = Nat.factorial (k + i) := Nat.choose_mul_factorial_mul_factorial hle
    have hne : ((Nat.factorial (k + i - l) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac' : Nat.factorial (k + i)
        = Nat.factorial (k + i - l) * Nat.descFactorial (k + i) l := by
      rw [mul_comm]; exact hfac.symm
    rw [expSymbol]
    field_simp
    exact_mod_cast hfac' 

/-- **Paper §3 `eq:strict-rect`, evaluated.**  The window determinant of `e^t` is a Vandermonde
determinant divided by a product of factorials. -/
theorem det_symbolWindow_expSymbol (k n : ℕ) :
    (∏ i : Fin n, ((Nat.factorial (k + (i : ℕ)) : ℕ) : ℝ)) * (symbolWindow expSymbol k n).det
      = (Matrix.vandermonde (fun i : Fin n => (((k + (i : ℕ) : ℕ)) : ℝ))).det := by
  have hrow : (Matrix.of fun i l : Fin n =>
      ((Nat.factorial (k + (i : ℕ)) : ℕ) : ℝ) * symbolWindow expSymbol k n i l)
      = Matrix.of fun i l : Fin n =>
        (descPochhammer ℝ (l : ℕ)).eval ((((k + (i : ℕ)) : ℕ)) : ℝ) := by
    ext i l
    rw [Matrix.of_apply, Matrix.of_apply, symbolWindow, Matrix.of_apply,
      descPochhammer_eval_eq_descFactorial]
    exact factorial_mul_expSymbol k i l
  rw [← Matrix.det_mul_column (fun i : Fin n => ((Nat.factorial (k + (i : ℕ)) : ℕ) : ℝ)), hrow]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin n => (((k + (i : ℕ) : ℕ)) : ℝ)) (fun l : Fin n => descPochhammer ℝ (l : ℕ))
    (fun l => descPochhammer_natDegree ℝ (l : ℕ)) (fun l => monic_descPochhammer ℝ (l : ℕ))).symm

/-- **Paper §3 `eq:strict-rect` for `e^t`.**  Every window determinant is strictly positive. -/
theorem det_symbolWindow_expSymbol_pos (k n : ℕ) : 0 < (symbolWindow expSymbol k n).det := by
  have hvan : 0 < (Matrix.vandermonde (fun i : Fin n => (((k + (i : ℕ) : ℕ)) : ℝ))).det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have : ((k + (i : ℕ) : ℕ) : ℝ) < ((k + (j : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_lt_add_left hij' k
    linarith
  have hfac : 0 < ∏ i : Fin n, ((Nat.factorial (k + (i : ℕ)) : ℕ) : ℝ) :=
    Finset.prod_pos fun i _ => by positivity
  nlinarith [det_symbolWindow_expSymbol k n]

/-! ### The minors, as a limit of finite Pólya-frequency symbols

`(1 + t/N)^N` has coefficients `\binom{N}{m}N^{-m}` and is a product of `N` root factors, so
`minorsNonneg_symbolWindow_rootProd` applies to it verbatim. -/

/-- The coefficients of `(1 + yt)^N`. -/
noncomputable def binomSymbol (N : ℕ) (y : ℝ) : ℕ → ℝ := rootProdCoeff (List.replicate N y)

theorem rootProdCoeff_cons_zero (y : ℝ) (ys : List ℝ) :
    rootProdCoeff (y :: ys) 0 = rootProdCoeff ys 0 := by
  simp [rootProdCoeff, convCoeff]

theorem rootProdCoeff_cons_succ (y : ℝ) (ys : List ℝ) (m : ℕ) :
    rootProdCoeff (y :: ys) (m + 1)
      = rootProdCoeff ys (m + 1) + y * rootProdCoeff ys m := by
  rw [rootProdCoeff, convCoeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∀ s ∈ Finset.range m,
      (if m + 1 - s = 0 then (1 : ℝ) else if m + 1 - s = 1 then y else 0)
        * rootProdCoeff ys s = 0 := by
    intro s hs
    have hs' : s < m := Finset.mem_range.mp hs
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [Finset.sum_eq_zero hzero]
  simp only [Nat.add_sub_cancel_left, Nat.sub_self]
  norm_num
  ring

theorem binomSymbol_apply (N : ℕ) (y : ℝ) (m : ℕ) :
    binomSymbol N y m = (N.choose m : ℝ) * y ^ m := by
  induction N generalizing m with
  | zero =>
    rcases m with _ | m
    · simp [binomSymbol, rootProdCoeff]
    · simp [binomSymbol, rootProdCoeff]
  | succ N ih =>
    rcases m with _ | m
    · rw [binomSymbol, List.replicate_succ, rootProdCoeff_cons_zero,
        rootProdCoeff_zero]
      simp
    · rw [binomSymbol, List.replicate_succ, rootProdCoeff_cons_succ]
      have h1 : rootProdCoeff (List.replicate N y) (m + 1) = (N.choose (m + 1) : ℝ) * y ^ (m + 1) :=
        ih (m + 1)
      have h2 : rootProdCoeff (List.replicate N y) m = (N.choose m : ℝ) * y ^ m := ih m
      rw [h1, h2, Nat.choose_succ_succ' N m]
      push_cast
      ring

theorem minorsNonneg_symbolWindow_binomSymbol {y : ℝ} (hy : 0 ≤ y) (N k n r : ℕ) :
    MinorsNonneg r (symbolWindow (binomSymbol N y) k n) :=
  minorsNonneg_symbolWindow_rootProd
    (fun z hz => by rw [List.eq_of_mem_replicate hz]; exact hy) k n r

/-! ### The coefficients converge -/

/-- `N^{\underline m}/N^m → 1`. -/
theorem tendsto_descFactorial_div (m : ℕ) :
    Tendsto (fun N : ℕ => ((N.descFactorial m : ℕ) : ℝ) / (N : ℝ) ^ m) atTop (𝓝 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ᶠ N : ℕ in atTop,
        ((N.descFactorial (m + 1) : ℕ) : ℝ) / (N : ℝ) ^ (m + 1)
          = (1 - (m : ℝ) / (N : ℝ)) * (((N.descFactorial m : ℕ) : ℝ) / (N : ℝ) ^ m) := by
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by
        have : 0 < N := by omega
        exact_mod_cast this
      have hsub : (((N - m : ℕ) : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := by
        have : m ≤ N := by omega
        push_cast [this]
        ring
      rw [Nat.descFactorial_succ, Nat.cast_mul, hsub, pow_succ]
      field_simp
    have hlim : Tendsto (fun N : ℕ => (1 - (m : ℝ) / (N : ℝ))
        * (((N.descFactorial m : ℕ) : ℝ) / (N : ℝ) ^ m)) atTop (𝓝 (1 * 1)) := by
      refine Tendsto.mul ?_ ih
      have : Tendsto (fun N : ℕ => (m : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
      simpa using tendsto_const_nhds.sub this
    rw [one_mul] at hlim
    exact hlim.congr' (hstep.mono fun N hN => hN.symm)

/-- **The approximants converge to the exponential coefficients.** -/
theorem tendsto_binomSymbol (m : ℕ) :
    Tendsto (fun N : ℕ => binomSymbol N ((N : ℝ)⁻¹) m) atTop (𝓝 (expSymbol m)) := by
  have hrw : ∀ᶠ N : ℕ in atTop, binomSymbol N ((N : ℝ)⁻¹) m
      = (((Nat.factorial m : ℕ) : ℝ))⁻¹ * (((N.descFactorial m : ℕ) : ℝ) / (N : ℝ) ^ m) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hchoose : ((N.descFactorial m : ℕ) : ℝ)
        = ((Nat.factorial m : ℕ) : ℝ) * ((N.choose m : ℕ) : ℝ) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose N m)
    have hmne : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [binomSymbol_apply, hchoose, inv_pow]
    field_simp
  have hlim : Tendsto (fun N : ℕ => (((Nat.factorial m : ℕ) : ℝ))⁻¹
      * (((N.descFactorial m : ℕ) : ℝ) / (N : ℝ) ^ m)) atTop
        (𝓝 ((((Nat.factorial m : ℕ) : ℝ))⁻¹ * 1)) :=
    tendsto_const_nhds.mul (tendsto_descFactorial_div m)
  rw [mul_one] at hlim
  exact (hlim.congr' (hrw.mono fun N hN => hN.symm)).congr fun _ => rfl

/-! ### The minors of the exponential windows -/

/-- **Paper §3 `lem:strict-pf`, the nonnegativity half, for `e^t`.**  Every minor of every
Toeplitz window is nonnegative, as a limit of the finite Pólya-frequency case. -/
theorem minorsNonneg_symbolWindow_expSymbol (k n r : ℕ) :
    MinorsNonneg r (symbolWindow expSymbol k n) := by
  intro f g hf hg
  have hmat : Tendsto (fun N : ℕ =>
      ((symbolWindow (binomSymbol N ((N : ℝ)⁻¹)) k n).submatrix f g)) atTop
      (𝓝 ((symbolWindow expSymbol k n).submatrix f g)) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp only [Matrix.submatrix_apply, symbolWindow, Matrix.of_apply]
    by_cases hlt : k + (f a : ℕ) < (g b : ℕ)
    · simp only [ite_eq_left hlt]
      exact tendsto_const_nhds
    · simp only [ite_eq_right hlt]
      exact tendsto_binomSymbol _
  have hcontdet : Continuous fun M : Matrix (Fin r) (Fin r) ℝ => M.det :=
    continuous_id.matrix_det
  have hdet : Tendsto (fun N : ℕ =>
      ((symbolWindow (binomSymbol N ((N : ℝ)⁻¹)) k n).submatrix f g).det) atTop
      (𝓝 (((symbolWindow expSymbol k n).submatrix f g).det)) :=
    (hcontdet.tendsto _).comp hmat
  refine ge_of_tendsto hdet ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hy : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := by positivity
  exact minorsNonneg_symbolWindow_binomSymbol hy N k n r f g hf hg

/-! ### The §3 conclusions, unconditionally

Both hypotheses of `thm:odd-staircase` are now theorems for `e^t`, so its conclusions hold
outright rather than conditionally. -/

/-- **`thm:odd-staircase` for `e^t`**: the residual polynomials at odd rank form a staircase
array, with no hypothesis left standing. -/
theorem isStaircaseArray_expSymbol {k : ℕ} (hodd : Odd k) :
    SturmArray.IsStaircaseArray (fun n => staircaseReduced expSymbol k n) k :=
  isStaircaseArray_of_staircase expSymbol_zero hodd
    (fun j n r => minorsNonneg_symbolWindow_expSymbol j n r)
    (fun j n => det_symbolWindow_expSymbol_pos j n)

/-- The residual polynomials of `e^t` split over `ℝ` at every odd rank. -/
theorem expSymbol_splits {k : ℕ} (hodd : Odd k) {n : ℕ} (hn : k ≤ n) :
    (staircaseReduced expSymbol k n).Splits :=
  splits_staircaseReduced expSymbol_zero hn hodd
    (fun r => minorsNonneg_symbolWindow_expSymbol k n r)
    (det_symbolWindow_expSymbol_pos k n)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.det_symbolWindow_expSymbol_pos' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms det_symbolWindow_expSymbol_pos

/--
info: 'ExtSinc.minorsNonneg_symbolWindow_expSymbol' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms minorsNonneg_symbolWindow_expSymbol

/--
info: 'ExtSinc.isStaircaseArray_expSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isStaircaseArray_expSymbol

/-- info: 'ExtSinc.expSymbol_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expSymbol_splits

end ExtSinc
