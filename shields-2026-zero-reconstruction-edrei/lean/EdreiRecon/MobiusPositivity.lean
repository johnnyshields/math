/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.HausdorffToeplitz
import EdreiRecon.MobiusRigidity
import Shields.LinearAlgebra.Matrix.UnitRowLaplace

/-!
# `thm:mobius-rigidity`, clause (2)

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 (`thm:mobius-rigidity`),
clause (2): `det(T_{n,2} + qS_n^2) = 0` for **some** `n ≥ 2` and **some** `q > 0`.

`MobiusRigidity` closes clause (3), which quantifies over every `q`, by reading the leading
coefficient of the paper's expansion `det(T_{n,2}+qS_n^2) = Σ_{r=0}^{n-2} a_{n,r}q^r`.
Clause (2) is weaker in its hypothesis and so needs more: one root of a nonzero polynomial
carries no information, and what turns a single root at `q > 0` into the vanishing of the
whole polynomial is that the coefficients are **individually nonnegative**.  Then every term
of `Σ a_{n,r}q^r = 0` is nonnegative and each must vanish separately.

* `coeff_eq_zero_of_det_mixedStaircase_eq_zero` is that argument, with the nonnegativity as a
  hypothesis: it is the reduction, and it names exactly what is missing.
* `coeff_mixedStaircasePoly_three_nonneg` and `eq_zero_of_det_mixedStaircase_three` discharge
  the hypothesis at `n = 3`, where the polynomial is linear and **both** coefficients are
  rectangle tests of the Toeplitz matrix: the constant term is `Δ_{3,2} = R_{3,2}` and the
  linear term is the Hankel `d_3^2 - d_2d_4 = R_{2,3}`.  For a totally nonnegative symbol
  both are nonnegative, so clause (2) at `n = 3` forces `Δ_{3,2} = 0` and `d_3^2 = d_2d_4`.

* `coeff_mixedStaircasePoly_four_nonneg` and `eq_zero_of_det_mixedStaircase_four` do the same
  at `n = 4`, where the polynomial is quadratic and the one interior coefficient is already
  written out by `MobiusRigidity.det_mixedStaircase_four` as the sum of two `3×3`
  determinants.  Both are honest minors of the semi-infinite Toeplitz matrix, on rows
  `{2,4,5}` against columns `{0,1,2}` and rows `{3,4,5}` against columns `{0,1,3}` -- these
  are the displayed forms with rows and columns reversed together, which leaves a determinant
  unchanged and turns them into increasing selections.

* `coeff_mixedStaircasePoly_nonneg` discharges it at **every** rank, which subsumes both hand
  computations.  The mechanism is the generalized Laplace expansion: `Shields.det_add_smul_eq_sum`
  writes the determinant as a sum over row subsets `s`, the rows off `s` taken from `S_n^2`;
  a row `i < 2` of `S_n^2` vanishes, and on the rest that row is the unit vector `e_{i-2}`, so
  `Shields.det_of_unitRows` deletes them all at once with sign
  `(-1)^{Σ(i + (i-2))} = +1` and leaves a minor of `T_{n,2}` on the rows of `s`.  Every such
  minor is a minor of the Toeplitz matrix of a Pólya frequency sequence, hence nonnegative --
  `det_submatrix_momentToeplitz_nonneg`.

Together with `det_mixedStaircase_two`, which makes the polynomial constant at `n = 2`, the
clause holds at every rank.  The `n = 3` and `n = 4` proofs are kept: they identify the
coefficients explicitly, which the general argument does not, and `det_minor_245_nonneg'` and
`det_minor_345_nonneg'` re-derive the two `n = 4` minors from the general bridge as a check on
the orientation of its reflection.  `scripts/check_mixed_staircase_coeffs.py` tests the same
conclusion numerically over eight Schoenberg--Edrei symbols at ranks `2 ≤ n ≤ 7`.

`(2) ⟹ (1)` still does not follow: it gives the Hankel `d_n^2 - d_{n-1}d_{n+1} = 0` at the
witnessing `n`, and forcing that back to `n = 2` is the Schoenberg--Edrei classification,
which this development does not carry.

Sorry-free.
-/

namespace EdreiRecon

section Reduction

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The reduction of clause (2).**  If every coefficient of the paper's `q`-expansion is
nonnegative, then a single root at `q > 0` kills all of them: each term of
`Σ_r a_{n,r}q^r = 0` is nonnegative, so each vanishes.

The nonnegativity hypothesis is the whole content that clause (2) needs beyond clause (3),
and it is discharged below at `n = 3`. -/
theorem coeff_eq_zero_of_det_mixedStaircase_eq_zero {d : ℤ → R} {n : ℕ}
    (hcoeff : ∀ r, 0 ≤ (mixedStaircasePoly d n).coeff r) {q : R} (hq : 0 < q)
    (hzero : (mixedStaircase d q n).det = 0) (r : ℕ) :
    (mixedStaircasePoly d n).coeff r = 0 := by
  classical
  set P := mixedStaircasePoly d n with hP
  have hdeg : P.natDegree < n + 1 :=
    lt_of_le_of_lt (hP ▸ natDegree_mixedStaircasePoly_le d n) (by omega)
  have heval : ∑ i ∈ Finset.range (n + 1), P.coeff i * q ^ i = 0 := by
    rw [← Polynomial.eval_eq_sum_range' hdeg, hP, mixedStaircasePoly_eval, hzero]
  have hterm : ∀ i ∈ Finset.range (n + 1), P.coeff i * q ^ i = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp heval
    exact fun i _ => mul_nonneg (hcoeff i) (pow_nonneg hq.le i)
  by_cases hr : r < n + 1
  · have := hterm r (Finset.mem_range.mpr hr)
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff'.mp h).1 (ne_of_gt hq)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Reduction

/-! ## Clause (2) at `n = 3` -/

section Three

variable {d : ℤ → ℝ}

/-- At `n = 3` the two extreme coefficients are the only ones, and both are rectangle tests:
`a_{3,0} = R_{3,2}` and `a_{3,1} = R_{2,3} = d_3^2 - d_2d_4`. -/
theorem coeff_mixedStaircasePoly_three_one (d : ℤ → ℝ) :
    (mixedStaircasePoly d 3).coeff 1 = toeplitzMinor d 2 (3 : ℤ) := by
  have h := coeff_mixedStaircasePoly_top d 1
  norm_num at h
  rw [h, toeplitzMinor_two]
  norm_num
  ring

/-- Both coefficients of the `n = 3` mixed staircase polynomial are nonnegative for a totally
nonnegative symbol, because both are rectangle tests `R_{r,k}` of `eq:app-Rrk`. -/
theorem coeff_mixedStaircasePoly_three_nonneg (h : IsTN (toeplitzMat d)) (r : ℕ) :
    0 ≤ (mixedStaircasePoly d 3).coeff r := by
  match r with
  | 0 => rw [coeff_zero_mixedStaircasePoly]; exact toeplitzMinor_nonneg_of_isTN h 3 2
  | 1 => rw [coeff_mixedStaircasePoly_three_one]; exact toeplitzMinor_nonneg_of_isTN h 2 3
  | (k + 2) =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mixedStaircasePoly_le d 3) (by omega))]

/-- **`thm:mobius-rigidity`(2) at `n = 3`.**  For a totally nonnegative symbol, a single zero
of the mixed second staircase at some `q > 0` forces both `Δ_{3,2} = 0` and the Hankel
`d_3^2 - d_2d_4 = 0`.

This is what clause (2) asks for at that rank: it quantifies over *some* `q > 0`, and the
coefficient nonnegativity is what makes one root as strong as all of them. -/
theorem eq_zero_of_det_mixedStaircase_three (h : IsTN (toeplitzMat d)) {q : ℝ} (hq : 0 < q)
    (hzero : (mixedStaircase d q 3).det = 0) :
    toeplitzMinor d 3 (2 : ℤ) = 0 ∧ toeplitzMinor d 2 (3 : ℤ) = 0 := by
  have hz := coeff_eq_zero_of_det_mixedStaircase_eq_zero
    (coeff_mixedStaircasePoly_three_nonneg h) hq hzero
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_mixedStaircasePoly d 3]; exact hz 0
  · rw [← coeff_mixedStaircasePoly_three_one d]; exact hz 1

/-- The Hankel form of the same conclusion, which is `thm:mobius-rigidity`(1) shifted to
`n = 3`. -/
theorem hankel_eq_zero_of_det_mixedStaircase_three (h : IsTN (toeplitzMat d)) {q : ℝ}
    (hq : 0 < q) (hzero : (mixedStaircase d q 3).det = 0) :
    d 3 * d 3 - d 2 * d 4 = 0 := by
  have h2 := (eq_zero_of_det_mixedStaircase_three h hq hzero).2
  rw [toeplitzMinor_two] at h2
  norm_num at h2
  linarith [h2]

end Three

/-! ## Clause (2) at `n = 4`

At `n = 4` the polynomial is quadratic and the interior coefficient `a_{4,1}` is the one the
Laplace expansion produces: `MobiusRigidity.det_mixedStaircase_four` writes it as the sum of
the two `3×3` determinants obtained by deleting one `S_4^2` column of `T_{4,2}` and the row it
meets.  Both are honest minors of the semi-infinite Toeplitz matrix, on row sets `{2,4,5}` and
`{3,4,5}` against column sets `{0,1,2}` and `{0,1,3}` -- reversing rows and columns together
leaves a determinant unchanged, which is what turns the displayed forms into increasing
selections.  So total nonnegativity gives them, and the clause closes at `n = 4` as well. -/

section Four

variable {d : ℤ → ℝ}

/-- The first interior term of `a_{4,1}` is the minor on rows `{2,4,5}`, columns `{0,1,2}`.
Reversing rows and columns together leaves a determinant unchanged, which is what turns the
displayed form into an increasing selection. -/
theorem det_minor_245 (d : ℤ → ℝ) :
    ((toeplitzMat d).submatrix ![2, 4, 5] ![0, 1, 2]).det
      = Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2] := by
  have hsub : (toeplitzMat d).submatrix ![2, 4, 5] ![0, 1, 2]
      = !![d 2, d 1, d 0; d 4, d 3, d 2; d 5, d 4, d 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [toeplitzMat_apply]
  rw [hsub]
  simp [Matrix.det_fin_three]
  ring

/-- The second interior term of `a_{4,1}` is the minor on rows `{3,4,5}`, columns `{0,1,3}`. -/
theorem det_minor_345 (d : ℤ → ℝ) :
    ((toeplitzMat d).submatrix ![3, 4, 5] ![0, 1, 3]).det
      = Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3] := by
  have hsub : (toeplitzMat d).submatrix ![3, 4, 5] ![0, 1, 3]
      = !![d 3, d 2, d 0; d 4, d 3, d 1; d 5, d 4, d 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [toeplitzMat_apply]
  rw [hsub]
  simp [Matrix.det_fin_three]
  ring

theorem det_minor_245_nonneg (h : IsTN (toeplitzMat d)) :
    0 ≤ Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2] := by
  rw [← det_minor_245 d]
  exact h 3 ![2, 4, 5] ![0, 1, 2] (by decide) (by decide)

theorem det_minor_345_nonneg (h : IsTN (toeplitzMat d)) :
    0 ≤ Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3] := by
  rw [← det_minor_345 d]
  exact h 3 ![3, 4, 5] ![0, 1, 3] (by decide) (by decide)

/-- A `3×3` determinant over `ℝ[q]` with constant entries is the constant of the determinant. -/
theorem det_C_fin_three (a b c e f g x y z : ℝ) :
    (!![Polynomial.C a, Polynomial.C b, Polynomial.C c;
        Polynomial.C e, Polynomial.C f, Polynomial.C g;
        Polynomial.C x, Polynomial.C y, Polynomial.C z] :
      Matrix (Fin 3) (Fin 3) (Polynomial ℝ)).det
      = Polynomial.C (Matrix.det !![a, b, c; e, f, g; x, y, z]) := by
  simp [Matrix.det_fin_three, map_sub, map_add, map_mul]

/-- The interior coefficient of the `n = 4` expansion, read off `det_mixedStaircase_four` in
the polynomial ring. -/
theorem coeff_mixedStaircasePoly_four_one (d : ℤ → ℝ) :
    (mixedStaircasePoly d 4).coeff 1
      = Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2]
        + Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3] := by
  have h := det_mixedStaircase_four (fun m => (Polynomial.C (d m) : Polynomial ℝ)) Polynomial.X
  rw [show (mixedStaircase (fun m => (Polynomial.C (d m) : Polynomial ℝ)) Polynomial.X 4).det
      = mixedStaircasePoly d 4 from rfl] at h
  have hmap : momentToeplitz (fun m => (Polynomial.C (d m) : Polynomial ℝ)) 4 2
      = (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix (momentToeplitz d 4 2) := by
    ext i j
    simp [momentToeplitz]
  have hA : (momentToeplitz (fun m => (Polynomial.C (d m) : Polynomial ℝ)) 4 2).det
      = Polynomial.C ((momentToeplitz d 4 2).det) := by
    rw [hmap, ← RingHom.map_det]
  rw [h, hA, det_C_fin_three, det_C_fin_three,
    show (Polynomial.C (d 4) * Polynomial.C (d 4) - Polynomial.C (d 3) * Polynomial.C (d 5)
        : Polynomial ℝ) = Polynomial.C (d 4 * d 4 - d 3 * d 5) by rw [map_sub, map_mul, map_mul]]
  simp only [map_sub, map_mul, Polynomial.coeff_add, Polynomial.coeff_C_succ,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, zero_add, add_eq_left]
  rw [mul_comm (Polynomial.X ^ 2), Polynomial.coeff_mul_X_pow']
  norm_num

/-- Every coefficient of the `n = 4` mixed staircase polynomial is nonnegative for a totally
nonnegative symbol.  The two extreme coefficients are rectangle tests; the interior one is a
sum of two `3×3` minors. -/
theorem coeff_mixedStaircasePoly_four_nonneg (h : IsTN (toeplitzMat d)) (r : ℕ) :
    0 ≤ (mixedStaircasePoly d 4).coeff r := by
  match r with
  | 0 => rw [coeff_zero_mixedStaircasePoly]; exact toeplitzMinor_nonneg_of_isTN h 4 2
  | 1 =>
      rw [coeff_mixedStaircasePoly_four_one]
      exact add_nonneg (det_minor_245_nonneg h) (det_minor_345_nonneg h)
  | 2 =>
      have hc := coeff_mixedStaircasePoly_top d 2
      norm_num at hc
      have h2 := toeplitzMinor_nonneg_of_isTN h 2 4
      rw [toeplitzMinor_two] at h2
      norm_num at h2
      rw [hc]
      linarith
  | (k + 3) =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mixedStaircasePoly_le d 4) (by omega))]

/-- **`thm:mobius-rigidity`(2) at `n = 4`.**  A single zero of the mixed second staircase at
some `q > 0` forces every coefficient of the expansion to vanish -- in particular
`Δ_{4,2} = 0` and the Hankel `d_4^2 - d_3d_5 = 0`. -/
theorem eq_zero_of_det_mixedStaircase_four (h : IsTN (toeplitzMat d)) {q : ℝ} (hq : 0 < q)
    (hzero : (mixedStaircase d q 4).det = 0) :
    toeplitzMinor d 4 (2 : ℤ) = 0 ∧ d 4 * d 4 - d 3 * d 5 = 0 := by
  have hz := coeff_eq_zero_of_det_mixedStaircase_eq_zero
    (coeff_mixedStaircasePoly_four_nonneg h) hq hzero
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_mixedStaircasePoly d 4]; exact hz 0
  · have hc := coeff_mixedStaircasePoly_top d 2
    norm_num at hc
    rw [← hc]; exact hz 2

end Four

/-! ## Minors of the shifted Toeplitz block

`toeplitzMinor_nonneg_of_isTN` gives the **full** determinant of `T_{n,k}`.  The Laplace
expansion produces arbitrary minors of it, and those are nonnegative too: reversing rows and
columns together leaves a determinant unchanged and turns `d(k + j - i)` into `d(a - b)`, so
every minor of `T_{n,k}` is a minor of the semi-infinite `T` on increasing selections.  This is
the general form of the hand computation `det_minor_245` did at one instance.
-/

section ShiftedBlock

variable {d : ℤ → ℝ}

/-- **Every minor of `T_{n,k}` is a minor of the semi-infinite Toeplitz matrix.**  The row
selection is reversed and reflected through `k + n - 1`, the column selection through `n - 1`;
both stay increasing because reversal is antitone and `f`, `g` are increasing. -/
theorem det_submatrix_momentToeplitz_eq {n k p : ℕ} (f g : Fin p → Fin n) :
    ((momentToeplitz d n k).submatrix f g).det
      = ((toeplitzMat d).submatrix (fun a : Fin p => k + (n - 1) - (f (Fin.rev a) : ℕ))
          (fun b : Fin p => (n - 1) - (g (Fin.rev b) : ℕ))).det := by
  classical
  have hrev : ((momentToeplitz d n k).submatrix f g).det
      = ((momentToeplitz d n k).submatrix (fun a : Fin p => f (Fin.rev a))
          (fun b : Fin p => g (Fin.rev b))).det := by
    have hself := Matrix.det_submatrix_equiv_self (Fin.revPerm (n := p))
      ((momentToeplitz d n k).submatrix f g)
    rw [Matrix.submatrix_submatrix] at hself
    exact hself.symm
  rw [hrev]
  congr 1
  ext a b
  have hfa : (f (Fin.rev a) : ℕ) < n := (f (Fin.rev a)).isLt
  have hgb : (g (Fin.rev b) : ℕ) < n := (g (Fin.rev b)).isLt
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, momentToeplitz_apply, toeplitzMat_apply]
  congr 1
  omega

theorem strictMono_revReflect {n p : ℕ} {f : Fin p → Fin n} (hf : StrictMono f) (c : ℕ)
    (hc : ∀ a : Fin p, (f a : ℕ) ≤ c) :
    StrictMono fun a : Fin p => c - (f (Fin.rev a) : ℕ) := by
  intro a b hab
  have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
  have hlt := hf hrev
  rw [Fin.lt_def] at hlt
  have h1 := hc (Fin.rev a)
  have h2 := hc (Fin.rev b)
  simp only []
  omega

/-- **Every minor of `T_{n,k}` is nonnegative for a totally nonnegative symbol.** -/
theorem det_submatrix_momentToeplitz_nonneg (h : IsTN (toeplitzMat d)) {n k p : ℕ}
    (f g : Fin p → Fin n) (hf : StrictMono f) (hg : StrictMono g) :
    0 ≤ ((momentToeplitz d n k).submatrix f g).det := by
  rw [det_submatrix_momentToeplitz_eq f g]
  refine h p _ _ (strictMono_revReflect hf (k + (n - 1)) fun a => ?_)
    (strictMono_revReflect hg (n - 1) fun b => ?_)
  · have := (f a).isLt; omega
  · have := (g b).isLt; omega

/-! ### Cross-check against the `n = 4` instances

`det_minor_245` and `det_minor_345` identified the two interior terms by hand, as submatrices
of the semi-infinite `T`.  The general lemma reaches them as submatrices of `T_{4,2}` instead,
on rows `{0,1,3}` × columns `{1,2,3}` and rows `{0,1,2}` × columns `{0,2,3}`.  Agreeing with
the hand computation is an independent check that the reflection in
`det_submatrix_momentToeplitz_eq` has the right orientation -- an off-by-one in either
reflection would break both. -/

theorem det_minor_245_nonneg' (h : IsTN (toeplitzMat d)) :
    0 ≤ Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2] := by
  have hsub : ((momentToeplitz d 4 2).submatrix ![0, 1, 3] ![1, 2, 3]).det
      = Matrix.det !![d 3, d 4, d 5; d 2, d 3, d 4; d 0, d 1, d 2] := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [momentToeplitz]
  rw [← hsub]
  exact det_submatrix_momentToeplitz_nonneg h _ _ (by decide) (by decide)

theorem det_minor_345_nonneg' (h : IsTN (toeplitzMat d)) :
    0 ≤ Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3] := by
  have hsub : ((momentToeplitz d 4 2).submatrix ![0, 1, 2] ![0, 2, 3]).det
      = Matrix.det !![d 2, d 4, d 5; d 1, d 3, d 4; d 0, d 2, d 3] := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [momentToeplitz]
  rw [← hsub]
  exact det_submatrix_momentToeplitz_nonneg h _ _ (by decide) (by decide)

end ShiftedBlock

/-! ## Every coefficient, at every rank

The `n = 3` and `n = 4` coefficients above were read off hand expansions.  The general
statement needs no expansion by hand.

`Shields.det_add_smul_eq_sum` writes `det(T_{n,2} + qS_n^2)` as a sum over subsets `s` of the
rows, the rows off `s` taken from `S_n^2` and contributing `q ^ |sᶜ|`.  A row `i < 2` of
`S_n^2` vanishes, so a subset whose complement reaches below `2` contributes nothing; on the
rest, row `i` off `s` is the unit vector `e_{i-2}`.  `Shields.det_of_unitRows` deletes all of
them in one step, with sign `(-1)^{Σ (i + (i-2))} = +1`, and leaves a minor of `T_{n,2}` on
the rows of `s` -- which is what `det_submatrix_momentToeplitz_nonneg` bounds below by zero.

`check_mixed_staircase_coeffs.py` tests the same conclusion numerically over eight
Schoenberg--Edrei symbols at ranks `2 ≤ n ≤ 7`.
-/

section AllCoeffs

variable {d : ℤ → ℝ}

/-- The subset expansion of `det(T_{n,2} + qS_n^2)` over `ℝ[q]`: every term is a monomial,
because every entry of both blocks is a constant. -/
theorem mixedStaircasePoly_eq_sum (d : ℤ → ℝ) (n : ℕ) :
    mixedStaircasePoly d n
      = ∑ s : Finset (Fin n),
          Polynomial.monomial sᶜ.card
            (Matrix.of (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
              (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ))).det := by
  classical
  rw [mixedStaircasePoly, mixedStaircase,
    Shields.det_add_smul_eq_sum (momentToeplitz (fun m => (Polynomial.C (d m) : Polynomial ℝ)) n 2)
      (shiftPow n 2 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) Polynomial.X]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmat : Matrix.of (s.piecewise
      (momentToeplitz (fun m => (Polynomial.C (d m) : Polynomial ℝ)) n 2 :
        Fin n → Fin n → Polynomial ℝ)
      (shiftPow n 2 : Matrix (Fin n) (Fin n) (Polynomial ℝ)))
      = (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix
          (Matrix.of (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
            (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ))) := by
    ext i j
    by_cases hi : i ∈ s <;>
      simp [Finset.piecewise, hi, momentToeplitz, shiftPow,
        apply_ite (Polynomial.C : ℝ → Polynomial ℝ)]
  rw [hmat, ← RingHom.map_det, ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]

/-- Each term of the subset expansion is nonnegative for a totally nonnegative symbol. -/
theorem det_piecewise_momentToeplitz_nonneg (h : IsTN (toeplitzMat d)) (n : ℕ)
    (s : Finset (Fin n)) :
    0 ≤ (Matrix.of (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
          (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ))).det := by
  classical
  by_cases hlow : ∃ i ∈ sᶜ, (i : ℕ) < 2
  · -- a row of `S_n^2` below the shift is zero, and the term drops out
    obtain ⟨i, hi, hi2⟩ := hlow
    have hzero : (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ) i = 0 := by
      funext j
      simp only [shiftPow, Matrix.of_apply, Pi.zero_apply]
      rw [ite_eq_right]
      omega
    rw [Shields.det_piecewise_eq_zero_of_row_zero (Finset.mem_compl.mp hi) hzero]
  · have hge : ∀ i ∈ sᶜ, 2 ≤ (i : ℕ) := by
      intro i hi
      by_contra hcon
      exact hlow ⟨i, hi, by omega⟩
    have hn : n = s.card + sᶜ.card := by
      rw [Finset.card_add_card_compl]; simp
    -- enumerate the deleted rows in increasing order
    obtain ⟨ι, hιmono, hιmem, hιrange⟩ :
        ∃ ι : Fin sᶜ.card → Fin n, StrictMono ι ∧ (∀ a, ι a ∈ sᶜ) ∧ ∀ i ∈ sᶜ, ∃ a, ι a = i :=
      ⟨sᶜ.orderEmbOfFin rfl, (sᶜ.orderEmbOfFin rfl).strictMono,
        fun a => Finset.orderEmbOfFin_mem sᶜ rfl a, fun i hi => by
          have hmem : i ∈ Set.range (sᶜ.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin sᶜ rfl]; exact_mod_cast hi
          exact hmem⟩
    have hι2 : ∀ a, 2 ≤ (ι a : ℕ) := fun a => hge _ (hιmem a)
    obtain ⟨κ, hκval⟩ : ∃ κ : Fin sᶜ.card → Fin n, ∀ a, (κ a : ℕ) = (ι a : ℕ) - 2 :=
      ⟨fun a => ⟨(ι a : ℕ) - 2, by have := (ι a).isLt; omega⟩, fun _ => rfl⟩
    have hκmono : StrictMono κ := by
      intro a b hab
      have hlt := hιmono hab
      rw [Fin.lt_def] at hlt ⊢
      have h1 := hι2 a
      rw [hκval, hκval]
      omega
    have hrow : ∀ a c, Matrix.of (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
        (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ)) (ι a) c = if c = κ a then 1 else 0 := by
      intro a c
      have hnot : ι a ∉ s := Finset.mem_compl.mp (hιmem a)
      have hpw : (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
          (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ)) (ι a)
          = (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ) (ι a) :=
        Finset.piecewise_eq_of_notMem _ _ _ hnot
      have hiff : ((ι a : ℕ) = (c : ℕ) + 2) ↔ (c = κ a) := by
        have h2 := hι2 a
        constructor
        · intro hh; exact Fin.ext (by rw [hκval]; omega)
        · intro hh; rw [hh, hκval]; omega
      change (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
        (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ)) (ι a) c = _
      rw [hpw]
      simp only [shiftPow, Matrix.of_apply]
      exact if_congr hiff rfl rfl
    obtain ⟨f, g, hf, hg, havoid, hdet⟩ :=
      Shields.det_of_unitRows_of_card hn _ ι κ hιmono hκmono hrow
    have hsign : ((-1 : ℝ)) ^ (∑ a, ((ι a : ℕ) + (κ a : ℕ))) = 1 := by
      have hsum : ∑ a, ((ι a : ℕ) + (κ a : ℕ)) = 2 * ∑ a, ((ι a : ℕ) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have := hι2 a
        rw [hκval]
        omega
      rw [hsum, pow_mul]
      norm_num
    -- the surviving rows avoid the deleted ones, hence lie in `s`
    have hfs : ∀ a, f a ∈ s := by
      intro a
      by_contra hns
      obtain ⟨b, hb⟩ := hιrange (f a) (Finset.mem_compl.mpr hns)
      exact havoid a b hb.symm
    have hsub : (Matrix.of (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
          (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ))).submatrix f g
        = (momentToeplitz d n 2).submatrix f g := by
      ext a b
      simp only [Matrix.submatrix_apply]
      have hpw : (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
          (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ)) (f a)
          = (momentToeplitz d n 2 : Fin n → Fin n → ℝ) (f a) :=
        Finset.piecewise_eq_of_mem _ _ _ (hfs a)
      change (s.piecewise (momentToeplitz d n 2 : Fin n → Fin n → ℝ)
        (shiftPow n 2 : Matrix (Fin n) (Fin n) ℝ)) (f a) (g b) = _
      rw [hpw]
    rw [hdet, hsign, one_mul, hsub]
    exact det_submatrix_momentToeplitz_nonneg h f g hf hg

/-- **Every coefficient of `det(T_{n,2} + qS_n^2)` is nonnegative**, at every rank, for a
totally nonnegative symbol.  This is the hypothesis `coeff_eq_zero_of_det_mixedStaircase_eq_zero`
consumes. -/
theorem coeff_mixedStaircasePoly_nonneg (h : IsTN (toeplitzMat d)) (n r : ℕ) :
    0 ≤ (mixedStaircasePoly d n).coeff r := by
  classical
  rw [mixedStaircasePoly_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun s _ => ?_
  rw [Polynomial.coeff_monomial]
  split
  · exact det_piecewise_momentToeplitz_nonneg h n s
  · exact le_refl 0

/-- **`thm:mobius-rigidity`, clause (2), at every rank.**  A single positive root of the mixed
staircase determinant forces every coefficient of its `q`-expansion to vanish. -/
theorem coeff_eq_zero_of_det_mixedStaircase_eq_zero' (h : IsTN (toeplitzMat d)) {n : ℕ}
    {q : ℝ} (hq : 0 < q) (hzero : (mixedStaircase d q n).det = 0) (r : ℕ) :
    (mixedStaircasePoly d n).coeff r = 0 :=
  coeff_eq_zero_of_det_mixedStaircase_eq_zero (coeff_mixedStaircasePoly_nonneg h n) hq hzero r

/-- In particular the two extreme coefficients vanish: the Toeplitz minor `det T_{n,2}` and
the top coefficient of the expansion. -/
theorem toeplitzMinor_eq_zero_of_det_mixedStaircase_eq_zero (h : IsTN (toeplitzMat d)) {n : ℕ}
    {q : ℝ} (hq : 0 < q) (hzero : (mixedStaircase d q n).det = 0) :
    toeplitzMinor d n (2 : ℤ) = 0 := by
  have := coeff_eq_zero_of_det_mixedStaircase_eq_zero' h hq hzero 0
  rwa [coeff_zero_mixedStaircasePoly] at this

end AllCoeffs

end EdreiRecon
