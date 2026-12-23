/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.Hook
import EdreiClass.PFSymbol
import Shields.LinearAlgebra.Matrix.DesnanotJacobi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The Padé table of a totally positive sequence

Aissen--Schoenberg--Whitney's Theorem 1 is proved by building the Padé table of the generating
function, and the whole table rests on two determinants attached to the coefficient sequence `a`:

* `toeplitzA a m n`, the minor `A_m^{(n)} = det[a_{m+i-j}]_{i,j=1..n}` of the Toeplitz matrix on
  rows `{m, …, m+n-1}` and columns `{0, …, n-1}`;
* `padeD a m n k`, the minor on rows `{m+1, …, m+n}` and columns `{0, …, n} ∖ {k}`, which is the
  cofactor of `z^k` in the bordered determinant defining `Q^{(m,n)}`.

`Q^{(m,n)}(z) = (1/A_m^{(n)}) · det` of the matrix whose first row is `1, z, …, z^n` and whose row
`i` is `a_{m+i}, …, a_{m+i-n}`, and `S^{(m,n)}(z) = Q^{(m,n)}(-z)`.  Clearing the normalizer, the
object that survives the degenerate cases is `padeSHat a m n z = ∑ₖ padeD a m n k · z^k`, so that
`S^{(m,n)} = padeSHat a m n / toeplitzA a m n` wherever the normalizer is nonzero.

Both determinants are minors of the same Toeplitz matrix, so `IsPF` alone makes them nonnegative:
that is `IsPF.toeplitzA_nonneg` and `IsPF.padeD_nonneg`.

## Main results

* `padeSHat_recurrence` --- the identity behind the whole section, cleared of denominators:
  `A_{m+1}^{(n)} Ŝ^{(m,n+1)}(z) = A_m^{(n+1)} Ŝ^{(m+1,n)}(z) + z A_{m+1}^{(n+1)} Ŝ^{(m,n)}(z)`.
  It is one application of Desnanot--Jacobi to the bordered matrix, and it holds over every
  coefficient sequence, degenerate or not.
* `padeSHat_difference_div` --- Edrei's identity (6),
  `A_{m+1}^{(n+1)} Ŝ^{(m,n+1)}(z) = A_m^{(n+1)} Ŝ^{(m+1,n+1)}(z) + z A_{m+1}^{(n+2)} Ŝ^{(m,n)}(z)`,
  with the common factor `A_{m+1}^{(n)}` canceled and no hypothesis on the table.
* `HasPropertyP.exists_tendsto_padeSCoeff` --- assertion (ii): each coefficient of `S^{(m,n)}`
  decreases in `m` and converges.
* `HasPropertyP.padeSCoeff_recurrence` --- assertion (iv) at finite `m`: the divided form of the
  identity above, `S^{(m,n+1)} = S^{(m+1,n)} + z β_{m,n} S^{(m,n)}` with
  `β_{m,n} = A_{m+1}^{(n+1)} A_m^{(n)} / (A_{m+1}^{(n)} A_m^{(n+1)}) > 0`.
* `HasPropertyP.tendsto_padeBeta` --- assertion (iii): `β_{m,n}` converges in `m`.
* `HasPropertyP.padeSLimit_recurrence` --- assertion (iv) in the limit, and
  `HasPropertyP.padeSLimitPoly_eq_prod` --- its iterated form,
  `S^{(∞,n)}(z) = ∏_{j<n} (1 + β_j z)` with every `β_j ≥ 0`.
* `HasPropertyP.summable_padeBetaLimit` --- assertion (v): `∑ β_j` converges, with
  `∑ β_j ≤ a_1/a_0`.
* `IsPF.padeConv_nonneg` --- assertion (vi) at finite `m`: the coefficient of `z^k` in
  `f(z) Q^{(m,n)}(z)` is a Toeplitz minor for `k ≤ m`, hence nonnegative, and
  `IsPF.padeConvLimit_nonneg` --- assertion (vi): `f(z) ∏_{j<n} (1 - β_j z)` has nonnegative
  coefficients.
* `IsPF.padeConvInf_nonneg` --- assertion (vii): each coefficient of `∏_{j<n} (1 - β_j z)`
  converges as `n → ∞`, and `f(z) ∏_j (1 - β_j z)` again has nonnegative coefficients.
* `toeplitzA_eq_det_hookMatrix` --- `A_m^{(n)}` is the rectangular window `Δ_{n,m}` of
  `eq:hook-criterion` transposed, so property (P) is the criterion's strict half quantified over
  the whole quadrant (`hasPropertyP_iff`).
* `not_hasPropertyP_of_rational` --- a symbol with `γ = 0` and both parameter counts finite fails
  property (P), with no hypothesis beyond the product identity.  `not_hasPropertyP_geometric` is
  the sharp instance: `1/(1-yz)` is a Pólya-frequency sequence with no vanishing coefficient that
  fails property (P) at `A_1^{(2)}`.
* `hasPropertyP_expCoeff` --- property (P) is satisfiable, at `e^{γz}` with `γ > 0`.
* `hasPropertyP_iff_not_rational` --- property (P) is nonrationality, granting `eq:hook-criterion`
  for the symbol.  The criterion's positivity half is not proved directly, so it is a hypothesis in
  the type; what is proved outright is its contrapositive, in the three results below.
* `padeBorder_dodgson` --- Desnanot--Jacobi on the block of rows `{m+1, …, m+p+1, k+1}` and columns
  `{0, …, p+1}`, whose off-diagonal corners are the block `padeSW` at consecutive base points.
* `IsPF.padeSW_eq_zero` --- the propagation step: at a vanishing `A_{m+1}^{(p+1)}` whose two
  neighbors are positive, the condensation identity has a nonnegative left side and a
  nonpositive right side, so the bordered block vanishes for every row `k` above it.  Total
  positivity is what closes it; over a general ring the identity is one equation in two unknowns.
* `IsPF.exists_tail_recurrence` and `IsPF.hasPropertyP_or_exists_recurrence` --- the dichotomy,
  with no hypothesis beyond `IsPF` and `0 < a 0`: a Pólya-frequency sequence either has property
  (P) or its tail satisfies a linear recurrence with leading coefficient `1`.
  `IsPF.hasPropertyP_or_vanishing_quadrant` reads the same statement off the table, and
  `IsPF.hasPropertyP_of_no_recurrence` is the form the construction consumes.  `0 < a 0` is
  load-bearing rather than a normalization: `z e^z` is a Pólya-frequency sequence that fails
  property (P) at `A_0^{(1)}` and whose tail satisfies no linear recurrence at all.
* `toeplitzA_invCoeff` --- Edrei's Observation I as a determinant identity:
  `A_m^{(n)} = a_0^{m+n} B_n^{(m)}`, with `B` the Toeplitz determinants of the coefficients
  `b_k = (-1)^k (1/f)_k` of `1/f(-z)`.  The indices transpose, and the only hypothesis is
  `a_0 ≠ 0`.  `HasPropertyP.recip` is the transfer it gives, and
  `HasPropertyP.tsum_padeBetaLimit_recip_le` runs assertion (v) on the reciprocal, bounding the
  reciprocal symbol's own multipliers by the same `a_1/a_0`.
* `HasPropertyP.ofScalars_radius` --- the radius bridge: `A_m^{(1)} = a_m`, so `β_0` is the
  infimum of the coefficient ratios `a_{m+1}/a_m` (`HasPropertyP.padeBetaLimit_zero_eq_ciInf`),
  and the radius of convergence of `∑ a_k z^k` is its `ℝ≥0∞`-reciprocal.  Both halves of the
  pole/no-pole dichotomy are in that one statement: `HasPropertyP.radius_eq_top_iff` reads off
  that `β_0 = 0` is exactly entirety, `HasPropertyP.radius_eq_ofReal_inv` gives the finite radius
  `1/β_0` otherwise.  `HasPropertyP.not_summable_of_one_lt` proves the divergence half again
  without the ratio test, from the geometric lower bound `a_0 β_0^m ≤ a_m`.

## Implementation notes

The bordered matrix carries its row of powers **last**, not first.  Desnanot--Jacobi deletes first
and last rows and columns, and with the row of powers last the four corner minors come out as the
named objects with no permutation of rows: the two minors that keep the last row are the two
bordered determinants of the recurrence, and the two that drop it are `toeplitzA`.  The price is the
sign `(-1)^n` relating `padeSHat` to the determinant, which `padeSHat_eq_det` carries.

The entries are read through `tpEntry`, which sends a negative index to zero, so that the index
arithmetic happens in `ℤ` and the convention `a_μ = 0` for `μ < 0` is a definition rather than a
side condition.

The determinants and the identities between them are stated over an arbitrary commutative ring, so
that the same statement can be run at a sequence of polynomials.  That is what removes property (P)
from identity (6): the cleared identity is applied to `a` perturbed by an indeterminate, where the
common factor is a characteristic polynomial and cancels, and the result is evaluated back.  Only
the positivity statements are about `ℝ`.

Sorry-free.
-/

open Finset Matrix

namespace EdreiClass

variable {R : Type*} [CommRing R] {a : ℕ → ℝ}

/-! ### Entries -/

/-- The Toeplitz entry at an integer index: `a k` for `k ≥ 0`, and `0` for `k < 0`.  This is the
convention `a_μ = 0` for `μ < 0` under which the Padé determinants are written. -/
noncomputable def tpEntry (a : ℕ → R) (k : ℤ) : R := if 0 ≤ k then a k.toNat else 0

@[simp] theorem tpEntry_ofNat (a : ℕ → R) (k : ℕ) : tpEntry a (k : ℤ) = a k := by
  simp [tpEntry]

theorem tpEntry_of_neg (a : ℕ → R) {k : ℤ} (hk : k < 0) : tpEntry a k = 0 := by
  simp [tpEntry, not_le.2 hk]

/-- The entries of the finite lower-triangular Toeplitz window are `tpEntry` of the index
difference. -/
theorem toeplitzLower_apply_eq_tpEntry (a : ℕ → R) {N : ℕ} (i j : Fin N) :
    Shields.toeplitzLower a N i j = tpEntry a ((i : ℕ) - (j : ℕ) : ℤ) := by
  rw [Shields.toeplitzLower_apply, tpEntry]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    congr 1
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ### The two determinants -/

/-- `A_m^{(n)} = det[a_{m+i-j}]_{i,j=1..n}`, the minor of the Toeplitz matrix on rows
`{m, …, m+n-1}` and columns `{0, …, n-1}`.  `A_m^{(0)} = 1`. -/
noncomputable def toeplitzA (a : ℕ → R) (m n : ℕ) : R :=
  (Matrix.of fun i j : Fin n => tpEntry a ((m : ℤ) + (i : ℕ) - (j : ℕ))).det

@[simp] theorem toeplitzA_zero (a : ℕ → R) (m : ℕ) : toeplitzA a m 0 = 1 := by
  simp [toeplitzA]

theorem toeplitzA_one (a : ℕ → R) (m : ℕ) : toeplitzA a m 1 = a m := by
  simp [toeplitzA]

/-- `D_{m,n,k}`, the minor of the Toeplitz matrix on rows `{m+1, …, m+n}` and columns
`{0, …, n} ∖ {k}`.  It is the cofactor of `z^k` in the bordered determinant defining
`Q^{(m,n)}`. -/
noncomputable def padeD (a : ℕ → R) (m n : ℕ) (k : Fin (n + 1)) : R :=
  (Matrix.of fun i j : Fin n =>
    tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (k.succAbove j : ℕ))).det

@[simp] theorem padeD_zero (a : ℕ → R) (m : ℕ) (k : Fin 1) : padeD a m 0 k = 1 := by
  simp [padeD]

/-- The cofactor at `k = 0` drops the column `0`, leaving `A_m^{(n)}`: it is the constant term of
`Ŝ^{(m,n)}`, which is why `S^{(m,n)}(0) = 1`. -/
theorem padeD_first (a : ℕ → R) (m n : ℕ) : padeD a m n 0 = toeplitzA a m n := by
  unfold padeD toeplitzA
  congr 1
  ext i j
  have : ((0 : Fin (n + 1)).succAbove j : ℕ) = (j : ℕ) + 1 := by
    rw [Fin.succAbove_zero]
    simp
  rw [Matrix.of_apply, Matrix.of_apply, this]
  congr 1
  all_goals push_cast
  all_goals ring

/-- The cofactor at `k = n` drops the last column, leaving `A_{m+1}^{(n)}`: it is the leading
coefficient of `Ŝ^{(m,n)}`. -/
theorem padeD_last (a : ℕ → R) (m n : ℕ) : padeD a m n (Fin.last n) = toeplitzA a (m + 1) n := by
  unfold padeD toeplitzA
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, Fin.succAbove_last_apply, Fin.val_castSucc]
  congr 1

/-! ### Nonnegativity from total positivity

Both determinants are minors of the same Toeplitz matrix, selected by strictly monotone row and
column maps, so `IsPF` gives each of them directly. -/

theorem toeplitzA_eq_minor (a : ℕ → ℝ) (m n : ℕ) :
    toeplitzA a m n
      = ((Shields.toeplitzLower a (m + n + 1)).submatrix
          (fun i : Fin n => (⟨m + (i : ℕ), by have := i.isLt; omega⟩ : Fin (m + n + 1)))
          (fun j : Fin n => (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (m + n + 1)))).det := by
  unfold toeplitzA
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.submatrix_apply, toeplitzLower_apply_eq_tpEntry]
  congr 1

theorem padeD_eq_minor (a : ℕ → ℝ) (m n : ℕ) (k : Fin (n + 1)) :
    padeD a m n k
      = ((Shields.toeplitzLower a (m + n + 2)).submatrix
          (fun i : Fin n => (⟨m + 1 + (i : ℕ), by have := i.isLt; omega⟩ : Fin (m + n + 2)))
          (fun j : Fin n =>
            (⟨(k.succAbove j : ℕ), by have := (k.succAbove j).isLt; omega⟩ :
              Fin (m + n + 2)))).det := by
  unfold padeD
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.submatrix_apply, toeplitzLower_apply_eq_tpEntry]
  congr 1

/-- **`A_m^{(n)} ≥ 0` for every totally positive sequence.**  Strict positivity is property (P),
which is genuinely stronger; see `HasPropertyP`. -/
theorem IsPF.toeplitzA_nonneg (h : IsPF a) (m n : ℕ) : 0 ≤ toeplitzA a m n := by
  rw [toeplitzA_eq_minor]
  refine h n (m + n + 1) _ _ ?_ ?_ <;> rw [Shields.mem_increasingSelections] <;> intro i j hij
  · exact Fin.mk_lt_mk.2 (by have : (i : ℕ) < (j : ℕ) := hij; omega)
  · exact Fin.mk_lt_mk.2 hij

/-- **Every cofactor `D_{m,n,k}` is nonnegative for a totally positive sequence.**  Hence the
coefficients of `Ŝ^{(m,n)}` are nonnegative -- assertion (i) without its strictness. -/
theorem IsPF.padeD_nonneg (h : IsPF a) (m n : ℕ) (k : Fin (n + 1)) : 0 ≤ padeD a m n k := by
  rw [padeD_eq_minor]
  refine h n (m + n + 2) _ _ ?_ ?_ <;> rw [Shields.mem_increasingSelections] <;> intro i j hij
  · exact Fin.mk_lt_mk.2 (by have : (i : ℕ) < (j : ℕ) := hij; omega)
  · exact Fin.mk_lt_mk.2 (Fin.strictMono_succAbove k hij)


/-! ### The bordered determinant -/

/-- The bordered matrix of the Padé table: rows `0, …, n-1` are the Toeplitz rows
`m+1, …, m+n`, and the **last** row is `1, z, …, zⁿ`.  Its determinant is `A_m^{(n)} Q^{(m,n)}(z)`
up to the sign `(-1)ⁿ`. -/
noncomputable def padeMat (a : ℕ → R) (z : R) (m n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if (i : ℕ) = n then z ^ (j : ℕ) else tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))

/-- `Ŝ^{(m,n)}(z) = ∑ₖ D_{m,n,k} zᵏ`, the numerator of `S^{(m,n)}` before dividing by the
normalizer `A_m^{(n)}`.  Working with `Ŝ` rather than `S` keeps every statement meaningful at the
degenerate entries of the table, where the normalizer vanishes. -/
noncomputable def padeSHat (a : ℕ → R) (m n : ℕ) (z : R) : R :=
  ∑ k : Fin (n + 1), padeD a m n k * z ^ (k : ℕ)

@[simp] theorem padeSHat_zero_order (a : ℕ → R) (m : ℕ) (z : R) : padeSHat a m 0 z = 1 := by
  simp [padeSHat]

/-- `Ŝ^{(m,n)}(0) = A_m^{(n)}`, i.e. `S^{(m,n)}(0) = 1` wherever the normalizer is nonzero. -/
theorem padeSHat_at_zero (a : ℕ → R) (m n : ℕ) : padeSHat a m n 0 = toeplitzA a m n := by
  rw [padeSHat, ← padeD_first]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [zero_pow this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Cofactor expansion of the bordered determinant along its row of powers.  The sign `(-1)ⁿ` is
the price of putting that row last, which is what makes the Desnanot--Jacobi corners come out as
the named objects. -/
theorem det_padeMat_neg (a : ℕ → R) (z : R) (m n : ℕ) :
    (padeMat a (-z) m n).det = (-1) ^ n * padeSHat a m n z := by
  rw [Matrix.det_succ_row (padeMat a (-z) m n) (Fin.last n), padeSHat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : (padeMat a (-z) m n) (Fin.last n) j = (-z) ^ (j : ℕ) := by
    simp [padeMat]
  have hsub : ((padeMat a (-z) m n).submatrix (Fin.last n).succAbove j.succAbove).det
      = padeD a m n j := by
    unfold padeD
    congr 1
    ext i j'
    rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, padeMat, Matrix.of_apply,
      Matrix.of_apply, ite_eq_right (by simp [Fin.val_castSucc]; omega), Fin.val_castSucc]
  have hsq : ((-1 : R)) ^ (j : ℕ) * ((-1 : R)) ^ (j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hrow, hsub, Fin.val_last, pow_add, neg_pow]
  linear_combination ((-1 : R) ^ n * z ^ (j : ℕ) * padeD a m n j) * hsq

/-! ### The Desnanot--Jacobi recurrence

Edrei's identity (5).  Both sides are polynomials in the entries, so it holds for every
coefficient sequence -- total positivity is what will later make its terms nonnegative, but plays
no part in the identity itself. -/

/-- **`A_{m+1}^{(n)} Ŝ^{(m,n+1)}(z) = A_m^{(n+1)} Ŝ^{(m+1,n)}(z) + z A_{m+1}^{(n+1)}
Ŝ^{(m,n)}(z)`.**  One application of Desnanot--Jacobi to the bordered matrix of order `n+2`. -/
theorem padeSHat_recurrence (a : ℕ → R) (m n : ℕ) (z : R) :
    toeplitzA a (m + 1) n * padeSHat a m (n + 1) z
      = toeplitzA a m (n + 1) * padeSHat a (m + 1) n z
        + z * (toeplitzA a (m + 1) (n + 1) * padeSHat a m n z) := by
  have hDJ := Shields.desnanot_jacobi (padeMat a (-z) m (n + 1))
  -- the full determinant
  have ha : (padeMat a (-z) m (n + 1)).det = (-1) ^ (n + 1) * padeSHat a m (n + 1) z :=
    det_padeMat_neg a z m (n + 1)
  -- the interior minor: both borders gone
  have hb : ((padeMat a (-z) m (n + 1)).submatrix (fun i : Fin n => i.castSucc.succ)
      fun j : Fin n => j.castSucc.succ).det = toeplitzA a (m + 1) n := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by simp [Fin.val_succ, Fin.val_castSucc]; omega)]
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  -- the minor keeping the row of powers, first row and column deleted
  have hc : ((padeMat a (-z) m (n + 1)).submatrix Fin.succ Fin.succ).det
      = (-z) * ((-1) ^ n * padeSHat a m n z) := by
    have hEq : (padeMat a (-z) m (n + 1)).submatrix Fin.succ Fin.succ
        = (padeMat a (-z) m n).updateRow (Fin.last n)
          ((-z) • (padeMat a (-z) m n) (Fin.last n)) := by
      ext i j
      by_cases hi : i = Fin.last n
      · subst hi
        rw [Matrix.updateRow_self, Matrix.submatrix_apply, padeMat, Matrix.of_apply,
          ite_eq_left (by simp), Pi.smul_apply, padeMat, Matrix.of_apply, ite_eq_left (by simp),
          smul_eq_mul, Fin.val_succ]
        ring
      · have hi' : (i : ℕ) ≠ n := fun h => hi (Fin.ext (by simpa using h))
        rw [Matrix.updateRow_ne hi, Matrix.submatrix_apply, padeMat, Matrix.of_apply,
          padeMat, Matrix.of_apply, ite_eq_right (by simp [Fin.val_succ]; omega), ite_eq_right hi']
        congr 1
        simp only [Fin.val_succ]
        push_cast
        ring
    rw [hEq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, det_padeMat_neg]
  -- the minor dropping the row of powers, last row and column deleted
  have hd : ((padeMat a (-z) m (n + 1)).submatrix Fin.castSucc Fin.castSucc).det
      = toeplitzA a (m + 1) (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by simp [Fin.val_castSucc]; omega)]
    congr 1
  -- the minor keeping the row of powers, first row and last column deleted
  have he : ((padeMat a (-z) m (n + 1)).submatrix Fin.succ Fin.castSucc).det
      = (-1) ^ n * padeSHat a (m + 1) n z := by
    have hEq : (padeMat a (-z) m (n + 1)).submatrix Fin.succ Fin.castSucc
        = padeMat a (-z) (m + 1) n := by
      ext i j
      rw [Matrix.submatrix_apply, padeMat, padeMat, Matrix.of_apply, Matrix.of_apply,
        Fin.val_castSucc]
      by_cases hi : (i : ℕ) = n
      · rw [ite_eq_left (by simp [Fin.val_succ, hi]), ite_eq_left hi]
      · rw [ite_eq_right (by simp [Fin.val_succ]; omega), ite_eq_right hi]
        congr 1
        simp only [Fin.val_succ]
        push_cast
        ring
    rw [hEq, det_padeMat_neg]
  -- the minor dropping the row of powers, last row and first column deleted
  have hf : ((padeMat a (-z) m (n + 1)).submatrix Fin.castSucc Fin.succ).det
      = toeplitzA a m (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by simp [Fin.val_castSucc]; omega)]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring
  rw [ha, hb, hc, hd, he, hf] at hDJ
  have hsq : ((-1 : R)) ^ n * ((-1 : R)) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  linear_combination (-((-1 : R) ^ n)) * hDJ
    - (toeplitzA a (m + 1) n * padeSHat a m (n + 1) z
        - z * (toeplitzA a (m + 1) (n + 1) * padeSHat a m n z)
        - toeplitzA a m (n + 1) * padeSHat a (m + 1) n z) * hsq


/-! ### The coefficient form of the recurrence

`padeSHat` is a polynomial in `z`, and `ℝ` is infinite, so the identity above transports to a
polynomial identity and then to its coefficients.  The coefficient form is what the induction of
assertion (i) runs on. -/

/-- `Ŝ^{(m,n)}` as a polynomial. -/
noncomputable def padeSPoly (a : ℕ → ℝ) (m n : ℕ) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), Polynomial.C (padeD a m n k) * Polynomial.X ^ (k : ℕ)

/-- `D_{m,n,k}` extended by zero outside `0 ≤ k ≤ n`, so that the shift in the recurrence needs no
side condition. -/
noncomputable def padeDCoeff (a : ℕ → ℝ) (m n k : ℕ) : ℝ :=
  if h : k < n + 1 then padeD a m n ⟨k, h⟩ else 0

theorem padeDCoeff_of_le (a : ℕ → ℝ) (m n : ℕ) (k : Fin (n + 1)) :
    padeDCoeff a m n (k : ℕ) = padeD a m n k := by
  rw [padeDCoeff, dite_eq_left k.isLt]

theorem padeDCoeff_of_gt (a : ℕ → ℝ) (m n k : ℕ) (hk : n < k) : padeDCoeff a m n k = 0 := by
  rw [padeDCoeff, dite_eq_right (by omega)]

@[simp] theorem padeDCoeff_zero (a : ℕ → ℝ) (m n : ℕ) :
    padeDCoeff a m n 0 = toeplitzA a m n := by
  rw [padeDCoeff, dite_eq_left (Nat.succ_pos n), ← padeD_first]
  rfl

theorem padeSPoly_eval (a : ℕ → ℝ) (m n : ℕ) (z : ℝ) :
    (padeSPoly a m n).eval z = padeSHat a m n z := by
  simp [padeSPoly, padeSHat, Polynomial.eval_finsetSum]

theorem padeSPoly_coeff (a : ℕ → ℝ) (m n k : ℕ) :
    (padeSPoly a m n).coeff k = padeDCoeff a m n k := by
  rw [padeSPoly, Polynomial.finsetSum_coeff, padeDCoeff]
  by_cases hk : k < n + 1
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin (n + 1))]
    · simp
    · intro b _ hb
      have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk, Finset.sum_eq_zero]
    intro b _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

theorem padeSPoly_recurrence (a : ℕ → ℝ) (m n : ℕ) :
    Polynomial.C (toeplitzA a (m + 1) n) * padeSPoly a m (n + 1)
      = Polynomial.C (toeplitzA a m (n + 1)) * padeSPoly a (m + 1) n
        + Polynomial.X * (Polynomial.C (toeplitzA a (m + 1) (n + 1)) * padeSPoly a m n) := by
  refine Polynomial.funext fun z => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    padeSPoly_eval]
  exact padeSHat_recurrence a m n z

/-- The recurrence read off coefficient `k+1`.  At `k = 0` it reads
`A_{m+1}^{(n)} A_m^{(n+1)} = A_m^{(n+1)} A_{m+1}^{(n)}`, which is the statement that the two
routes to the constant term of `Ŝ` agree. -/
theorem padeDCoeff_recurrence (a : ℕ → ℝ) (m n k : ℕ) :
    toeplitzA a (m + 1) n * padeDCoeff a m (n + 1) (k + 1)
      = toeplitzA a m (n + 1) * padeDCoeff a (m + 1) n (k + 1)
        + toeplitzA a (m + 1) (n + 1) * padeDCoeff a m n k := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff (k + 1)) (padeSPoly_recurrence a m n)
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, padeSPoly_coeff] using h

/-! ### Property (P) and assertion (i)

Edrei's property (P) asks for **strict** positivity of every `A_m^{(n)}`, which `IsPF` does not
supply: `IsPF` is the statement that every minor is `≥ 0`.  The gap is real and is witnessed
below by `not_hasPropertyP_rootProdCoeff`. -/

/-- **Property (P)**: every minor `A_m^{(n)}` of the Padé table is strictly positive.  Strictly
stronger than `IsPF`, which gives only `0 ≤ A_m^{(n)}` (`IsPF.toeplitzA_nonneg`). -/
def HasPropertyP (a : ℕ → ℝ) : Prop := ∀ m n : ℕ, 0 < toeplitzA a m n

/-- **Assertion (i): under property (P) every coefficient of `Ŝ^{(m,n)}` is strictly positive.**
Total positivity is not needed: the recurrence propagates strict positivity from the previous
order on its own. -/
theorem HasPropertyP.padeDCoeff_pos (h : HasPropertyP a) :
    ∀ (n m k : ℕ), k ≤ n → 0 < padeDCoeff a m n k := by
  intro n
  induction n with
  | zero =>
    intro m k hk
    interval_cases k
    simp
  | succ n ih =>
    intro m k hk
    have hnn : ∀ p q : ℕ, 0 ≤ padeDCoeff a p n q := by
      intro p q
      by_cases hq : q ≤ n
      · exact (ih p q hq).le
      · rw [padeDCoeff_of_gt a p n q (by omega)]
    match k with
    | 0 => simpa using h m (n + 1)
    | (j + 1) =>
      have hrec := padeDCoeff_recurrence a m n j
      have hA1 : 0 < toeplitzA a (m + 1) n := h (m + 1) n
      have hA2 : 0 < toeplitzA a m (n + 1) := h m (n + 1)
      have hA3 : 0 < toeplitzA a (m + 1) (n + 1) := h (m + 1) (n + 1)
      have hZ : 0 < padeDCoeff a m n j := ih m j (by omega)
      nlinarith [hrec, mul_nonneg hA2.le (hnn (m + 1) (j + 1)), mul_pos hA3 hZ, hA1]

/-- Assertion (i) in the indexed form: every cofactor of the bordered determinant is strictly
positive under property (P). -/
theorem HasPropertyP.padeD_pos (h : HasPropertyP a) (m n : ℕ) (k : Fin (n + 1)) :
    0 < padeD a m n k := by
  rw [← padeDCoeff_of_le]
  exact h.padeDCoeff_pos n m (k : ℕ) (by omega)

/-- Under property (P), `Ŝ^{(m,n)}` is strictly positive on `[0, ∞)`; in particular
`S^{(m,n)}` has no zero there and `S^{(m,n)}(0) = 1`. -/
theorem HasPropertyP.padeSHat_pos (h : HasPropertyP a) (m n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 < padeSHat a m n z := by
  rw [padeSHat]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (h.padeD_pos m n k).le (by positivity)) ?_
  exact ⟨0, Finset.mem_univ _, by simpa using h.padeD_pos m n 0⟩


/-! ### The companion recurrence

Edrei's identity (5a) shifts the base row of the table instead of its order.  It comes from the
same bordered determinant with the row of powers **first**, which is the arrangement whose
Desnanot--Jacobi corners are `A_{m+1}^{(n)}`, `A_{m+1}^{(n+1)}`, `A_{m+2}^{(n+1)}` -- and it carries
no sign at all. -/

/-- The bordered matrix with the row of powers first.  Its Toeplitz rows are `m+1, …, m+n`, the
same rows as `padeMat a z m n`, so it has the same cofactors `padeD a m n k`. -/
noncomputable def padeMatFirst (a : ℕ → R) (z : R) (m n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if (i : ℕ) = 0 then z ^ (j : ℕ) else tpEntry a ((m : ℤ) + (i : ℕ) - (j : ℕ))

theorem det_padeMatFirst_neg (a : ℕ → R) (z : R) (m n : ℕ) :
    (padeMatFirst a (-z) m n).det = padeSHat a m n z := by
  rw [Matrix.det_succ_row_zero, padeSHat]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : padeMatFirst a (-z) m n 0 j = (-z) ^ (j : ℕ) := by simp [padeMatFirst]
  have hsub : ((padeMatFirst a (-z) m n).submatrix Fin.succ j.succAbove).det = padeD a m n j := by
    unfold padeD
    congr 1
    ext i j'
    rw [Matrix.submatrix_apply, padeMatFirst, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by simp)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ]
    push_cast
    ring
  have hsq : ((-1 : R)) ^ (j : ℕ) * ((-1 : R)) ^ (j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hrow, hsub, neg_pow]
  linear_combination (z ^ (j : ℕ) * padeD a m n j) * hsq

/-- **`A_{m+1}^{(n)} Ŝ^{(m+1,n+1)}(z) = A_{m+1}^{(n+1)} Ŝ^{(m+1,n)}(z) + z A_{m+2}^{(n+1)}
Ŝ^{(m,n)}(z)`** -- Edrei's identity (5a).  Like `padeSHat_recurrence` it is an identity in the
entries and needs no positivity. -/
theorem padeSHat_recurrence' (a : ℕ → R) (m n : ℕ) (z : R) :
    toeplitzA a (m + 1) n * padeSHat a (m + 1) (n + 1) z
      = toeplitzA a (m + 1) (n + 1) * padeSHat a (m + 1) n z
        + z * (toeplitzA a (m + 2) (n + 1) * padeSHat a m n z) := by
  have hDJ := Shields.desnanot_jacobi (padeMatFirst a (-z) (m + 1) (n + 1))
  have ha : (padeMatFirst a (-z) (m + 1) (n + 1)).det = padeSHat a (m + 1) (n + 1) z :=
    det_padeMatFirst_neg a z (m + 1) (n + 1)
  have hb : ((padeMatFirst a (-z) (m + 1) (n + 1)).submatrix (fun i : Fin n => i.castSucc.succ)
      fun j : Fin n => j.castSucc.succ).det = toeplitzA a (m + 1) n := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeMatFirst, Matrix.of_apply, Matrix.of_apply,
        ite_eq_right (by simp)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hc : ((padeMatFirst a (-z) (m + 1) (n + 1)).submatrix Fin.succ Fin.succ).det
      = toeplitzA a (m + 1) (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeMatFirst, Matrix.of_apply, Matrix.of_apply,
        ite_eq_right (by simp)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ]
    push_cast
    ring
  have hd : ((padeMatFirst a (-z) (m + 1) (n + 1)).submatrix Fin.castSucc Fin.castSucc).det
      = padeSHat a (m + 1) n z := by
    have hEq : (padeMatFirst a (-z) (m + 1) (n + 1)).submatrix Fin.castSucc Fin.castSucc
        = padeMatFirst a (-z) (m + 1) n := by
      ext i j
      rw [Matrix.submatrix_apply, padeMatFirst, padeMatFirst, Matrix.of_apply, Matrix.of_apply,
        Fin.val_castSucc, Fin.val_castSucc]
    rw [hEq, det_padeMatFirst_neg]
  have he : ((padeMatFirst a (-z) (m + 1) (n + 1)).submatrix Fin.succ Fin.castSucc).det
      = toeplitzA a (m + 2) (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeMatFirst, Matrix.of_apply, Matrix.of_apply,
        ite_eq_right (by simp)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hf : ((padeMatFirst a (-z) (m + 1) (n + 1)).submatrix Fin.castSucc Fin.succ).det
      = (-z) * padeSHat a m n z := by
    have hEq : (padeMatFirst a (-z) (m + 1) (n + 1)).submatrix Fin.castSucc Fin.succ
        = (padeMatFirst a (-z) m n).updateRow 0 ((-z) • (padeMatFirst a (-z) m n) 0) := by
      ext i j
      by_cases hi : i = 0
      · subst hi
        rw [Matrix.updateRow_self, Matrix.submatrix_apply, padeMatFirst, Matrix.of_apply,
          ite_eq_left (by simp), Pi.smul_apply, padeMatFirst, Matrix.of_apply, ite_eq_left (by simp),
          smul_eq_mul, Fin.val_succ]
        ring
      · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
        rw [Matrix.updateRow_ne hi, Matrix.submatrix_apply, padeMatFirst, Matrix.of_apply,
          padeMatFirst, Matrix.of_apply, ite_eq_right (by simpa using hi'), ite_eq_right hi']
        refine congrArg (tpEntry a) ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring
    rw [hEq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, det_padeMatFirst_neg]
  rw [ha, hb, hc, hd, he, hf] at hDJ
  linear_combination hDJ

/-! ### Dodgson condensation of the table itself

The Padé table's own entries satisfy a Desnanot--Jacobi identity, and this is what makes
`m ↦ A_m^{(n)}` log-concave: the correction term is a product of two further minors, nonnegative
under `IsPF` and strictly positive under property (P). -/

/-- **`A_{m+1}^{(n+2)} A_{m+1}^{(n)} + A_{m+2}^{(n+1)} A_m^{(n+1)} = (A_{m+1}^{(n+1)})²`.**
Desnanot--Jacobi applied to the Toeplitz block itself, with no border. -/
theorem toeplitzA_dodgson (a : ℕ → R) (m n : ℕ) :
    toeplitzA a (m + 1) (n + 2) * toeplitzA a (m + 1) n
        + toeplitzA a (m + 2) (n + 1) * toeplitzA a m (n + 1)
      = toeplitzA a (m + 1) (n + 1) ^ 2 := by
  have hDJ := Shields.desnanot_jacobi
    (Matrix.of fun i j : Fin (n + 2) => tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ)))
  have ha : (Matrix.of fun i j : Fin (n + 2) => tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))).det
      = toeplitzA a (m + 1) (n + 2) := by
    unfold toeplitzA
    congr 1
  have hb : ((Matrix.of fun i j : Fin (n + 2) =>
        tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))).submatrix
      (fun i : Fin n => i.castSucc.succ) fun j : Fin n => j.castSucc.succ).det
      = toeplitzA a (m + 1) n := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hc : ((Matrix.of fun i j : Fin (n + 2) =>
        tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))).submatrix
      Fin.succ Fin.succ).det = toeplitzA a (m + 1) (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ]
    push_cast
    ring
  have hd : ((Matrix.of fun i j : Fin (n + 2) =>
        tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))).submatrix
      Fin.castSucc Fin.castSucc).det = toeplitzA a (m + 1) (n + 1) := by
    unfold toeplitzA
    congr 1
  have he : ((Matrix.of fun i j : Fin (n + 2) =>
        tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))).submatrix
      Fin.succ Fin.castSucc).det = toeplitzA a (m + 2) (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hf : ((Matrix.of fun i j : Fin (n + 2) =>
        tpEntry a ((m : ℤ) + 1 + (i : ℕ) - (j : ℕ))).submatrix
      Fin.castSucc Fin.succ).det = toeplitzA a m (n + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  rw [ha, hb, hc, hd, he, hf] at hDJ
  linear_combination hDJ

/-- **`m ↦ A_m^{(n+1)}` is log-concave for a totally positive sequence.**  At `n = 0` this is
`IsPF.log_concave`; the correction term `A_{m+1}^{(n+2)} A_{m+1}^{(n)}` is what the higher orders
contribute. -/
theorem IsPF.toeplitzA_log_concave (h : IsPF a) (m n : ℕ) :
    toeplitzA a m (n + 1) * toeplitzA a (m + 2) (n + 1) ≤ toeplitzA a (m + 1) (n + 1) ^ 2 := by
  have hD := toeplitzA_dodgson a m n
  nlinarith [mul_nonneg (h.toeplitzA_nonneg (m + 1) (n + 2)) (h.toeplitzA_nonneg (m + 1) n)]

/-- Under property (P) the log-concavity is strict, which is the positivity of Edrei's `γ_{m,n}`. -/
theorem HasPropertyP.toeplitzA_log_concave_strict (h : HasPropertyP a) (m n : ℕ) :
    toeplitzA a m (n + 1) * toeplitzA a (m + 2) (n + 1) < toeplitzA a (m + 1) (n + 1) ^ 2 := by
  have hD := toeplitzA_dodgson a m n
  nlinarith [mul_pos (h (m + 1) (n + 2)) (h (m + 1) n)]


/-! ### Edrei's identity (6) and the monotonicity behind assertion (ii)

Subtracting `A_m^{(n+1)}` times the companion recurrence from `A_{m+1}^{(n+1)}` times the first
leaves the two `Ŝ^{(m+1,n)}` terms canceled and the coefficient of `z` equal to
`(A_{m+1}^{(n+1)})² - A_m^{(n+1)} A_{m+2}^{(n+1)}`, which Dodgson turns into
`A_{m+1}^{(n+2)} A_{m+1}^{(n)}`. -/

/-- The cleared form of identity (6), carrying the common factor `A_{m+1}^{(n)}` that the divided
form cancels.  Valid for every coefficient sequence. -/
theorem padeSHat_difference (a : ℕ → R) (m n : ℕ) (z : R) :
    toeplitzA a (m + 1) n * (toeplitzA a (m + 1) (n + 1) * padeSHat a m (n + 1) z
        - toeplitzA a m (n + 1) * padeSHat a (m + 1) (n + 1) z)
      = z * (toeplitzA a (m + 1) (n + 2) * toeplitzA a (m + 1) n * padeSHat a m n z) := by
  have h5 := padeSHat_recurrence a m n z
  have h5' := padeSHat_recurrence' a m n z
  have hD := toeplitzA_dodgson a m n
  linear_combination toeplitzA a (m + 1) (n + 1) * h5 - toeplitzA a m (n + 1) * h5'
    - (z * padeSHat a m n z) * hD

/-! ### Canceling the common factor

Both sides of `padeSHat_difference` carry `A_{m+1}^{(n)}`, and canceling it needs the factor to be
nonzero, which property (P) supplies.  The cancellation is in fact valid at every sequence: the
cleared identity is an identity between polynomials in the entries `a_μ`, and the ring of such
polynomials is an integral domain.  The route below realizes that argument inside a single
indeterminate.  Perturbing the entry `a_p` to `a_p - X` over `R[X]` turns the Toeplitz determinant
`A_p^{(n)}` into the characteristic polynomial of the unperturbed matrix up to sign, which is monic
and therefore nonzero; the cancellation happens there, and evaluating at `X = 0` returns the
identity for the original sequence.
-/

section Cancel

variable {S : Type*} [CommRing S]

/-- The Toeplitz entry commutes with a ring homomorphism. -/
theorem tpEntry_map (f : R →+* S) (a : ℕ → R) (k : ℤ) :
    f (tpEntry a k) = tpEntry (fun μ => f (a μ)) k := by
  unfold tpEntry
  split <;> simp

theorem toeplitzA_map (f : R →+* S) (a : ℕ → R) (m n : ℕ) :
    f (toeplitzA a m n) = toeplitzA (fun μ => f (a μ)) m n := by
  rw [toeplitzA, toeplitzA, f.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, tpEntry_map]

theorem padeD_map (f : R →+* S) (a : ℕ → R) (m n : ℕ) (k : Fin (n + 1)) :
    f (padeD a m n k) = padeD (fun μ => f (a μ)) m n k := by
  rw [padeD, padeD, f.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, tpEntry_map]

theorem padeSHat_map (f : R →+* S) (a : ℕ → R) (m n : ℕ) (z : R) :
    f (padeSHat a m n z) = padeSHat (fun μ => f (a μ)) m n (f z) := by
  simp [padeSHat, map_sum, padeD_map]

/-- The sequence `a` with `X` subtracted from the single entry `a_p`, read in `R[X]`. -/
noncomputable def perturb (a : ℕ → R) (p : ℕ) : ℕ → Polynomial R :=
  fun μ => Polynomial.C (a μ) - if μ = p then Polynomial.X else 0

theorem tpEntry_perturb (a : ℕ → R) (p : ℕ) (k : ℤ) :
    tpEntry (perturb a p) k
      = Polynomial.C (tpEntry a k) - (if k = (p : ℤ) then Polynomial.X else 0) := by
  unfold tpEntry perturb
  by_cases hk : 0 ≤ k
  · by_cases hkp : k = (p : ℤ)
    · subst hkp
      simp [hk]
    · have hne : k.toNat ≠ p := by omega
      simp [hk, hkp, hne]
  · have hkp : k ≠ (p : ℤ) := by omega
    simp [hk, hkp]

/-- The perturbed Toeplitz determinant at the perturbed row is the characteristic polynomial of the
unperturbed matrix up to sign, hence nonzero. -/
theorem toeplitzA_perturb_ne_zero [IsDomain R] (a : ℕ → R) (p n : ℕ) :
    toeplitzA (perturb a p) p n ≠ 0 := by
  have hM : (Matrix.of fun i j : Fin n => tpEntry (perturb a p) ((p : ℤ) + (i : ℕ) - (j : ℕ)))
      = -charmatrix (Matrix.of fun i j : Fin n => tpEntry a ((p : ℤ) + (i : ℕ) - (j : ℕ))) := by
    ext i j
    have hidx : ((p : ℤ) + (i : ℕ) - (j : ℕ) = (p : ℤ)) ↔ i = j := by
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; ring
    rw [Matrix.neg_apply, charmatrix_apply, Matrix.of_apply, tpEntry_perturb]
    by_cases hij : i = j
    · simp [hij, Matrix.diagonal_apply_eq]
    · simp [hidx, hij]
  rw [toeplitzA, hM, Matrix.det_neg, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (Matrix.charpoly_monic _).ne_zero

/-- **Identity (6), for every coefficient sequence.**  `A_{m+1}^{(n+1)} Ŝ^{(m,n+1)}(z)
= A_m^{(n+1)} Ŝ^{(m+1,n+1)}(z) + z A_{m+1}^{(n+2)} Ŝ^{(m,n)}(z)`, with the common factor
`A_{m+1}^{(n)}` of `padeSHat_difference` canceled and no hypothesis on the table. -/
theorem padeSHat_difference_div [IsDomain R] (a : ℕ → R) (m n : ℕ) (z : R) :
    toeplitzA a (m + 1) (n + 1) * padeSHat a m (n + 1) z
      = toeplitzA a m (n + 1) * padeSHat a (m + 1) (n + 1) z
        + z * (toeplitzA a (m + 1) (n + 2) * padeSHat a m n z) := by
  set b := perturb a (m + 1) with hb
  have hdiv : toeplitzA b (m + 1) (n + 1) * padeSHat b m (n + 1) (Polynomial.C z)
      = toeplitzA b m (n + 1) * padeSHat b (m + 1) (n + 1) (Polynomial.C z)
        + Polynomial.C z * (toeplitzA b (m + 1) (n + 2) * padeSHat b m n (Polynomial.C z)) := by
    refine mul_left_cancel₀ (toeplitzA_perturb_ne_zero a (m + 1) n) ?_
    linear_combination padeSHat_difference b m n (Polynomial.C z)
  have hfun : (fun μ => Polynomial.eval (0 : R) (b μ)) = a := by
    funext μ
    by_cases hμ : μ = m + 1 <;> simp [hb, perturb, hμ]
  have key := congrArg (Polynomial.evalRingHom (0 : R)) hdiv
  simpa [map_add, map_mul, toeplitzA_map, padeSHat_map, hfun] using key

/-- Identity (6) read off coefficient `k+1`. -/
theorem padeDCoeff_difference (a : ℕ → ℝ) (m n k : ℕ) :
    toeplitzA a (m + 1) (n + 1) * padeDCoeff a m (n + 1) (k + 1)
      = toeplitzA a m (n + 1) * padeDCoeff a (m + 1) (n + 1) (k + 1)
        + toeplitzA a (m + 1) (n + 2) * padeDCoeff a m n k := by
  have hp : Polynomial.C (toeplitzA a (m + 1) (n + 1)) * padeSPoly a m (n + 1)
      = Polynomial.C (toeplitzA a m (n + 1)) * padeSPoly a (m + 1) (n + 1)
        + Polynomial.X * (Polynomial.C (toeplitzA a (m + 1) (n + 2)) * padeSPoly a m n) := by
    refine Polynomial.funext fun z => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      padeSPoly_eval]
    exact padeSHat_difference_div a m n z
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (k + 1)) hp
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, padeSPoly_coeff] using hcoeff

end Cancel


/-- **Identity (6).**  `A_{m+1}^{(n+1)} Ŝ^{(m,n+1)}(z) = A_m^{(n+1)} Ŝ^{(m+1,n+1)}(z)
+ z A_{m+1}^{(n+2)} Ŝ^{(m,n)}(z)`.  Property (P) is not needed for it: this is
`padeSHat_difference_div` under a hypothesis the argument there does without. -/
theorem HasPropertyP.padeSHat_difference (_h : HasPropertyP a) (m n : ℕ) (z : ℝ) :
    toeplitzA a (m + 1) (n + 1) * padeSHat a m (n + 1) z
      = toeplitzA a m (n + 1) * padeSHat a (m + 1) (n + 1) z
        + z * (toeplitzA a (m + 1) (n + 2) * padeSHat a m n z) :=
  padeSHat_difference_div a m n z

/-- Identity (6) read off coefficient `k+1`. -/
theorem HasPropertyP.padeDCoeff_difference (_h : HasPropertyP a) (m n k : ℕ) :
    toeplitzA a (m + 1) (n + 1) * padeDCoeff a m (n + 1) (k + 1)
      = toeplitzA a m (n + 1) * padeDCoeff a (m + 1) (n + 1) (k + 1)
        + toeplitzA a (m + 1) (n + 2) * padeDCoeff a m n k :=
  _root_.EdreiClass.padeDCoeff_difference a m n k

/-! ### Assertion (ii) -/

/-- The coefficient of `zᵏ` in `S^{(m,n)}`, i.e. `D_{m,n,k} / A_m^{(n)}`. -/
noncomputable def padeSCoeff (a : ℕ → ℝ) (m n k : ℕ) : ℝ := padeDCoeff a m n k / toeplitzA a m n

theorem HasPropertyP.padeSCoeff_zero (h : HasPropertyP a) (m n : ℕ) : padeSCoeff a m n 0 = 1 := by
  rw [padeSCoeff, padeDCoeff_zero, div_self (ne_of_gt (h m n))]

theorem HasPropertyP.padeSCoeff_pos (h : HasPropertyP a) (m n k : ℕ) (hk : k ≤ n) :
    0 < padeSCoeff a m n k :=
  div_pos (h.padeDCoeff_pos n m k hk) (h m n)

theorem HasPropertyP.padeSCoeff_nonneg (h : HasPropertyP a) (m n k : ℕ) :
    0 ≤ padeSCoeff a m n k := by
  by_cases hk : k ≤ n
  · exact (h.padeSCoeff_pos m n k hk).le
  · rw [padeSCoeff, padeDCoeff_of_gt a m n k (by omega), zero_div]

/-- The strict step of assertion (ii): a coefficient of positive degree that is actually present
strictly decreases in `m`. -/
theorem HasPropertyP.padeSCoeff_succ_lt (h : HasPropertyP a) (m n k : ℕ) (hk : k ≤ n) :
    padeSCoeff a (m + 1) (n + 1) (k + 1) < padeSCoeff a m (n + 1) (k + 1) := by
  rw [padeSCoeff, padeSCoeff, div_lt_div_iff₀ (h (m + 1) (n + 1)) (h m (n + 1))]
  have hrec := h.padeDCoeff_difference m n k
  nlinarith [mul_pos (h (m + 1) (n + 2)) (h.padeDCoeff_pos n m k hk)]

theorem HasPropertyP.padeSCoeff_succ_le (h : HasPropertyP a) (m n k : ℕ) :
    padeSCoeff a (m + 1) n k ≤ padeSCoeff a m n k := by
  match n, k with
  | 0, 0 => rw [h.padeSCoeff_zero, h.padeSCoeff_zero]
  | 0, (k + 1) =>
    rw [padeSCoeff, padeSCoeff, padeDCoeff_of_gt a _ 0 (k + 1) (by omega),
      padeDCoeff_of_gt a _ 0 (k + 1) (by omega), zero_div, zero_div]
  | (n + 1), 0 => rw [h.padeSCoeff_zero, h.padeSCoeff_zero]
  | (n + 1), (k + 1) =>
    by_cases hk : k ≤ n
    · exact (h.padeSCoeff_succ_lt m n k hk).le
    · rw [padeSCoeff, padeSCoeff, padeDCoeff_of_gt a _ (n + 1) (k + 1) (by omega),
        padeDCoeff_of_gt a _ (n + 1) (k + 1) (by omega), zero_div, zero_div]

theorem HasPropertyP.antitone_padeSCoeff (h : HasPropertyP a) (n k : ℕ) :
    Antitone fun m => padeSCoeff a m n k :=
  antitone_nat_of_succ_le fun m => h.padeSCoeff_succ_le m n k

/-- The limit of the coefficient of `zᵏ` in `S^{(m,n)}` as `m → ∞`: the infimum of a sequence that
property (P) makes nonincreasing and nonnegative. -/
noncomputable def padeSLimit (a : ℕ → ℝ) (n k : ℕ) : ℝ := ⨅ m : ℕ, padeSCoeff a m n k

theorem HasPropertyP.bddBelow_padeSCoeff (h : HasPropertyP a) (n k : ℕ) :
    BddBelow (Set.range fun m => padeSCoeff a m n k) := by
  refine ⟨0, ?_⟩
  rintro x ⟨m, rfl⟩
  exact h.padeSCoeff_nonneg m n k

theorem HasPropertyP.tendsto_padeSLimit (h : HasPropertyP a) (n k : ℕ) :
    Filter.Tendsto (fun m => padeSCoeff a m n k) Filter.atTop (nhds (padeSLimit a n k)) :=
  tendsto_atTop_ciInf (h.antitone_padeSCoeff n k) (h.bddBelow_padeSCoeff n k)

theorem HasPropertyP.padeSLimit_nonneg (h : HasPropertyP a) (n k : ℕ) : 0 ≤ padeSLimit a n k :=
  le_ciInf fun m => h.padeSCoeff_nonneg m n k

theorem HasPropertyP.padeSLimit_le (h : HasPropertyP a) (m n k : ℕ) :
    padeSLimit a n k ≤ padeSCoeff a m n k :=
  ciInf_le (h.bddBelow_padeSCoeff n k) m

theorem HasPropertyP.padeSLimit_zero (h : HasPropertyP a) (n : ℕ) : padeSLimit a n 0 = 1 := by
  simp [padeSLimit, h.padeSCoeff_zero]

/-- Above degree `n` the coefficient is `0` at every `m`, so the limit is `0` whatever the table
does. -/
theorem padeSLimit_of_gt (a : ℕ → ℝ) (n k : ℕ) (hk : n < k) :
    padeSLimit a n k = 0 := by
  have hz : ∀ m : ℕ, padeSCoeff a m n k = 0 := fun m => by
    rw [padeSCoeff, padeDCoeff_of_gt a m n k hk, zero_div]
  simp [padeSLimit, hz]

/-- **Assertion (ii): `lim_{m→∞} Q^{(m,n)}(z)` exists.**  Coefficientwise: each coefficient of
`S^{(m,n)}` is nonincreasing in `m` and bounded below by `0`, hence converges, and its limit is
nonnegative.  The coefficient of `z⁰` is constantly `1`, so the limit polynomial is again
normalized at the origin. -/
theorem HasPropertyP.exists_tendsto_padeSCoeff (h : HasPropertyP a) (n k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun m => padeSCoeff a m n k) Filter.atTop (nhds L) :=
  ⟨padeSLimit a n k, h.padeSLimit_nonneg n k, h.tendsto_padeSLimit n k⟩

/-! ### The limit polynomial

The limit of assertion (ii) is named coefficientwise, so that the next stage of Edrei's argument
has an object to work with rather than an existential.  `padeSLimit a n` is the coefficient
sequence of `lim_{m→∞} S^{(m,n)}`: it starts at `1`, is supported in degrees `≤ n`, and is
nonnegative. -/

/-- The limit polynomial of assertion (ii), as a polynomial of degree at most `n`. -/
noncomputable def padeSLimitPoly (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (padeSLimit a n k) * Polynomial.X ^ k

theorem padeSLimitPoly_coeff (a : ℕ → ℝ) (n k : ℕ) :
    (padeSLimitPoly a n).coeff k = padeSLimit a n k := by
  rw [padeSLimitPoly, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_range.2 (by omega)) hmem
  · rw [padeSLimit_of_gt a n k (by omega), Finset.sum_eq_zero]
    intro b hb
    have hbk : b ≠ k := by
      have := Finset.mem_range.1 hb
      omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbk]

theorem padeSLimitPoly_natDegree_le (a : ℕ → ℝ) (n : ℕ) : (padeSLimitPoly a n).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow k).le.trans (by simpa using Finset.mem_range_succ_iff.1 hk))

/-- The limit polynomial is normalized at the origin, matching `S^{(m,n)}(0) = 1`. -/
theorem HasPropertyP.padeSLimitPoly_eval_zero (h : HasPropertyP a) (n : ℕ) :
    (padeSLimitPoly a n).eval 0 = 1 := by
  rw [padeSLimitPoly, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single 0]
  · simp [h.padeSLimit_zero]
  · intro b _ hb
    simp [zero_pow hb]
  · intro hmem
    exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) hmem

/-! ### Assertions (iii) and (iv): the limit polynomial factors

Dividing the Desnanot--Jacobi identity `padeSHat_recurrence` by `A_{m+1}^{(n)} A_m^{(n+1)}` turns
it into a recurrence for the *normalized* polynomials,
`S^{(m,n+1)}(z) = S^{(m+1,n)}(z) + z β_{m,n} S^{(m,n)}(z)`, whose multiplier

`β_{m,n} = A_{m+1}^{(n+1)} A_m^{(n)} / (A_{m+1}^{(n)} A_m^{(n+1)})`

is positive under property (P).  Reading the recurrence at `k = 0`, where `S^{(m,n)}_0 = 1`,
exhibits `β_{m,n}` as a difference of two coefficients, so assertion (ii) already gives its
convergence; passing to the limit factors one root off `padeSLimitPoly` at a time. -/

/-- Edrei's `β_{m,n}`: the multiplier of the divided form of identity (5). -/
noncomputable def padeBeta (a : ℕ → ℝ) (m n : ℕ) : ℝ :=
  toeplitzA a (m + 1) (n + 1) * toeplitzA a m n / (toeplitzA a (m + 1) n * toeplitzA a m (n + 1))

theorem HasPropertyP.padeBeta_pos (h : HasPropertyP a) (m n : ℕ) : 0 < padeBeta a m n :=
  div_pos (mul_pos (h (m + 1) (n + 1)) (h m n)) (mul_pos (h (m + 1) n) (h m (n + 1)))

theorem HasPropertyP.padeBeta_nonneg (h : HasPropertyP a) (m n : ℕ) : 0 ≤ padeBeta a m n :=
  (h.padeBeta_pos m n).le

/-- **The divided form of identity (5).**  `S^{(m,n+1)} = S^{(m+1,n)} + z β_{m,n} S^{(m,n)}`, read
coefficientwise.  Property (P) enters only to make the four determinants invertible. -/
theorem HasPropertyP.padeSCoeff_recurrence (h : HasPropertyP a) (m n k : ℕ) :
    padeSCoeff a m (n + 1) (k + 1)
      = padeSCoeff a (m + 1) n (k + 1) + padeBeta a m n * padeSCoeff a m n k := by
  have h1 : toeplitzA a (m + 1) n ≠ 0 := ne_of_gt (h (m + 1) n)
  have h2 : toeplitzA a m (n + 1) ≠ 0 := ne_of_gt (h m (n + 1))
  have h3 : toeplitzA a m n ≠ 0 := ne_of_gt (h m n)
  have hrec := padeDCoeff_recurrence a m n k
  rw [padeSCoeff, padeSCoeff, padeSCoeff, padeBeta]
  field_simp
  linear_combination hrec

/-- `β_{m,n}` is a difference of two entries of the table, which is what makes it converge. -/
theorem HasPropertyP.padeBeta_eq_sub (h : HasPropertyP a) (m n : ℕ) :
    padeBeta a m n = padeSCoeff a m (n + 1) 1 - padeSCoeff a (m + 1) n 1 := by
  have := h.padeSCoeff_recurrence m n 0
  rw [h.padeSCoeff_zero m n, mul_one] at this
  linarith

/-- The limit of `β_{m,n}` as `m → ∞`, named through the limits of assertion (ii). -/
noncomputable def padeBetaLimit (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  padeSLimit a (n + 1) 1 - padeSLimit a n 1

/-- **Assertion (iii).**  `β_{m,n}` converges as `m → ∞`. -/
theorem HasPropertyP.tendsto_padeBeta (h : HasPropertyP a) (n : ℕ) :
    Filter.Tendsto (fun m => padeBeta a m n) Filter.atTop (nhds (padeBetaLimit a n)) := by
  have hfun : (fun m => padeBeta a m n)
      = fun m => padeSCoeff a m (n + 1) 1 - padeSCoeff a (m + 1) n 1 :=
    funext fun m => h.padeBeta_eq_sub m n
  rw [hfun, padeBetaLimit]
  exact (h.tendsto_padeSLimit (n + 1) 1).sub
    ((h.tendsto_padeSLimit n 1).comp (Filter.tendsto_add_atTop_nat 1))

theorem HasPropertyP.padeBetaLimit_nonneg (h : HasPropertyP a) (n : ℕ) : 0 ≤ padeBetaLimit a n :=
  ge_of_tendsto' (h.tendsto_padeBeta n) fun m => h.padeBeta_nonneg m n

/-- **Assertion (iv).**  The divided recurrence survives the limit `m → ∞`. -/
theorem HasPropertyP.padeSLimit_recurrence (h : HasPropertyP a) (n k : ℕ) :
    padeSLimit a (n + 1) (k + 1)
      = padeSLimit a n (k + 1) + padeBetaLimit a n * padeSLimit a n k := by
  refine tendsto_nhds_unique (h.tendsto_padeSLimit (n + 1) (k + 1)) ?_
  have hfun : (fun m => padeSCoeff a m (n + 1) (k + 1))
      = fun m => padeSCoeff a (m + 1) n (k + 1) + padeBeta a m n * padeSCoeff a m n k :=
    funext fun m => h.padeSCoeff_recurrence m n k
  rw [hfun]
  exact ((h.tendsto_padeSLimit n (k + 1)).comp (Filter.tendsto_add_atTop_nat 1)).add
    ((h.tendsto_padeBeta n).mul (h.tendsto_padeSLimit n k))

/-- **Assertion (iv), in polynomial form.**  Each step of the table multiplies the limit polynomial
by one factor `1 + β_n z`. -/
theorem HasPropertyP.padeSLimitPoly_succ (h : HasPropertyP a) (n : ℕ) :
    padeSLimitPoly a (n + 1)
      = (1 + Polynomial.C (padeBetaLimit a n) * Polynomial.X) * padeSLimitPoly a n := by
  refine Polynomial.ext fun k => ?_
  rw [add_mul, one_mul, Polynomial.coeff_add, padeSLimitPoly_coeff, padeSLimitPoly_coeff,
    mul_assoc, Polynomial.coeff_C_mul]
  match k with
  | 0 => simp [h.padeSLimit_zero]
  | k + 1 => rw [Polynomial.coeff_X_mul, padeSLimitPoly_coeff, h.padeSLimit_recurrence]

/-- Assertion (iv) iterated: the limit polynomial is a product of `n` factors `1 + β_j z` with
every `β_j ≥ 0`, so its zeros are real and nonpositive. -/
theorem HasPropertyP.padeSLimitPoly_eq_prod (h : HasPropertyP a) (n : ℕ) :
    padeSLimitPoly a n
      = ∏ j ∈ Finset.range n, (1 + Polynomial.C (padeBetaLimit a j) * Polynomial.X) := by
  induction n with
  | zero => simp [padeSLimitPoly, h.padeSLimit_zero]
  | succ n ih => rw [h.padeSLimitPoly_succ n, ih, Finset.prod_range_succ, mul_comm]

/-- The factorization keeps the limit polynomial positive on the nonnegative axis: no zero of
`S^{(∞,n)}` lies in `[0, ∞)`. -/
theorem HasPropertyP.padeSLimitPoly_eval_pos (h : HasPropertyP a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeSLimitPoly a n).eval x := by
  rw [h.padeSLimitPoly_eq_prod n, Polynomial.eval_prod]
  refine Finset.prod_pos fun j _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have := mul_nonneg (h.padeBetaLimit_nonneg j) hx
  linarith

/-! ### Assertion (v): the multipliers are summable

The bound lives in the first column of the table, where both determinants are triangular:
`A_0^{(n)} = a_0^n` and `D_{0,n+1,1} = a_1 a_0^n`, so `S^{(0,n+1)}_1 = a_1/a_0` for every `n`.
Assertion (ii) then bounds every partial sum `β_0 + ⋯ + β_{n-1} = S^{(∞,n)}_1` by that one
number, which is Edrei's `a_1/a_0`. -/

/-- The value of `Fin.succAbove` at `1`, which is the column map of the cofactor `D_{m,n,1}`. -/
theorem val_succAbove_one {n : ℕ} (j : Fin (n + 1)) :
    (((1 : Fin (n + 2)).succAbove j : Fin (n + 2)) : ℕ)
      = if (j : ℕ) = 0 then 0 else (j : ℕ) + 1 := by
  have h1 : ((1 : Fin (n + 2)) : ℕ) = 1 := by simp
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [ite_eq_left hj, Fin.succAbove_of_castSucc_lt, Fin.val_castSucc, hj]
    rw [Fin.lt_def, Fin.val_castSucc, h1, hj]
    omega
  · rw [ite_eq_right (by omega), Fin.succAbove_of_le_castSucc, Fin.val_succ]
    rw [Fin.le_def, Fin.val_castSucc, h1]
    omega

/-- `A_0^{(n)} = a_0^n`: the window at `m = 0` is lower triangular. -/
theorem toeplitzA_zero_left (a : ℕ → R) (n : ℕ) : toeplitzA a 0 n = a 0 ^ n := by
  rw [toeplitzA, Matrix.det_of_isLowerTriangular]
  · simp [tpEntry]
  · intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    refine tpEntry_of_neg a ?_
    push_cast
    omega

/-- `D_{0,n+1,1} = a_1 a_0^n`: the cofactor at `m = 0`, `k = 1` is lower triangular too, with `a_1`
in the corner. -/
theorem padeD_zero_left_one (a : ℕ → R) (n : ℕ) :
    padeD a 0 (n + 1) 1 = a 1 * a 0 ^ n := by
  rw [padeD, Matrix.det_of_isLowerTriangular]
  · simp only [Matrix.of_apply, val_succAbove_one]
    rw [Fin.prod_univ_succ]
    simp [tpEntry, show ∀ x : ℤ, 1 + (x + 1) - (x + 1 + 1) = 0 from fun x => by ring]
  · intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    refine tpEntry_of_neg a ?_
    rw [val_succAbove_one, ite_eq_right (by omega)]
    push_cast
    omega

/-- The first column of the table is constant in `n`: `S^{(0,n+1)}_1 = a_1/a_0`. -/
theorem HasPropertyP.padeSCoeff_zero_left_one (h : HasPropertyP a) (n : ℕ) :
    padeSCoeff a 0 (n + 1) 1 = a 1 / a 0 := by
  have h0 : (0 : ℝ) < a 0 := by simpa [toeplitzA_one] using h 0 1
  have hmk : (⟨1, by omega⟩ : Fin (n + 2)) = 1 := by
    ext
    simp
  rw [padeSCoeff, padeDCoeff, dite_eq_left (by omega), hmk, padeD_zero_left_one,
      toeplitzA_zero_left,
    pow_succ]
  field_simp

/-- Coefficient `1` of the limit polynomial is the partial sum of the multipliers. -/
theorem HasPropertyP.padeSLimit_one (h : HasPropertyP a) (n : ℕ) :
    padeSLimit a n 1 = ∑ j ∈ Finset.range n, padeBetaLimit a j := by
  induction n with
  | zero => simp [padeSLimit_of_gt a 0 1 (by omega)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, h.padeSLimit_recurrence n 0, h.padeSLimit_zero, mul_one]

/-- **Assertion (v), the bound.**  Every partial sum of the multipliers is at most `a_1/a_0`. -/
theorem HasPropertyP.sum_padeBetaLimit_le (h : HasPropertyP a) (n : ℕ) :
    ∑ j ∈ Finset.range n, padeBetaLimit a j ≤ a 1 / a 0 := by
  have h0 : (0 : ℝ) < a 0 := by simpa [toeplitzA_one] using h 0 1
  have h1 : (0 : ℝ) < a 1 := by simpa [toeplitzA_one] using h 1 1
  match n with
  | 0 => simpa using (div_pos h1 h0).le
  | n + 1 =>
    rw [← h.padeSLimit_one]
    exact (h.padeSLimit_le 0 (n + 1) 1).trans_eq (h.padeSCoeff_zero_left_one n)

/-- **Assertion (v).**  The multipliers are summable, with `∑ β_j ≤ a_1/a_0`. -/
theorem HasPropertyP.summable_padeBetaLimit (h : HasPropertyP a) : Summable (padeBetaLimit a) :=
  summable_of_sum_range_le (fun j => h.padeBetaLimit_nonneg j) h.sum_padeBetaLimit_le

theorem HasPropertyP.tsum_padeBetaLimit_le (h : HasPropertyP a) :
    ∑' j, padeBetaLimit a j ≤ a 1 / a 0 :=
  Real.tsum_le_of_sum_range_le (fun j => h.padeBetaLimit_nonneg j) h.sum_padeBetaLimit_le

/-! ### Assertion (vi): the coefficients of `f Q^{(∞,n)}`

Bordering the Padé minor with the Toeplitz row `k` gives the coefficient of `z^k` in
`f(z) Q̂^{(m,n)}(z)`, where `Q̂^{(m,n)}(z) = Ŝ^{(m,n)}(-z)`.  For `k ≤ m` that bordered matrix is
again a minor of the Toeplitz matrix, on the increasing rows `k, m+1, …, m+n`, so total positivity
alone makes the coefficient nonnegative -- and every `k` is eventually below `m`.  Passing to the
limit of assertion (ii) gives Edrei's (vi): `f(z) ∏_{j<n} (1 - β_j z)` has nonnegative
coefficients. -/

/-- The Padé minor bordered by the Toeplitz row `k`, which sits **first**. -/
noncomputable def padeConvMat (a : ℕ → R) (m n k : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    tpEntry a ((if (i : ℕ) = 0 then (k : ℤ) else (m : ℤ) + (i : ℕ)) - (j : ℕ))

/-- The coefficient of `z^k` in `f(z) Q̂^{(m,n)}(z)`, with `Q̂^{(m,n)}(z) = Ŝ^{(m,n)}(-z)`. -/
noncomputable def padeConv (a : ℕ → R) (m n k : ℕ) : R :=
  ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * (padeD a m n j * tpEntry a ((k : ℤ) - (j : ℕ)))

theorem padeConv_eq_det (a : ℕ → R) (m n k : ℕ) :
    padeConv a m n k = (padeConvMat a m n k).det := by
  rw [Matrix.det_succ_row_zero, padeConv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : padeConvMat a m n k 0 j = tpEntry a ((k : ℤ) - (j : ℕ)) := by
    simp [padeConvMat]
  have hsub : ((padeConvMat a m n k).submatrix Fin.succ j.succAbove).det = padeD a m n j := by
    unfold padeD
    congr 1
    ext i j'
    rw [Matrix.submatrix_apply, padeConvMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by simp [Fin.val_succ])]
    congr 1
    push_cast [Fin.val_succ]
    ring
  rw [hrow, hsub]
  ring

/-- For `k ≤ m` the bordered matrix is a minor of the Toeplitz matrix on increasing rows. -/
theorem padeConvMat_eq_minor (a : ℕ → ℝ) {m n k : ℕ} (hk : k ≤ m) :
    padeConvMat a m n k
      = ((Shields.toeplitzLower a (m + n + 1)).submatrix
          (fun i : Fin (n + 1) =>
            (⟨if (i : ℕ) = 0 then k else m + (i : ℕ), by have := i.isLt; split <;> omega⟩ :
              Fin (m + n + 1)))
          (fun j : Fin (n + 1) => (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (m + n + 1)))) := by
  ext i j
  rw [Matrix.submatrix_apply, toeplitzLower_apply_eq_tpEntry, padeConvMat, Matrix.of_apply]
  congr 1
  by_cases hi : (i : ℕ) = 0 <;> simp [hi]

/-- **Assertion (vi) at finite `m`.**  Total positivity alone gives the sign, for every coefficient
of degree at most `m`. -/
theorem IsPF.padeConv_nonneg (h : IsPF a) {m n k : ℕ} (hk : k ≤ m) : 0 ≤ padeConv a m n k := by
  rw [padeConv_eq_det, padeConvMat_eq_minor a hk]
  refine h (n + 1) (m + n + 1) _ _ ?_ ?_ <;> rw [Shields.mem_increasingSelections] <;>
    intro i j hij
  · have hij' : (i : ℕ) < (j : ℕ) := hij
    refine Fin.mk_lt_mk.2 ?_
    split <;> split <;> omega
  · exact Fin.mk_lt_mk.2 hij

/-- The normalized form: the coefficient of `z^k` in `f(z) Q^{(m,n)}(z)`. -/
noncomputable def padeConvS (a : ℕ → ℝ) (m n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (padeSCoeff a m n j * tpEntry a ((k : ℤ) - j))

theorem HasPropertyP.padeConvS_mul (h : HasPropertyP a) (m n k : ℕ) :
    padeConvS a m n k * toeplitzA a m n = padeConv a m n k := by
  have hA : toeplitzA a m n ≠ 0 := ne_of_gt (h m n)
  rw [padeConvS, Finset.sum_mul, padeConv, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ) ^ j * (padeSCoeff a m n j * tpEntry a ((k : ℤ) - j)) * toeplitzA a m n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [padeSCoeff, padeDCoeff_of_le a m n j]
  field_simp

theorem IsPF.padeConvS_nonneg (hpf : IsPF a) (h : HasPropertyP a) {m n k : ℕ} (hk : k ≤ m) :
    0 ≤ padeConvS a m n k := by
  refine le_of_mul_le_mul_right ?_ (h m n)
  rw [zero_mul, h.padeConvS_mul]
  exact hpf.padeConv_nonneg hk

/-- The coefficient of `z^k` in `f(z) S^{(∞,n)}(-z) = f(z) ∏_{j<n} (1 - β_j z)`. -/
noncomputable def padeConvLimit (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (padeSLimit a n j * tpEntry a ((k : ℤ) - j))

theorem HasPropertyP.tendsto_padeConvS (h : HasPropertyP a) (n k : ℕ) :
    Filter.Tendsto (fun m => padeConvS a m n k) Filter.atTop (nhds (padeConvLimit a n k)) :=
  tendsto_finsetSum _ fun j _ =>
    ((h.tendsto_padeSLimit n j).mul_const _).const_mul _

/-- **Assertion (vi).**  `f(z) ∏_{j<n} (1 - β_j z)` has nonnegative coefficients. -/
theorem IsPF.padeConvLimit_nonneg (hpf : IsPF a) (h : HasPropertyP a) (n k : ℕ) :
    0 ≤ padeConvLimit a n k :=
  ge_of_tendsto (h.tendsto_padeConvS n k)
    (Filter.eventually_atTop.2 ⟨k, fun _ hm => hpf.padeConvS_nonneg h hm⟩)

/-! ### Assertion (vii): the coefficients of `f Q`

Taking `n → ∞` in (vi) needs the coefficients of `∏_{j<n} (1 - β_j z)` to settle.  They do:
each is monotone in `n` by the recurrence, and bounded by `∏_{j<n}(1 + β_j) ≤ exp(∑ β_j)`, which
assertion (v) caps at `exp(a_1/a_0)`.  So each coefficient converges, and the sign survives. -/

theorem HasPropertyP.padeSLimit_le_eval_one (h : HasPropertyP a) (n k : ℕ) :
    padeSLimit a n k ≤ (padeSLimitPoly a n).eval 1 := by
  have heval : (padeSLimitPoly a n).eval 1 = ∑ j ∈ Finset.range (n + 1), padeSLimit a n j := by
    simp [padeSLimitPoly, Polynomial.eval_finsetSum]
  rw [heval]
  by_cases hk : k ≤ n
  · exact Finset.single_le_sum (f := fun j => padeSLimit a n j)
      (fun j _ => h.padeSLimit_nonneg n j) (Finset.mem_range.2 (by omega))
  · rw [padeSLimit_of_gt a n k (by omega)]
    exact Finset.sum_nonneg fun j _ => h.padeSLimit_nonneg n j

/-- `∏_{j<n} (1 + β_j) ≤ exp(a_1/a_0)`, uniformly in `n`: the bound of assertion (v) caps the
whole product. -/
theorem HasPropertyP.padeSLimitPoly_eval_one_le_exp (h : HasPropertyP a) (n : ℕ) :
    (padeSLimitPoly a n).eval 1 ≤ Real.exp (a 1 / a 0) := by
  rw [h.padeSLimitPoly_eq_prod n, Polynomial.eval_prod]
  calc ∏ j ∈ Finset.range n, (1 + Polynomial.C (padeBetaLimit a j) * Polynomial.X).eval 1
      ≤ ∏ j ∈ Finset.range n, Real.exp (padeBetaLimit a j) := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_ <;>
          simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, mul_one]
        · have := h.padeBetaLimit_nonneg j
          linarith
        · have := Real.add_one_le_exp (padeBetaLimit a j)
          linarith
    _ = Real.exp (∑ j ∈ Finset.range n, padeBetaLimit a j) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (a 1 / a 0) := Real.exp_le_exp.2 (h.sum_padeBetaLimit_le n)

/-- Adjoining a factor `1 + β_n z` with `β_n ≥ 0` can only raise a coefficient. -/
theorem HasPropertyP.padeSLimit_mono (h : HasPropertyP a) (k : ℕ) :
    Monotone fun n => padeSLimit a n k := by
  refine monotone_nat_of_le_succ fun n => ?_
  match k with
  | 0 => rw [h.padeSLimit_zero, h.padeSLimit_zero]
  | k + 1 =>
    rw [h.padeSLimit_recurrence n k]
    have := mul_nonneg (h.padeBetaLimit_nonneg n) (h.padeSLimit_nonneg n k)
    linarith

/-- The coefficient of `z^k` in the infinite product `∏_j (1 + β_j z)`. -/
noncomputable def padeSLimitInf (a : ℕ → ℝ) (k : ℕ) : ℝ := ⨆ n : ℕ, padeSLimit a n k

theorem HasPropertyP.tendsto_padeSLimitInf (h : HasPropertyP a) (k : ℕ) :
    Filter.Tendsto (fun n => padeSLimit a n k) Filter.atTop (nhds (padeSLimitInf a k)) :=
  tendsto_atTop_ciSup (h.padeSLimit_mono k)
    ⟨Real.exp (a 1 / a 0), by
      rintro x ⟨n, rfl⟩
      exact (h.padeSLimit_le_eval_one n k).trans (h.padeSLimitPoly_eval_one_le_exp n)⟩

theorem HasPropertyP.padeSLimitInf_nonneg (h : HasPropertyP a) (k : ℕ) : 0 ≤ padeSLimitInf a k :=
  ge_of_tendsto' (h.tendsto_padeSLimitInf k) fun n => h.padeSLimit_nonneg n k

theorem HasPropertyP.padeSLimitInf_zero (h : HasPropertyP a) : padeSLimitInf a 0 = 1 := by
  simp [padeSLimitInf, h.padeSLimit_zero]

/-- The coefficient of `z^k` in `f(z) ∏_j (1 - β_j z)`. -/
noncomputable def padeConvInf (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (padeSLimitInf a j * tpEntry a ((k : ℤ) - j))

/-- Past degree `k` the factors contribute nothing to the coefficient of `z^k`. -/
theorem padeConvLimit_eq_of_le (a : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    padeConvLimit a n k
      = ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (padeSLimit a n j * tpEntry a ((k : ℤ) - j)) := by
  rw [padeConvLimit]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  refine (Finset.sum_subset hsub ?_).symm
  intro j _ hj
  have hj' : k + 1 ≤ j := by simpa using hj
  rw [tpEntry_of_neg a (by omega), mul_zero, mul_zero]

theorem HasPropertyP.tendsto_padeConvLimit (h : HasPropertyP a) (k : ℕ) :
    Filter.Tendsto (fun n => padeConvLimit a n k) Filter.atTop (nhds (padeConvInf a k)) := by
  rw [padeConvInf]
  refine Filter.Tendsto.congr' ?_
    (tendsto_finsetSum _ fun j _ => ((h.tendsto_padeSLimitInf j).mul_const _).const_mul _)
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (padeConvLimit_eq_of_le a hn).symm

/-- **Assertion (vii).**  `f(z) ∏_j (1 - β_j z)` has nonnegative coefficients. -/
theorem IsPF.padeConvInf_nonneg (hpf : IsPF a) (h : HasPropertyP a) (k : ℕ) :
    0 ≤ padeConvInf a k :=
  ge_of_tendsto' (h.tendsto_padeConvLimit k) fun n => hpf.padeConvLimit_nonneg h n k

/-! ### Property (P) is strictly stronger than `IsPF`, and the hook criterion says where

`IsPF` gives `A_m^{(n)} ≥ 0` and nothing more.  The gap is not an artifact of the definitions:
`toeplitzA a m n` is the transpose of the rectangular window `hookMatrix a n m`, so property (P)
is the strict half of `eq:hook-criterion` quantified over the whole quadrant, and the criterion's
vanishing half kills it on every symbol with `γ = 0` and finitely many parameters.  That is not
only the polynomial case, where the coefficients themselves run out: `1/(1-yz)` has every
coefficient positive for `y > 0` and still fails property (P), already at `A_1^{(2)}`.
Multiplying by `e^{γz}` restores it, and the pure Plancherel symbol satisfies property (P) at
every `(m,n)`.

The converse --- that a Pólya-frequency sequence which is *not* of that rational form satisfies
property (P) --- is the positivity half of `eq:hook-criterion` at a general symbol.  `Hook` does
not prove it, and the direct route through a positivity criterion is not taken here either.  What
is proved below, in `IsPF.hasPropertyP_or_exists_recurrence`, is its contrapositive: a single
vanishing minor propagates, so a Pólya-frequency sequence with `a 0 > 0` that fails property (P)
has a tail satisfying a linear recurrence.  Property (P) is therefore a hypothesis only on the
rational stratum, which the dichotomy names. -/

/-- The Padé-table minor and the rectangular window of `eq:hook-criterion` are transposes:
`A_m^{(n)} = Δ_{n,m}`. -/
theorem toeplitzA_eq_det_hookMatrix (a : ℕ → R) (m n : ℕ) :
    toeplitzA a m n = (hookMatrix a n m).det := by
  rw [toeplitzA, ← Matrix.det_transpose (hookMatrix a n m)]
  rfl

/-- **Property (P) is the strict half of `eq:hook-criterion`** over the whole quadrant. -/
theorem hasPropertyP_iff (a : ℕ → ℝ) :
    HasPropertyP a ↔ ∀ n k : ℕ, 0 < (hookMatrix a n k).det := by
  constructor
  · intro h n k
    rw [← toeplitzA_eq_det_hookMatrix]
    exact h k n
  · intro h m n
    rw [toeplitzA_eq_det_hookMatrix]
    exact h n m

/-- A single vanishing coefficient already refutes property (P), at `A_N^{(1)} = a_N`. -/
theorem not_hasPropertyP_of_eq_zero {a : ℕ → ℝ} {N : ℕ} (hN : a N = 0) : ¬ HasPropertyP a := by
  intro h
  have h1 := h N 1
  rw [toeplitzA_one, hN] at h1
  exact lt_irrefl 0 h1

/-- **The rational stratum fails property (P).**  For a symbol satisfying
`D(z)·∏(1-β_j z) = ∏(1+α_i z)` coefficientwise --- `γ = 0` with both parameter counts finite ---
the window vanishes on the complementary quadrant, so `A_m^{(n)} = 0` at `n = b+1`, `m = a+1`.
No positivity of the parameters is used, and the conclusion is about the table, not about
`IsPF`. -/
theorem not_hasPropertyP_of_rational {α β : List ℝ} {a : ℕ → ℝ}
    (hprod : ∀ m : ℕ, Shields.convCoeff (Shields.rootProdCoeff (β.map fun x => -x)) a m
      = Shields.rootProdCoeff α m) :
    ¬ HasPropertyP a := by
  intro h
  have hpos := (hasPropertyP_iff a).mp h (β.length + 1) (α.length + 1)
  rw [det_hookMatrix_eq_zero_of_rational hprod (by omega) (by omega)] at hpos
  exact lt_irrefl 0 hpos

/-- A polynomial symbol fails property (P): its coefficients vanish past its degree. -/
theorem not_hasPropertyP_rootProdCoeff (ys : List ℝ) :
    ¬ HasPropertyP (Shields.rootProdCoeff ys) :=
  not_hasPropertyP_of_eq_zero (rootProdCoeff_eq_zero_of_length_lt (Nat.lt_succ_self _))

/-- The coefficient sequence of `1 + z` is totally positive and fails property (P) at
`A_2^{(1)} = a_2 = 0`. -/
theorem isPF_rootProdCoeff_one : IsPF (Shields.rootProdCoeff [(1 : ℝ)]) :=
  isPF_rootProdCoeff (by simp)

theorem not_hasPropertyP_rootProdCoeff_one : ¬ HasPropertyP (Shields.rootProdCoeff [(1 : ℝ)]) :=
  not_hasPropertyP_rootProdCoeff _

/-! #### A Pólya-frequency symbol with no vanishing coefficient that still fails (P)

`1/(1-yz)` has coefficients `y^t`, positive at every index for `y > 0`, so the failure of
property (P) is not the failure of `not_hasPropertyP_of_eq_zero`.  Total positivity comes from
Aissen--Schoenberg--Whitney's Lemma 1 applied to `1 + yz`: the reciprocal of a Pólya-frequency
symbol, read at `-z`, is again one. -/

/-- The convolution inverse is unique, so a sequence convolving with `d` to `δ₀` is `invCoeff d`. -/
theorem eq_invCoeff_of_convCoeff {d e : ℕ → ℝ} (hd0 : d 0 = 1)
    (h : ∀ n, Shields.convCoeff d e n = if n = 0 then 1 else 0) (n : ℕ) :
    e n = invCoeff d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := h n
    have h2 := convCoeff_invCoeff hd0 n
    rw [Shields.convCoeff, Finset.sum_range_succ, Nat.sub_self, hd0, one_mul] at h1 h2
    have hsum : ∑ m ∈ Finset.range n, d (n - m) * e m
        = ∑ m ∈ Finset.range n, d (n - m) * invCoeff d m :=
      Finset.sum_congr rfl fun m hm => by rw [ih m (Finset.mem_range.mp hm)]
    rw [hsum] at h1
    linarith

/-- The reciprocal of `1 + yz` has the geometric coefficients `(-y)^m`. -/
theorem invCoeff_rootProdCoeff_singleton (y : ℝ) (m : ℕ) :
    invCoeff (Shields.rootProdCoeff [y]) m = (-y) ^ m := by
  refine (eq_invCoeff_of_convCoeff (rootProdCoeff_zero _) (fun n => ?_) m).symm
  have hgeo := convCoeff_geometric (-y) n
  rw [neg_neg] at hgeo
  rw [hgeo, rootProdCoeff_nil]

/-- **`1/(1-yz)` is a Pólya-frequency sequence** for `y ≥ 0`. -/
theorem isPF_geometric {y : ℝ} (hy : 0 ≤ y) : IsPF (fun t => y ^ t) := by
  have hbase : IsPF (Shields.rootProdCoeff [y]) := isPF_rootProdCoeff (by simpa using hy)
  have hrec := hbase.reciprocal (rootProdCoeff_zero _)
  have hfun : (fun m => (-1 : ℝ) ^ m * invCoeff (Shields.rootProdCoeff [y]) m)
      = fun t => y ^ t := by
    funext m
    rw [invCoeff_rootProdCoeff_singleton, ← mul_pow]
    norm_num
  rwa [hfun] at hrec

/-- **... and it fails property (P)**, at `A_1^{(2)} = Δ_{2,1} = det [[y, y²], [1, y]] = 0`,
with every coefficient nonzero when `y ≠ 0`.  So the failure of property (P) on the rational
stratum is not a statement about vanishing coefficients. -/
theorem not_hasPropertyP_geometric (y : ℝ) : ¬ HasPropertyP (fun t => y ^ t) := by
  intro h
  have hpos := (hasPropertyP_iff _).mp h 2 1
  rw [det_hookMatrix_geometric_eq_zero y le_rfl le_rfl] at hpos
  exact lt_irrefl 0 hpos

/-! #### Property (P) is satisfiable -/

/-- **The pure Plancherel symbol has property (P).**  `Δ_{n,k}(e^{γz}) = γ^{nk} ∏_{i<j<n}(j-i) /
∏_{j<n}(k+j)!` is strictly positive for `γ > 0` at every `n` and `k`, with no restriction of `n`
against `k`, so every minor of the Padé table is strictly positive.  With `isPF_expCoeff`, which
gives `IsPF (expCoeff γ)`, this inhabits the hypothesis class of every result above that carries
`HasPropertyP`. -/
theorem hasPropertyP_expCoeff {γ : ℝ} (hγ : 0 < γ) : HasPropertyP (expCoeff γ) := by
  intro m n
  rw [toeplitzA_eq_det_hookMatrix]
  exact det_hookMatrix_expCoeff_pos hγ n m

/-! #### The dichotomy, conditional on `eq:hook-criterion`

`not_hasPropertyP_of_rational` is one half of the decomposition Edrei's construction needs: a
Pólya-frequency sequence either sits in the rational stratum, where the Padé table degenerates, or
has property (P), where the construction runs.  The other half is the positivity half of
`eq:hook-criterion`, which is not proved anywhere in this development, so it is carried as a
hypothesis in the type --- exactly as `Hook.hook_all_iff_not_rational` carries it.  `hook_expCoeff`
shows the hypothesis is satisfiable. -/

/-- **Property (P) is nonrationality**, granting `eq:hook-criterion` for the symbol.  The forward
direction needs only the criterion; the reverse also needs the normalization `a_0 = 1`, which is
what fixes the `k = 0` column. -/
theorem hasPropertyP_iff_not_rational {a : ℕ → ℝ} {γ : ℝ} {A B : ℕ∞} (hd0 : a 0 = 1)
    (hγ : 0 ≤ γ)
    (hook : ∀ n k : ℕ, 0 < (hookMatrix a n k).det ↔ (0 < γ ∨ (k : ℕ∞) ≤ A ∨ (n : ℕ∞) ≤ B)) :
    HasPropertyP a ↔ ¬ IsRationalSymbol γ A B := by
  rw [← hook_all_iff_not_rational hγ hook, hasPropertyP_iff]
  constructor
  · intro h n k _ _
    exact h n k
  · intro h n k
    match n, k with
    | 0, k => simp [hookMatrix]
    | n + 1, 0 => rw [det_hookMatrix_zero hd0]; norm_num
    | n + 1, k + 1 => exact h (n + 1) (k + 1) (by omega) (by omega)

/-- The nonrational half of the dichotomy, stated on its own. -/
theorem hasPropertyP_of_not_rational {a : ℕ → ℝ} {γ : ℝ} {A B : ℕ∞} (hd0 : a 0 = 1) (hγ : 0 ≤ γ)
    (hook : ∀ n k : ℕ, 0 < (hookMatrix a n k).det ↔ (0 < γ ∨ (k : ℕ∞) ≤ A ∨ (n : ℕ∞) ≤ B))
    (hnr : ¬ IsRationalSymbol γ A B) : HasPropertyP a :=
  (hasPropertyP_iff_not_rational hd0 hγ hook).mpr hnr

/-- The criterion holds at `e^{γz}`, `γ > 0`, with both parameter counts `0`: the Plancherel
disjunct is true and every window is positive.  So the hypothesis bundle of
`hasPropertyP_iff_not_rational` is not vacuous. -/
theorem hook_expCoeff {γ : ℝ} (hγ : 0 < γ) (n k : ℕ) :
    0 < (hookMatrix (expCoeff γ) n k).det ↔ (0 < γ ∨ (k : ℕ∞) ≤ 0 ∨ (n : ℕ∞) ≤ 0) :=
  iff_of_true (det_hookMatrix_expCoeff_pos hγ n k) (Or.inl hγ)

theorem expCoeff_zero (γ : ℝ) : expCoeff γ 0 = 1 := by
  simp [expCoeff]

/-- `e^{γz}` is nonrational for `γ > 0`, so the dichotomy returns property (P) on it. -/
theorem hasPropertyP_expCoeff_of_dichotomy {γ : ℝ} (hγ : 0 < γ) : HasPropertyP (expCoeff γ) :=
  hasPropertyP_of_not_rational (expCoeff_zero γ) hγ.le (hook_expCoeff hγ)
    (fun hr => absurd hr.1 (ne_of_gt hγ))

/-! ### Vanishing propagation

`IsPF` gives `A_m^{(n)} ≥ 0`, and where the inequality is not strict the whole tail of the sequence
is already determined by finitely many of its terms.  Bordering the vanishing block by one further
Toeplitz row and condensing leaves an identity whose two sides carry opposite signs, so both
vanish; the vanishing border, expanded along its closing row, is a linear recurrence whose leading
coefficient is the neighboring minor.

Two blocks carry the argument.  `padeSW a m p k` sits on rows `m, …, m+p-1` closed by the row `k`,
columns `0, …, p`; `padeBorder a m p k` is the `(p+2) × (p+2)` block on rows `m+1, …, m+p+1` closed
by `k+1`, columns `0, …, p+1`.  Condensing the second has the first as both of its off-diagonal
corners, at two consecutive base points. -/

/-- The Padé block on rows `m, …, m+p-1` closed by the Toeplitz row `k`, which sits **last**. -/
noncomputable def padeSWMat (a : ℕ → R) (m p k : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
  Matrix.of fun i j =>
    tpEntry a ((if (i : ℕ) = p then (k : ℤ) else (m : ℤ) + (i : ℕ)) - (j : ℕ))

/-- The determinant of `padeSWMat`. -/
noncomputable def padeSW (a : ℕ → R) (m p k : ℕ) : R := (padeSWMat a m p k).det

/-- The block of rows `m+1, …, m+p+1` closed by the Toeplitz row `k+1`, one column wider. -/
noncomputable def padeBorderMat (a : ℕ → R) (m p k : ℕ) :
    Matrix (Fin (p + 2)) (Fin (p + 2)) R :=
  Matrix.of fun i j =>
    tpEntry a ((if (i : ℕ) = p + 1 then (k : ℤ) + 1 else (m : ℤ) + 1 + (i : ℕ)) - (j : ℕ))

/-- The determinant of `padeBorderMat`. -/
noncomputable def padeBorder (a : ℕ → R) (m p k : ℕ) : R := (padeBorderMat a m p k).det

/-- Expanding along the closing row identifies `padeSW` with the convolution coefficient of
assertion (vi), up to the sign of the row cycle. -/
theorem padeSW_eq_padeConv (a : ℕ → R) (m p k : ℕ) :
    padeSW a (m + 1) p k = (-1) ^ p * padeConv a m p k := by
  have hsub : ∀ j : Fin (p + 1),
      ((padeSWMat a (m + 1) p k).submatrix (Fin.last p).succAbove j.succAbove).det
        = padeD a m p j := by
    intro j
    unfold padeD
    congr 1
    ext i j'
    rw [Matrix.submatrix_apply, padeSWMat, Matrix.of_apply, Matrix.of_apply,
      Fin.succAbove_last_apply, ite_eq_right (by have := i.isLt; simp only [Fin.val_castSucc]; omega)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_castSucc]
    push_cast
    ring
  rw [padeSW, Matrix.det_succ_row _ (Fin.last p), padeConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsub j, padeSWMat, Matrix.of_apply, ite_eq_left (Fin.val_last p), Fin.val_last, pow_add]
  ring

/-- For `m + p ≤ k` the closing row is above every other, so `padeSWMat` is a minor of the Toeplitz
matrix on increasing rows and columns. -/
theorem padeSWMat_eq_minor (a : ℕ → ℝ) {m p k : ℕ} (hk : m + p ≤ k) :
    padeSWMat a m p k
      = ((Shields.toeplitzLower a (k + 1)).submatrix
          (fun i : Fin (p + 1) =>
            (⟨if (i : ℕ) = p then k else m + (i : ℕ), by have := i.isLt; split <;> omega⟩ :
              Fin (k + 1)))
          (fun j : Fin (p + 1) => (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (k + 1)))) := by
  ext i j
  rw [Matrix.submatrix_apply, toeplitzLower_apply_eq_tpEntry, padeSWMat, Matrix.of_apply]
  congr 1
  by_cases hi : (i : ℕ) = p <;> simp [hi]

theorem IsPF.padeSW_nonneg (h : IsPF a) {m p k : ℕ} (hk : m + p ≤ k) : 0 ≤ padeSW a m p k := by
  rw [padeSW, padeSWMat_eq_minor a hk]
  refine h (p + 1) (k + 1) _ _ ?_ ?_ <;> rw [Shields.mem_increasingSelections] <;> intro i j hij
  · have hij' : (i : ℕ) < (j : ℕ) := hij
    have := j.isLt
    refine Fin.mk_lt_mk.2 ?_
    split <;> split <;> omega
  · exact Fin.mk_lt_mk.2 hij

/-- The wider block is a minor on increasing rows as soon as `m + p + 1 ≤ k`. -/
theorem padeBorderMat_eq_minor (a : ℕ → ℝ) {m p k : ℕ} (hk : m + p + 1 ≤ k) :
    padeBorderMat a m p k
      = ((Shields.toeplitzLower a (k + 2)).submatrix
          (fun i : Fin (p + 2) =>
            (⟨if (i : ℕ) = p + 1 then k + 1 else m + 1 + (i : ℕ),
              by have := i.isLt; split <;> omega⟩ : Fin (k + 2)))
          (fun j : Fin (p + 2) => (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (k + 2)))) := by
  ext i j
  rw [Matrix.submatrix_apply, toeplitzLower_apply_eq_tpEntry, padeBorderMat, Matrix.of_apply]
  congr 1
  by_cases hi : (i : ℕ) = p + 1 <;> simp [hi]

theorem IsPF.padeBorder_nonneg (h : IsPF a) {m p k : ℕ} (hk : m + p + 1 ≤ k) :
    0 ≤ padeBorder a m p k := by
  rw [padeBorder, padeBorderMat_eq_minor a hk]
  refine h (p + 2) (k + 2) _ _ ?_ ?_ <;> rw [Shields.mem_increasingSelections] <;> intro i j hij
  · have hij' : (i : ℕ) < (j : ℕ) := hij
    have := j.isLt
    refine Fin.mk_lt_mk.2 ?_
    split <;> split <;> omega
  · exact Fin.mk_lt_mk.2 hij

/-- **Condensation of the bordered block.**  Desnanot--Jacobi on `padeBorderMat`: the two diagonal
corners are the vanishing block and its predecessor, and the two off-diagonal corners are `padeSW`
at consecutive base points. -/
theorem padeBorder_dodgson (a : ℕ → R) (m p k : ℕ) :
    padeBorder a m p k * toeplitzA a (m + 1) p
      = padeSW a (m + 1) p k * toeplitzA a (m + 1) (p + 1)
        - padeSW a (m + 2) p (k + 1) * toeplitzA a m (p + 1) := by
  have hDJ := Shields.desnanot_jacobi (padeBorderMat a m p k)
  have hint : ((padeBorderMat a m p k).submatrix
      (fun i : Fin p => i.castSucc.succ) fun j : Fin p => j.castSucc.succ).det
      = toeplitzA a (m + 1) p := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeBorderMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by have := i.isLt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have h00 : ((padeBorderMat a m p k).submatrix Fin.succ Fin.succ).det
      = padeSW a (m + 1) p k := by
    rw [padeSW]
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeBorderMat, padeSWMat, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (tpEntry a) ?_
    by_cases hi : (i : ℕ) = p
    · rw [ite_eq_left (by simp only [Fin.val_succ, hi]), ite_eq_left hi]
      simp only [Fin.val_succ]
      push_cast
      ring
    · rw [ite_eq_right (by simp only [Fin.val_succ]; omega), ite_eq_right hi]
      simp only [Fin.val_succ]
      push_cast
      ring
  have hll : ((padeBorderMat a m p k).submatrix Fin.castSucc Fin.castSucc).det
      = toeplitzA a (m + 1) (p + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeBorderMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by have := i.isLt; simp only [Fin.val_castSucc]; omega)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_castSucc]
    push_cast
    ring
  have h0l : ((padeBorderMat a m p k).submatrix Fin.succ Fin.castSucc).det
      = padeSW a (m + 2) p (k + 1) := by
    rw [padeSW]
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeBorderMat, padeSWMat, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (tpEntry a) ?_
    by_cases hi : (i : ℕ) = p
    · rw [ite_eq_left (by simp only [Fin.val_succ, hi]), ite_eq_left hi]
      simp only [Fin.val_castSucc]
      push_cast
      ring
    · rw [ite_eq_right (by simp only [Fin.val_succ]; omega), ite_eq_right hi]
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
  have hl0 : ((padeBorderMat a m p k).submatrix Fin.castSucc Fin.succ).det
      = toeplitzA a m (p + 1) := by
    unfold toeplitzA
    congr 1
    ext i j
    rw [Matrix.submatrix_apply, padeBorderMat, Matrix.of_apply, Matrix.of_apply,
      ite_eq_right (by have := i.isLt; simp only [Fin.val_castSucc]; omega)]
    refine congrArg (tpEntry a) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  rw [hint, h00, hll, h0l, hl0] at hDJ
  rw [padeBorder]
  linear_combination hDJ

/-- **The propagation step.**  At a vanishing minor whose two neighbors are positive, the bordered
block and its condensation carry opposite signs, so the closing block vanishes for every `k` above
the block.  Nonnegativity is what forces it: without total positivity the identity is one equation
in two unknowns. -/
theorem IsPF.padeSW_eq_zero (h : IsPF a) {m p k : ℕ} (hk : m + p + 1 ≤ k)
    (hz : toeplitzA a (m + 1) (p + 1) = 0)
    (hint : 0 < toeplitzA a (m + 1) p)
    (hml : 0 < toeplitzA a m (p + 1)) :
    padeSW a (m + 2) p (k + 1) = 0 := by
  have hDJ := padeBorder_dodgson a m p k
  rw [hz, mul_zero, zero_sub] at hDJ
  have h1 : 0 ≤ padeBorder a m p k := h.padeBorder_nonneg hk
  have h2 : 0 ≤ padeSW a (m + 2) p (k + 1) := h.padeSW_nonneg (by omega)
  refine le_antisymm ?_ h2
  nlinarith [mul_nonneg h1 hint.le]

/-- The same statement as a vanishing convolution coefficient: `f(z) Q̂^{(m+1,p)}(z)` has no term of
degree above `m + p + 1`. -/
theorem IsPF.padeConv_eq_zero (h : IsPF a) {m p k : ℕ} (hk : m + p + 1 ≤ k)
    (hz : toeplitzA a (m + 1) (p + 1) = 0)
    (hint : 0 < toeplitzA a (m + 1) p)
    (hml : 0 < toeplitzA a m (p + 1)) :
    padeConv a (m + 1) p (k + 1) = 0 := by
  have hSW := h.padeSW_eq_zero hk hz hint hml
  rw [padeSW_eq_padeConv] at hSW
  rcases mul_eq_zero.1 hSW with h' | h'
  · exact absurd h' (pow_ne_zero p (by norm_num))
  · exact h'

/-- **Vanishing propagation.**  A single vanishing Padé minor at a point whose two neighbors are
positive forces a linear recurrence of order `p` on the tail of the sequence, valid from index
`m + p + 2` on and normalized so that its leading coefficient is `1`. -/
theorem IsPF.exists_tail_recurrence (h : IsPF a) {m p : ℕ}
    (hz : toeplitzA a (m + 1) (p + 1) = 0)
    (hint : 0 < toeplitzA a (m + 1) p)
    (hml : 0 < toeplitzA a m (p + 1)) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧
      ∀ μ : ℤ, ((m + p + 1 : ℕ) : ℤ) < μ →
        ∑ r ∈ Finset.range (p + 1), c r * coeffExt a (μ - r) = 0 := by
  refine ⟨fun r => (-1) ^ r * padeDCoeff a (m + 1) p r / toeplitzA a (m + 1) p, ?_, ?_⟩
  · change (-1 : ℝ) ^ 0 * padeDCoeff a (m + 1) p 0 / toeplitzA a (m + 1) p = 1
    rw [padeDCoeff_zero, pow_zero, one_mul, div_self (ne_of_gt hint)]
  · intro μ hμ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, μ = ((k + 1 : ℕ) : ℤ) := by
      refine ⟨(μ - 1).toNat, ?_⟩
      have : (0 : ℤ) ≤ μ - 1 := by omega
      push_cast [Int.toNat_of_nonneg this]
      ring
    have hk : m + p + 1 ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hμ)
    have hconv := h.padeConv_eq_zero hk hz hint hml
    have hsum : ∑ r ∈ Finset.range (p + 1),
        (-1 : ℝ) ^ r * padeDCoeff a (m + 1) p r * coeffExt a (((k + 1 : ℕ) : ℤ) - r)
          = padeConv a (m + 1) p (k + 1) := by
      rw [padeConv, ← Fin.sum_univ_eq_sum_range
        (fun r => (-1 : ℝ) ^ r * padeDCoeff a (m + 1) p r * coeffExt a (((k + 1 : ℕ) : ℤ) - r))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [padeDCoeff_of_le, mul_assoc]
      rfl
    rw [← hsum] at hconv
    calc ∑ r ∈ Finset.range (p + 1),
          ((-1 : ℝ) ^ r * padeDCoeff a (m + 1) p r / toeplitzA a (m + 1) p) *
            coeffExt a (((k + 1 : ℕ) : ℤ) - r)
        = (∑ r ∈ Finset.range (p + 1),
            (-1 : ℝ) ^ r * padeDCoeff a (m + 1) p r * coeffExt a (((k + 1 : ℕ) : ℤ) - r))
              / toeplitzA a (m + 1) p := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [hconv, zero_div]

/-- Property (P) fails only where a minimal vanishing point exists, and there both neighbors are
positive: the minimal order has no zero at all, and the minimal base point at that order has none
below it.  `0 < a 0` is what keeps the base point away from `m = 0`, where `A_0^{(n)} = a_0^n`. -/
theorem IsPF.exists_minimal_vanishing (h : IsPF a) (hd0 : 0 < a 0) (hP : ¬ HasPropertyP a) :
    ∃ m p : ℕ, toeplitzA a (m + 1) (p + 1) = 0 ∧ 0 < toeplitzA a (m + 1) p
      ∧ 0 < toeplitzA a m (p + 1) := by
  classical
  have hex : ∃ n : ℕ, ∃ m : ℕ, toeplitzA a m n = 0 := by
    by_contra hcon
    exact hP fun m n =>
      lt_of_le_of_ne (h.toeplitzA_nonneg m n) (Ne.symm fun hzero => hcon ⟨n, m, hzero⟩)
  obtain ⟨n₀, hex', hmin_n⟩ :
      ∃ n₀ : ℕ, (∃ m : ℕ, toeplitzA a m n₀ = 0) ∧ ∀ n < n₀, ∀ m : ℕ, toeplitzA a m n ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn m hcon => Nat.find_min hex hn ⟨m, hcon⟩⟩
  obtain ⟨m₀, hzero, hmin_m⟩ :
      ∃ m₀ : ℕ, toeplitzA a m₀ n₀ = 0 ∧ ∀ m < m₀, toeplitzA a m n₀ ≠ 0 :=
    ⟨Nat.find hex', Nat.find_spec hex', fun m hm => Nat.find_min hex' hm⟩
  obtain ⟨p, rfl⟩ : ∃ p, n₀ = p + 1 := by
    cases n₀ with
    | zero => rw [toeplitzA_zero] at hzero; exact absurd hzero one_ne_zero
    | succ q => exact ⟨q, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, m₀ = m + 1 := by
    cases m₀ with
    | zero =>
      rw [toeplitzA_zero_left] at hzero
      exact absurd hzero (pow_ne_zero _ (ne_of_gt hd0))
    | succ q => exact ⟨q, rfl⟩
  refine ⟨m, p, hzero, ?_, ?_⟩
  · exact lt_of_le_of_ne (h.toeplitzA_nonneg _ _) (Ne.symm (hmin_n p (by omega) (m + 1)))
  · exact lt_of_le_of_ne (h.toeplitzA_nonneg _ _) (Ne.symm (hmin_m m (by omega)))

/-- **The dichotomy, with no hypothesis beyond total positivity and `0 < a 0`.**  A Pólya-frequency
sequence either has property (P), so that Edrei's construction runs, or its tail satisfies a linear
recurrence -- the rational stratum, where the Padé table degenerates. -/
theorem IsPF.hasPropertyP_or_exists_recurrence (h : IsPF a) (hd0 : 0 < a 0) :
    HasPropertyP a ∨ ∃ (c : ℕ → ℝ) (A B : ℕ), c 0 = 1 ∧
      ∀ μ : ℤ, (A : ℤ) < μ → ∑ r ∈ Finset.range (B + 1), c r * coeffExt a (μ - r) = 0 := by
  by_cases hP : HasPropertyP a
  · exact Or.inl hP
  refine Or.inr ?_
  obtain ⟨m, p, hz, hint, hml⟩ := h.exists_minimal_vanishing hd0 hP
  obtain ⟨c, hc0, hrec⟩ := h.exists_tail_recurrence hz hint hml
  exact ⟨c, m + p + 1, p, hc0, hrec⟩

/-- The form the construction consumes: a Pólya-frequency sequence whose tail satisfies no linear
recurrence has property (P), so `IsPF.padeSCoeff_pos` and everything downstream applies to it. -/
theorem IsPF.hasPropertyP_of_no_recurrence (h : IsPF a) (hd0 : 0 < a 0)
    (hnr : ¬ ∃ (c : ℕ → ℝ) (A B : ℕ), c 0 = 1 ∧
      ∀ μ : ℤ, (A : ℤ) < μ → ∑ r ∈ Finset.range (B + 1), c r * coeffExt a (μ - r) = 0) :
    HasPropertyP a :=
  (h.hasPropertyP_or_exists_recurrence hd0).resolve_right hnr

/-- The same dichotomy read off the table: outside property (P) the whole quadrant above the
minimal vanishing point is zero. -/
theorem IsPF.hasPropertyP_or_vanishing_quadrant (h : IsPF a) (hd0 : 0 < a 0) :
    HasPropertyP a ∨ ∃ M N : ℕ, ∀ m n : ℕ, M < m → N < n → toeplitzA a m n = 0 := by
  rcases h.hasPropertyP_or_exists_recurrence hd0 with hP | ⟨c, A, B, hc0, hrec⟩
  · exact Or.inl hP
  refine Or.inr ⟨A, B, fun m n hm hn => ?_⟩
  rw [toeplitzA_eq_det_hookMatrix]
  exact det_hookMatrix_eq_zero_of_recurrence hc0 hrec hm hn

/-! ### Observation I: property (P) transfers to the reflected reciprocal

Edrei's Observation I is the determinant identity `a₀^{-n} A_m^{(n)} = b₀^{-m} B_n^{(m)}`, where
`b` is the coefficient sequence of `1/f(-z)`, namely `b_k = (-1)^k (1/f)_k`.  The indices are
transposed: the `n × n` minor of `f`'s Toeplitz matrix on rows `{m, …, m+n-1}` is, up to the power
of `a₀`, the `m × m` minor of the reflected reciprocal's Toeplitz matrix on rows `{n, …, n+m-1}`.

This is Jacobi's complementary-minor identity on the window of size exactly `m + n`.  At that size
the two index blocks are complementary --- rows `{n, …, n+m-1}` against `{m, …, m+n-1}`, columns
`{0, …, m-1}` against `{0, …, n-1}` --- so no leftover triangular factor appears.  The permutation
carrying one splitting to the other is `rotPerm m n`, and the checkerboard sign the reflected
reciprocal contributes is the same sign Jacobi's identity contributes, so the two cancel and the
identity is sign-free.

Property (P) is inherited at once: `a₀ > 0` under (P), and every `A_m^{(n)}` is then a positive
multiple of the transposed `B_n^{(m)}`.
-/

/-- `1/f` has constant term `1/a₀`. -/
theorem invCoeff_zero_of_ne_zero {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) : invCoeff a 0 = (a 0)⁻¹ := by
  have h : a 0 * invCoeff a 0 = 1 := by
    simpa [Shields.convCoeff] using convCoeff_invCoeff_of_ne_zero ha0 0
  calc invCoeff a 0 = (a 0)⁻¹ * (a 0 * invCoeff a 0) := (inv_mul_cancel_left₀ ha0 _).symm
    _ = (a 0)⁻¹ := by rw [h, mul_one]

/-- `1/f` has linear coefficient `-a₁/a₀²`, so the reflected reciprocal has `b₁/b₀ = a₁/a₀`. -/
theorem invCoeff_one_of_ne_zero {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) :
    invCoeff a 1 = -a 1 / a 0 ^ 2 := by
  have h : a 1 * invCoeff a 0 + a 0 * invCoeff a 1 = 0 := by
    have h1 := convCoeff_invCoeff_of_ne_zero ha0 1
    rw [Shields.convCoeff, Finset.sum_range_succ, Finset.sum_range_succ] at h1
    simpa using h1
  rw [invCoeff_zero_of_ne_zero ha0] at h
  field_simp at h ⊢
  linarith

/-- `A_m^{(n)}` as a minor of any Toeplitz window large enough to contain it. -/
theorem toeplitzA_eq_minor_of_le (a : ℕ → ℝ) {m n N : ℕ} (h : m + n ≤ N) :
    toeplitzA a m n
      = ((Shields.toeplitzLower a N).submatrix
          (fun i : Fin n => (⟨m + (i : ℕ), by have := i.isLt; omega⟩ : Fin N))
          (fun j : Fin n => (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin N))).det := by
  unfold toeplitzA
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.submatrix_apply, toeplitzLower_apply_eq_tpEntry]
  congr 1

/-- **Edrei's Observation I**, as the determinant identity behind it:
`A_m^{(n)} = a₀^{m+n} B_n^{(m)}`, with `B` the Toeplitz determinant of the coefficient sequence
`b_k = (-1)^k (1/f)_k` of `1/f(-z)`.  Equivalently `a₀^{-n} A_m^{(n)} = b₀^{-m} B_n^{(m)}`, since
`b₀ = 1/a₀`.  No positivity is used: the identity holds for every sequence with `a₀ ≠ 0`. -/
theorem toeplitzA_invCoeff (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) (m n : ℕ) :
    toeplitzA a m n
      = a 0 ^ (m + n) * toeplitzA (fun k => (-1) ^ k * invCoeff a k) n m := by
  have hjac := jacobi_minor (rfl : m + n = m + n)
    (Shields.toeplitzLower a (m + n)) (Shields.toeplitzLower (invCoeff a) (m + n))
    (toeplitzLower_mul_invCoeff ha0 (m + n))
    (blockMono_rotPerm m n) (blockMono_one m (m + n))
  simp only [rotPerm_low, rotPerm_high, Equiv.Perm.coe_one, id_eq, lowIdx_val,
    Fin.val_mk] at hjac
  simp only [lowIdx, highIdx] at hjac
  rw [det_toeplitzLower_pow] at hjac
  have hB : toeplitzA (fun k => (-1 : ℝ) ^ k * invCoeff a k) n m
      = (-1 : ℝ) ^ (∑ x : Fin m, (n + (x : ℕ) + (x : ℕ)))
        * ((Shields.toeplitzLower (invCoeff a) (m + n)).submatrix
            (fun x : Fin m => (⟨n + (x : ℕ), by have := x.isLt; omega⟩ : Fin (m + n)))
            (fun x : Fin m => (⟨(x : ℕ), by have := x.isLt; omega⟩ : Fin (m + n)))).det := by
    rw [toeplitzA_eq_minor_of_le _ (by omega : n + m ≤ m + n),
      ← sigmaConj_toeplitzLower (invCoeff a) (m + n), det_submatrix_sigmaConj]
  rw [toeplitzA_eq_minor_of_le a (le_refl (m + n)), ← hjac, hB]
  ring

/-- **Observation I.**  Property (P) passes to the coefficient sequence of `1/f(-z)`. -/
theorem HasPropertyP.recip {a : ℕ → ℝ} (h : HasPropertyP a) :
    HasPropertyP (fun k => (-1) ^ k * invCoeff a k) := by
  have ha0 : 0 < a 0 := by
    have := h 0 1
    rwa [toeplitzA_one] at this
  intro n m
  have hid := toeplitzA_invCoeff a (ne_of_gt ha0) m n
  have hpos : 0 < toeplitzA a m n := h m n
  have hpow : 0 < a 0 ^ (m + n) := pow_pos ha0 _
  nlinarith [hid, hpos, hpow]

/-- The multipliers Edrei's construction produces for `1/f(-z)` are summable, with the same bound
`a₁/a₀` as the multipliers of `f`.  These are the `β` parameters *of the reciprocal symbol*; that
they are the reciprocals of the zeros of `f` is the representation theorem, not this. -/
theorem HasPropertyP.tsum_padeBetaLimit_recip_le {a : ℕ → ℝ} (h : HasPropertyP a) :
    ∑' j, padeBetaLimit (fun k => (-1) ^ k * invCoeff a k) j ≤ a 1 / a 0 := by
  have ha0 : 0 < a 0 := by
    have := h 0 1
    rwa [toeplitzA_one] at this
  have hb := h.recip.tsum_padeBetaLimit_le
  have h0 : ((-1 : ℝ) ^ (0 : ℕ)) * invCoeff a 0 = (a 0)⁻¹ := by
    rw [pow_zero, one_mul, invCoeff_zero_of_ne_zero (ne_of_gt ha0)]
  have h1 : ((-1 : ℝ) ^ (1 : ℕ)) * invCoeff a 1 = a 1 / a 0 ^ 2 := by
    rw [pow_one, invCoeff_one_of_ne_zero (ne_of_gt ha0)]
    ring
  rw [h1, h0] at hb
  have hquot : a 1 / a 0 ^ 2 / (a 0)⁻¹ = a 1 / a 0 := by
    field_simp
  rwa [hquot] at hb


/-! ### The radius bridge: `β₀` is the reciprocal of the radius of convergence

At `n = 0` the Padé ratio collapses: `A_m^{(1)} = a_m` and `A_m^{(0)} = 1`, so `padeBeta a m 0` is
the coefficient ratio `a_{m+1}/a_m`.  Property (P) makes those ratios strictly antitone --- the
`2×2` minor `A_m^{(2)} = a_m² - a_{m-1} a_{m+1}` is exactly the strict log-concavity --- so their
limit `padeBetaLimit a 0` is their infimum, and the ratio test identifies it with the reciprocal of
the radius of convergence of `∑ a_k z^k`.

The reciprocal is taken in `ℝ≥0∞`, which carries both halves of the dichotomy in one statement:
`padeBetaLimit a 0 = 0` gives radius `⊤`, so `f` is entire and has no pole to extract, and a
positive value gives the finite radius `(padeBetaLimit a 0)⁻¹`. -/

/-- At `n = 0` the Padé ratio is the coefficient ratio, for any sequence. -/
@[simp] theorem padeBeta_zero (a : ℕ → ℝ) (m : ℕ) : padeBeta a m 0 = a (m + 1) / a m := by
  simp [padeBeta, toeplitzA_one]

/-- Property (P) at `n = 1` is positivity of every coefficient. -/
theorem HasPropertyP.coeff_pos (h : HasPropertyP a) (m : ℕ) : 0 < a m := by
  simpa [toeplitzA_one] using h m 1

/-- **The coefficient ratios strictly decrease.**  This is the strict log-concavity
`a_m a_{m+2} < a_{m+1}²`, which is `A_m^{(2)} > 0`. -/
theorem HasPropertyP.strictAnti_ratio (h : HasPropertyP a) :
    StrictAnti fun m => a (m + 1) / a m := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  have hm : 0 < a m := h.coeff_pos m
  have hm1 : 0 < a (m + 1) := h.coeff_pos (m + 1)
  have hlc := h.toeplitzA_log_concave_strict m 0
  rw [toeplitzA_one, toeplitzA_one, toeplitzA_one] at hlc
  rw [show m + 1 + 1 = m + 2 from rfl, div_lt_div_iff₀ hm1 hm]
  nlinarith [hlc]

theorem HasPropertyP.bddBelow_ratio (h : HasPropertyP a) :
    BddBelow (Set.range fun m => a (m + 1) / a m) := by
  refine ⟨0, ?_⟩
  rintro x ⟨m, rfl⟩
  exact le_of_lt (div_pos (h.coeff_pos _) (h.coeff_pos _))

theorem HasPropertyP.tendsto_ratio (h : HasPropertyP a) :
    Filter.Tendsto (fun m => a (m + 1) / a m) Filter.atTop (nhds (⨅ m, a (m + 1) / a m)) :=
  tendsto_atTop_ciInf h.strictAnti_ratio.antitone h.bddBelow_ratio

/-- **`β₀` is the infimum of the coefficient ratios**, and in particular the limit of them. -/
theorem HasPropertyP.padeBetaLimit_zero_eq_ciInf (h : HasPropertyP a) :
    padeBetaLimit a 0 = ⨅ m, a (m + 1) / a m :=
  tendsto_nhds_unique (by simpa using h.tendsto_padeBeta 0) h.tendsto_ratio

theorem HasPropertyP.tendsto_coeff_ratio (h : HasPropertyP a) :
    Filter.Tendsto (fun m => a (m + 1) / a m) Filter.atTop (nhds (padeBetaLimit a 0)) := by
  rw [h.padeBetaLimit_zero_eq_ciInf]; exact h.tendsto_ratio

theorem HasPropertyP.padeBetaLimit_zero_le (h : HasPropertyP a) (m : ℕ) :
    padeBetaLimit a 0 ≤ a (m + 1) / a m := by
  rw [h.padeBetaLimit_zero_eq_ciInf]
  exact ciInf_le h.bddBelow_ratio m

/-- The infimum bounds the coefficients below geometrically: `a_0 β₀^m ≤ a_m`.  This is the
divergence half of the ratio test, and it needs only the infimum, not the limit. -/
theorem HasPropertyP.mul_pow_le_coeff (h : HasPropertyP a) (m : ℕ) :
    a 0 * padeBetaLimit a 0 ^ m ≤ a m := by
  have hL0 : 0 ≤ padeBetaLimit a 0 := h.padeBetaLimit_nonneg 0
  induction m with
  | zero => simp
  | succ k ih =>
      have hk : 0 < a k := h.coeff_pos k
      have hL : padeBetaLimit a 0 ≤ a (k + 1) / a k := h.padeBetaLimit_zero_le k
      rw [le_div_iff₀ hk] at hL
      calc a 0 * padeBetaLimit a 0 ^ (k + 1)
          = padeBetaLimit a 0 * (a 0 * padeBetaLimit a 0 ^ k) := by ring
        _ ≤ padeBetaLimit a 0 * a k := mul_le_mul_of_nonneg_left ih hL0
        _ ≤ a (k + 1) := hL

/-- **The radius bridge.**  The radius of convergence of `∑ a_k z^k` is the `ℝ≥0∞`-reciprocal of
`padeBetaLimit a 0`. -/
theorem HasPropertyP.ofScalars_radius (h : HasPropertyP a) :
    (FormalMultilinearSeries.ofScalars ℝ a).radius = (ENNReal.ofReal (padeBetaLimit a 0))⁻¹ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto_ENNReal ℝ a ?_
  have hcont : Filter.Tendsto (fun m => ENNReal.ofReal (a (m + 1) / a m)) Filter.atTop
      (nhds (ENNReal.ofReal (padeBetaLimit a 0))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp h.tendsto_coeff_ratio
  refine hcont.congr fun n => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (h.coeff_pos _), abs_of_pos (h.coeff_pos _),
    ENNReal.ofReal_div_of_pos (h.coeff_pos n)]

/-- **The pole/no-pole dichotomy, radius side.**  `f` is entire exactly when `β₀` vanishes. -/
theorem HasPropertyP.radius_eq_top_iff (h : HasPropertyP a) :
    (FormalMultilinearSeries.ofScalars ℝ a).radius = ⊤ ↔ padeBetaLimit a 0 = 0 := by
  rw [h.ofScalars_radius, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]
  exact ⟨fun hle => le_antisymm hle (h.padeBetaLimit_nonneg 0), fun h0 => h0.le⟩

/-- With a positive `β₀` the radius is the finite number `1/β₀`. -/
theorem HasPropertyP.radius_eq_ofReal_inv (h : HasPropertyP a) (hL : 0 < padeBetaLimit a 0) :
    (FormalMultilinearSeries.ofScalars ℝ a).radius = ENNReal.ofReal (padeBetaLimit a 0)⁻¹ := by
  rw [h.ofScalars_radius, ← ENNReal.ofReal_inv_of_pos hL]

/-- Past `1/β₀` the series diverges: the terms are bounded below by `a_0 (x β₀)^k`, which blows
up.  Independent of the ratio test --- only `mul_pow_le_coeff` is used. -/
theorem HasPropertyP.not_summable_of_one_lt (h : HasPropertyP a) {x : ℝ}
    (hx : 1 < x * padeBetaLimit a 0) : ¬ Summable fun k => a k * x ^ k := by
  intro hs
  have hL0 : 0 ≤ padeBetaLimit a 0 := h.padeBetaLimit_nonneg 0
  have hx0 : 0 < x := by nlinarith [hL0]
  have hlb : ∀ k, a 0 * (x * padeBetaLimit a 0) ^ k ≤ a k * x ^ k := by
    intro k
    have hbd := h.mul_pow_le_coeff k
    calc a 0 * (x * padeBetaLimit a 0) ^ k
        = (a 0 * padeBetaLimit a 0 ^ k) * x ^ k := by rw [mul_pow]; ring
      _ ≤ a k * x ^ k := mul_le_mul_of_nonneg_right hbd (le_of_lt (pow_pos hx0 k))
  have htop : Filter.Tendsto (fun k => a 0 * (x * padeBetaLimit a 0) ^ k) Filter.atTop
      Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (h.coeff_pos 0) (tendsto_pow_atTop_atTop_of_one_lt hx)
  exact not_tendsto_nhds_of_tendsto_atTop (Filter.tendsto_atTop_mono hlb htop) 0
    hs.tendsto_atTop_zero

/-- Inside `1/β₀` the series converges absolutely, from the radius. -/
theorem HasPropertyP.summable_of_abs_mul_lt (h : HasPropertyP a) {x : ℝ}
    (hx : |x| * padeBetaLimit a 0 < 1) : Summable fun k => a k * x ^ k := by
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a with hp
  have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [mem_eball_zero_iff, hp, h.ofScalars_radius]
    rcases eq_or_lt_of_le (h.padeBetaLimit_nonneg 0) with hL | hL
    · rw [← hL, ENNReal.ofReal_zero, ENNReal.inv_zero]
      exact enorm_lt_top
    · rw [← ENNReal.ofReal_inv_of_pos hL, Real.enorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      have hLinv : padeBetaLimit a 0 * (padeBetaLimit a 0)⁻¹ = 1 :=
        mul_inv_cancel₀ (ne_of_gt hL)
      nlinarith [hL, hx, hLinv]
  refine Summable.of_norm ((p.summable_norm_apply hmem).congr fun n => ?_)
  rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- **The dichotomy, series side.**  `β₀ = 0` exactly when the series converges everywhere. -/
theorem HasPropertyP.padeBetaLimit_zero_eq_zero_iff (h : HasPropertyP a) :
    padeBetaLimit a 0 = 0 ↔ ∀ x : ℝ, Summable fun k => a k * x ^ k := by
  refine ⟨fun h0 x => h.summable_of_abs_mul_lt (by rw [h0]; simp), fun hall => ?_⟩
  by_contra hne
  have hL : 0 < padeBetaLimit a 0 :=
    lt_of_le_of_ne (h.padeBetaLimit_nonneg 0) (Ne.symm hne)
  refine h.not_summable_of_one_lt (x := 2 / padeBetaLimit a 0) ?_ (hall _)
  rw [div_mul_cancel₀ _ (ne_of_gt hL)]
  norm_num

/-! ### The level-`n` bridge: the free half

At level `n` the same question is about the *shifted* symbol: `b_k = padeConvLimit a n k` is the
`k`-th coefficient of `f(z) ∏_{j<n} (1 - β_j z)`, and `β_n` should be the reciprocal of its radius
of convergence.  Multiplying the limit polynomial by one further factor turns assertion (iv) into a
recurrence on those coefficients, `b_k^{(n+1)} = b_k^{(n)} - β_n b_{k-1}^{(n)}`, and assertion (vi)
one level up reads off it as `β_n b_k ≤ b_{k+1}` --- the free half, carrying no hypothesis beyond
the two the section already has.  Iterated it gives `a_0 β_n^k ≤ b_k`, so the radius is at most
`1/β_n`.

The reverse inequality is not proved.  It reduces to comparing `b_m` with the diagonal Padé error
`e_m = A_m^{(n+1)}/A_m^{(n)}`, which is the `m`-th coefficient of `f Q^{(m,n)}`
(`padeConvS_diag`) and whose own successive ratios are the `β_{m,n}` by the definition of
`padeBeta`, with no determinant identity behind it (`padeErrorDiag_succ`).  Since `β_{m,n} → β_n`,
the errors already satisfy every geometric bound past `β_n` (`padeErrorDiag_le_geometric`), so what
is missing is the comparison itself.  It is isolated as `PadeShiftGeometric`.

The `n = 0` strategy does not transplant.  There `β_{m,0} = a_{m+1}/a_m` is antitone in `m` and
never below `β_0`; at `n ≥ 1` the ratios `β_{m,n}` are neither antitone nor bounded below by `β_n`,
and `scripts/check_pade_table.py` exhibits both failures.  Nor does the table shift: the identity
`B_m^{(k)} = A_m^{(n+k)}/A_m^{(n)}` for the shifted symbol's own minors is false, and no reindexing
of it holds. -/

/-- An alternating convolution sum, re-indexed by one step: raising the multiplier index by one
gives back the same sum at `k+1`, less its `j = 0` term.  The top term drops because the multiplier
sequence vanishes above `n`. -/
theorem sum_alt_conv_shift (S : ℕ → ℝ) (b : ℤ → ℝ) (n k : ℕ) (hS : S (n + 1) = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (i + 1) * (S (i + 1) * b ((k : ℤ) - (i : ℕ)))
      = (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (S j * b ((k : ℤ) + 1 - (j : ℕ))))
        - S 0 * b ((k : ℤ) + 1) := by
  have hsplit := Finset.sum_range_succ'
    (fun j : ℕ => (-1 : ℝ) ^ j * (S j * b ((k : ℤ) + 1 - (j : ℕ)))) (n + 1)
  have htop := Finset.sum_range_succ
    (fun j : ℕ => (-1 : ℝ) ^ j * (S j * b ((k : ℤ) + 1 - (j : ℕ)))) (n + 1)
  simp only [hS, mul_zero, zero_mul, add_zero, Nat.cast_zero, pow_zero, one_mul,
    sub_zero] at hsplit htop
  have hcong : ∑ i ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (i + 1) * (S (i + 1) * b ((k : ℤ) - (i : ℕ)))
      = ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (i + 1) * (S (i + 1) * b ((k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((k : ℤ) - (i : ℕ)) = ((k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hc]
  rw [hcong]
  linarith [hsplit, htop]

/-- **The recurrence for the shifted coefficients.**  One further factor `1 - β_n z` carries
assertion (iv) onto the coefficients of `f Q^{(∞,n)}`. -/
theorem HasPropertyP.padeConvLimit_recurrence (h : HasPropertyP a) (n k : ℕ) :
    padeConvLimit a (n + 1) (k + 1)
      = padeConvLimit a n (k + 1) - padeBetaLimit a n * padeConvLimit a n k := by
  have hsplit := Finset.sum_range_succ'
    (fun j : ℕ => (-1 : ℝ) ^ j
      * (padeSLimit a (n + 1) j * tpEntry a ((k : ℤ) + 1 - (j : ℕ)))) (n + 1)
  have hrec : ∀ i ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (i + 1)
          * (padeSLimit a (n + 1) (i + 1) * tpEntry a ((k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ)))
        = (-1 : ℝ) ^ (i + 1) * (padeSLimit a n (i + 1) * tpEntry a ((k : ℤ) - (i : ℕ)))
          + (-padeBetaLimit a n)
              * ((-1 : ℝ) ^ i * (padeSLimit a n i * tpEntry a ((k : ℤ) - (i : ℕ)))) := by
    intro i _
    have hc : ((k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ)) = ((k : ℤ) - (i : ℕ)) := by push_cast; ring
    rw [hc, h.padeSLimit_recurrence n i, pow_succ]
    ring
  have hshift := sum_alt_conv_shift (padeSLimit a n) (tpEntry a) n k
    (padeSLimit_of_gt a n (n + 1) (by omega))
  have hL : padeConvLimit a (n + 1) (k + 1)
      = ∑ j ∈ Finset.range (n + 1 + 1), (-1 : ℝ) ^ j
          * (padeSLimit a (n + 1) j * tpEntry a ((k : ℤ) + 1 - (j : ℕ))) := by
    rw [padeConvLimit]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring_nf
  have hR : padeConvLimit a n (k + 1)
      = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j
          * (padeSLimit a n j * tpEntry a ((k : ℤ) + 1 - (j : ℕ))) := by
    rw [padeConvLimit]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring_nf
  rw [hL, hsplit, Finset.sum_congr rfl hrec, Finset.sum_add_distrib, ← Finset.mul_sum, hshift,
    h.padeSLimit_zero, h.padeSLimit_zero, hR]
  rw [padeConvLimit]
  ring_nf

/-- **The free half of the level-`n` bridge.**  `β_n b_k ≤ b_{k+1}` for every `k`: assertion (vi)
one level up, read through the recurrence.  Multiplicative, so it needs no positivity. -/
theorem IsPF.padeBetaLimit_mul_padeConvLimit_le (hpf : IsPF a) (h : HasPropertyP a) (n k : ℕ) :
    padeBetaLimit a n * padeConvLimit a n k ≤ padeConvLimit a n (k + 1) := by
  have hvi := hpf.padeConvLimit_nonneg h (n + 1) (k + 1)
  rw [h.padeConvLimit_recurrence n k] at hvi
  linarith

/-- The free half in ratio form, where a strictly positive coefficient is available.  Strict
positivity of `padeConvLimit` is *not* proved --- assertion (vi) gives only `0 ≤` --- so it stays a
hypothesis. -/
theorem IsPF.padeBetaLimit_le_ratio (hpf : IsPF a) (h : HasPropertyP a) {n k : ℕ}
    (hk : 0 < padeConvLimit a n k) :
    padeBetaLimit a n ≤ padeConvLimit a n (k + 1) / padeConvLimit a n k := by
  rw [le_div_iff₀ hk]
  exact hpf.padeBetaLimit_mul_padeConvLimit_le h n k

/-- `β_n` is a lower bound for every ratio, hence for their infimum. -/
theorem IsPF.padeBetaLimit_le_ciInf_ratio (hpf : IsPF a) (h : HasPropertyP a) {n : ℕ}
    (hpos : ∀ k, 0 < padeConvLimit a n k) :
    padeBetaLimit a n ≤ ⨅ k, padeConvLimit a n (k + 1) / padeConvLimit a n k :=
  le_ciInf fun k => hpf.padeBetaLimit_le_ratio h (hpos k)

/-- The constant term of the shifted symbol is the constant term of `f`: every multiplier of
positive index meets a negative Toeplitz index. -/
theorem HasPropertyP.padeConvLimit_zero (h : HasPropertyP a) (n : ℕ) :
    padeConvLimit a n 0 = a 0 := by
  rw [padeConvLimit, Finset.sum_eq_single 0]
  · rw [h.padeSLimit_zero]
    norm_num [tpEntry]
  · intro j _ hj
    rw [tpEntry_of_neg a (by omega : ((0 : ℕ) : ℤ) - (j : ℕ) < 0), mul_zero, mul_zero]
  · intro h0
    simp at h0

/-- The free half iterated: the shifted coefficients are bounded below geometrically, so the
shifted series has radius of convergence at most `1/β_n`. -/
theorem IsPF.padeConvLimit_ge_geometric (hpf : IsPF a) (h : HasPropertyP a) (n k : ℕ) :
    a 0 * padeBetaLimit a n ^ k ≤ padeConvLimit a n k := by
  have hL0 : 0 ≤ padeBetaLimit a n := h.padeBetaLimit_nonneg n
  induction k with
  | zero => simp [h.padeConvLimit_zero n]
  | succ k ih =>
      calc a 0 * padeBetaLimit a n ^ (k + 1)
          = padeBetaLimit a n * (a 0 * padeBetaLimit a n ^ k) := by ring
        _ ≤ padeBetaLimit a n * padeConvLimit a n k := mul_le_mul_of_nonneg_left ih hL0
        _ ≤ padeConvLimit a n (k + 1) := hpf.padeBetaLimit_mul_padeConvLimit_le h n k

/-! #### The diagonal Padé error

`e_m^{(n)} = A_m^{(n+1)}/A_m^{(n)}` is the `m`-th coefficient of `f Q^{(m,n)}`, the one place where
the finite-`m` normalized convolution is a bare ratio of Toeplitz minors.  Its successive ratios are
the `β_{m,n}`, immediately from the definition of `padeBeta`, so it is the natural comparison
sequence for the shifted coefficients. -/

/-- The diagonal Padé error `e_m^{(n)} = A_m^{(n+1)}/A_m^{(n)}`. -/
noncomputable def padeErrorDiag (a : ℕ → ℝ) (m n : ℕ) : ℝ :=
  toeplitzA a m (n + 1) / toeplitzA a m n

/-- On the diagonal `k = m` the bordering row coincides with the first row of the next Toeplitz
minor, so the bordered matrix *is* that minor. -/
theorem padeConvMat_diag (a : ℕ → R) (m n : ℕ) :
    padeConvMat a m n m
      = Matrix.of fun i j : Fin (n + 1) => tpEntry a ((m : ℤ) + (i : ℕ) - (j : ℕ)) := by
  ext i j
  rw [padeConvMat, Matrix.of_apply, Matrix.of_apply]
  by_cases hi : (i : ℕ) = 0 <;> simp [hi]

theorem padeConv_diag (a : ℕ → R) (m n : ℕ) : padeConv a m n m = toeplitzA a m (n + 1) := by
  rw [padeConv_eq_det, padeConvMat_diag, toeplitzA]

theorem HasPropertyP.padeConvS_diag (h : HasPropertyP a) (m n : ℕ) :
    padeConvS a m n m = padeErrorDiag a m n := by
  rw [padeErrorDiag, eq_div_iff (ne_of_gt (h m n)), h.padeConvS_mul, padeConv_diag]

theorem HasPropertyP.padeErrorDiag_pos (h : HasPropertyP a) (m n : ℕ) :
    0 < padeErrorDiag a m n := div_pos (h m (n + 1)) (h m n)

/-- The diagonal errors carry the Padé ratios as their own successive ratios.  This is the
definition of `β_{m,n}` rearranged, not a determinant identity. -/
theorem HasPropertyP.padeErrorDiag_succ (h : HasPropertyP a) (m n : ℕ) :
    padeErrorDiag a (m + 1) n = padeBeta a m n * padeErrorDiag a m n := by
  have h1 : toeplitzA a m n ≠ 0 := ne_of_gt (h m n)
  have h2 : toeplitzA a m (n + 1) ≠ 0 := ne_of_gt (h m (n + 1))
  have h3 : toeplitzA a (m + 1) n ≠ 0 := ne_of_gt (h (m + 1) n)
  rw [padeErrorDiag, padeErrorDiag, padeBeta]
  field_simp

/-- Past `β_n` the diagonal errors are geometrically bounded.  Their ratios converge to `β_n`, so
all but finitely many lie below `x`, and the finite head is absorbed into the constant. -/
theorem HasPropertyP.padeErrorDiag_le_geometric (h : HasPropertyP a) (n : ℕ) {x : ℝ}
    (hx : padeBetaLimit a n < x) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, padeErrorDiag a m n ≤ C * x ^ m := by
  have hx0 : 0 < x := lt_of_le_of_lt (h.padeBetaLimit_nonneg n) hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((h.tendsto_padeBeta n).eventually_lt_const hx)
  set C := ∑ i ∈ Finset.range (N + 1), padeErrorDiag a i n / x ^ i with hC
  have hCpos : 0 < C := by
    rw [hC]
    exact Finset.sum_pos (fun i _ => div_pos (h.padeErrorDiag_pos i n) (pow_pos hx0 i))
      ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  have hhead : ∀ i, i ≤ N → padeErrorDiag a i n ≤ C * x ^ i := by
    intro i hi
    have hle : padeErrorDiag a i n / x ^ i ≤ C := by
      rw [hC]
      exact Finset.single_le_sum
        (f := fun j : ℕ => padeErrorDiag a j n / x ^ j)
        (fun j _ => le_of_lt (div_pos (h.padeErrorDiag_pos j n) (pow_pos hx0 j)))
        (Finset.mem_range_succ_iff.2 hi)
    exact (div_le_iff₀ (pow_pos hx0 i)).1 hle
  refine ⟨C, hCpos, fun m => ?_⟩
  induction m with
  | zero => exact hhead 0 (Nat.zero_le N)
  | succ m ih =>
      by_cases hm : m + 1 ≤ N
      · exact hhead _ hm
      · have hb := hN m (by omega)
        rw [h.padeErrorDiag_succ m n]
        calc padeBeta a m n * padeErrorDiag a m n
            ≤ x * padeErrorDiag a m n :=
              mul_le_mul_of_nonneg_right hb.le (h.padeErrorDiag_pos m n).le
          _ ≤ x * (C * x ^ m) := mul_le_mul_of_nonneg_left ih hx0.le
          _ = C * x ^ (m + 1) := by ring

/-! #### The remaining half, as one proposition

The free half above is unconditional.  Its converse --- that the shifted coefficients are also
bounded *above* geometrically at every rate past `β_n`, equivalently that
`limsup b_k^{1/k} ≤ β_n` --- is stated here as a single proposition, so that consumers are written
against it rather than against a scattered hypothesis.  Together the two halves say that `β_n` is
the reciprocal of the radius of convergence of the shifted symbol, which is the level-`n` analogue
of `HasPropertyP.ofScalars_radius`.

The `m`-th-root form is the right one: `scripts/check_pade_table.py` measures that `b_m/e_m` tends
to `∏_{j<n}(1 - β_n/β_j)^{-1}` when the multipliers are distinct, but grows linearly in `m` when a
multiplier repeats, so no bound `b_m ≤ C e_m` with a constant `C` can hold.  A subexponential
factor is all that is needed, and `padeErrorDiag_le_geometric` then supplies the rest. -/

/-- **The remaining half of the level-`n` bridge.**  At every rate past `β_n` the shifted
coefficients are geometrically bounded above. -/
def PadeShiftGeometric : Prop :=
  ∀ d : ℕ → ℝ, IsPF d → HasPropertyP d → ∀ (n : ℕ) (x : ℝ), padeBetaLimit d n < x →
    ∃ C : ℝ, ∀ k : ℕ, padeConvLimit d n k ≤ C * x ^ k

/-- What the proposition buys: the shifted series converges inside `1/β_n`.  The matching
divergence outside is `IsPF.padeConvLimit_ge_geometric`, which is unconditional. -/
theorem IsPF.summable_padeConvLimit (hpf : IsPF a) (h : HasPropertyP a) (hG : PadeShiftGeometric)
    (n : ℕ) {y : ℝ} (hy : 0 < y) (hy1 : y * padeBetaLimit a n < 1) :
    Summable fun k => padeConvLimit a n k * y ^ k := by
  have hL := h.padeBetaLimit_nonneg n
  have hyinv : y * (1 / y) = 1 := by field_simp
  obtain ⟨x, hx1, hx2⟩ : ∃ x, padeBetaLimit a n < x ∧ y * x < 1 := by
    refine ⟨(padeBetaLimit a n + 1 / y) / 2, ?_, ?_⟩
    · have hlt : padeBetaLimit a n < 1 / y := by
        rw [lt_div_iff₀ hy]; linarith
      linarith
    · nlinarith [hy1, hyinv]
  have hx0 : 0 < x := lt_of_le_of_lt hL hx1
  obtain ⟨C, hC⟩ := hG a hpf h n x hx1
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hpf.padeConvLimit_nonneg h n k) (pow_nonneg hy.le k))
    (fun k => mul_le_mul_of_nonneg_right (hC k) (pow_nonneg hy.le k)) ?_
  have hxy : ∀ k : ℕ, C * x ^ k * y ^ k = C * (x * y) ^ k := fun k => by rw [mul_pow]; ring
  refine Summable.congr (Summable.mul_left C
    (summable_geometric_of_lt_one (by positivity) ?_)) fun k => (hxy k).symm
  rw [mul_comm]
  exact hx2

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.padeSHat_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeSHat_recurrence

/-- info: 'EdreiClass.padeSHat_recurrence'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeSHat_recurrence'

/-- info: 'EdreiClass.toeplitzA_dodgson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toeplitzA_dodgson

/-- info: 'EdreiClass.IsPF.toeplitzA_log_concave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.toeplitzA_log_concave

/-- info: 'EdreiClass.HasPropertyP.padeDCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeDCoeff_pos

/-- info: 'EdreiClass.padeSHat_difference_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeSHat_difference_div

/-- info: 'EdreiClass.HasPropertyP.padeSHat_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSHat_difference

/-- info: 'EdreiClass.HasPropertyP.exists_tendsto_padeSCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.exists_tendsto_padeSCoeff

/-- info: 'EdreiClass.HasPropertyP.tendsto_padeSLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.tendsto_padeSLimit

/-- info: 'EdreiClass.HasPropertyP.padeSLimitPoly_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSLimitPoly_eval_zero

/-- info: 'EdreiClass.not_hasPropertyP_rootProdCoeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_hasPropertyP_rootProdCoeff_one

/-- info: 'EdreiClass.HasPropertyP.padeSCoeff_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSCoeff_recurrence

/-- info: 'EdreiClass.HasPropertyP.tendsto_padeBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.tendsto_padeBeta

/-- info: 'EdreiClass.HasPropertyP.padeSLimit_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSLimit_recurrence

/-- info: 'EdreiClass.HasPropertyP.padeSLimitPoly_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSLimitPoly_succ

/-- info: 'EdreiClass.HasPropertyP.padeSLimitPoly_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSLimitPoly_eq_prod

/-- info: 'EdreiClass.HasPropertyP.sum_padeBetaLimit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.sum_padeBetaLimit_le

/-- info: 'EdreiClass.HasPropertyP.summable_padeBetaLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.summable_padeBetaLimit

/-- info: 'EdreiClass.padeConv_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeConv_eq_det

/-- info: 'EdreiClass.IsPF.padeConv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeConv_nonneg

/-- info: 'EdreiClass.HasPropertyP.padeConvS_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeConvS_mul

/-- info: 'EdreiClass.IsPF.padeConvS_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeConvS_nonneg

/-- info: 'EdreiClass.IsPF.padeConvLimit_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeConvLimit_nonneg

/-- info: 'EdreiClass.HasPropertyP.padeSLimitPoly_eval_one_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSLimitPoly_eval_one_le_exp

/-- info: 'EdreiClass.HasPropertyP.padeSLimit_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeSLimit_mono

/-- info: 'EdreiClass.HasPropertyP.tendsto_padeSLimitInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.tendsto_padeSLimitInf

/-- info: 'EdreiClass.padeConvLimit_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeConvLimit_eq_of_le

/-- info: 'EdreiClass.HasPropertyP.tendsto_padeConvLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.tendsto_padeConvLimit

/-- info: 'EdreiClass.IsPF.padeConvInf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeConvInf_nonneg

/-- info: 'EdreiClass.toeplitzA_eq_det_hookMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toeplitzA_eq_det_hookMatrix

/-- info: 'EdreiClass.not_hasPropertyP_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_hasPropertyP_of_rational

/-- info: 'EdreiClass.isPF_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isPF_geometric

/-- info: 'EdreiClass.not_hasPropertyP_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_hasPropertyP_geometric

/-- info: 'EdreiClass.hasPropertyP_expCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasPropertyP_expCoeff

/-- info: 'EdreiClass.hasPropertyP_iff_not_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasPropertyP_iff_not_rational

/-- info: 'EdreiClass.padeSW_eq_padeConv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeSW_eq_padeConv

/-- info: 'EdreiClass.IsPF.padeSW_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeSW_nonneg

/-- info: 'EdreiClass.IsPF.padeBorder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeBorder_nonneg

/-- info: 'EdreiClass.padeBorder_dodgson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeBorder_dodgson

/-- info: 'EdreiClass.IsPF.padeSW_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeSW_eq_zero

/-- info: 'EdreiClass.IsPF.padeConv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeConv_eq_zero

/-- info: 'EdreiClass.IsPF.exists_tail_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.exists_tail_recurrence

/-- info: 'EdreiClass.IsPF.exists_minimal_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.exists_minimal_vanishing

/-- info: 'EdreiClass.IsPF.hasPropertyP_or_exists_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.hasPropertyP_or_exists_recurrence

/-- info: 'EdreiClass.IsPF.hasPropertyP_of_no_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.hasPropertyP_of_no_recurrence

/-- info: 'EdreiClass.IsPF.hasPropertyP_or_vanishing_quadrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.hasPropertyP_or_vanishing_quadrant

/-- info: 'EdreiClass.toeplitzA_invCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toeplitzA_invCoeff

/-- info: 'EdreiClass.HasPropertyP.recip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.recip

/-- info: 'EdreiClass.HasPropertyP.tsum_padeBetaLimit_recip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.tsum_padeBetaLimit_recip_le

/-- info: 'EdreiClass.padeBeta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeBeta_zero

/-- info: 'EdreiClass.HasPropertyP.padeBetaLimit_zero_eq_ciInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeBetaLimit_zero_eq_ciInf

/-- info: 'EdreiClass.HasPropertyP.ofScalars_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.ofScalars_radius

/-- info: 'EdreiClass.HasPropertyP.radius_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.radius_eq_top_iff

/-- info: 'EdreiClass.HasPropertyP.not_summable_of_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.not_summable_of_one_lt

/-- info: 'EdreiClass.HasPropertyP.padeBetaLimit_zero_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeBetaLimit_zero_eq_zero_iff

/-- info: 'EdreiClass.sum_alt_conv_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_alt_conv_shift

/-- info: 'EdreiClass.HasPropertyP.padeConvLimit_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeConvLimit_recurrence

/-- info: 'EdreiClass.IsPF.padeBetaLimit_mul_padeConvLimit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeBetaLimit_mul_padeConvLimit_le

/-- info: 'EdreiClass.IsPF.padeBetaLimit_le_ciInf_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeBetaLimit_le_ciInf_ratio

/-- info: 'EdreiClass.HasPropertyP.padeConvLimit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeConvLimit_zero

/-- info: 'EdreiClass.IsPF.padeConvLimit_ge_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.padeConvLimit_ge_geometric

/-- info: 'EdreiClass.padeConv_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms padeConv_diag

/-- info: 'EdreiClass.HasPropertyP.padeConvS_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeConvS_diag

/-- info: 'EdreiClass.HasPropertyP.padeErrorDiag_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeErrorDiag_succ

/-- info: 'EdreiClass.HasPropertyP.padeErrorDiag_le_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HasPropertyP.padeErrorDiag_le_geometric

/-- info: 'EdreiClass.IsPF.summable_padeConvLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.summable_padeConvLimit

end EdreiClass
